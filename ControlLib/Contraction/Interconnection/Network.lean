/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import ControlLib.Contraction.Norms.CompositeNorm
public import ControlLib.Systems.Continuous
public import ControlLib.Systems.Discrete
public import Architect
import ControlLib.Contraction.Norms.Lp
import ControlLib.Contraction.Systems.ContractionBound

/-!
# Networks of contracting systems

`r` subsystems with states `xᵢ ∈ Eᵢ` interact through a field with components
`Fᵢ(t, xᵢ, x₋ᵢ)`, where `x₋ᵢ` collects the other states.  When every subsystem contracts in its
own state and depends Lipschitz-continuously on the others, the contraction rates and the
interconnection gains form an `r × r` gain matrix.  If the gain matrix is Hurwitz (in discrete
time, Schur), the network contracts in a composite norm.

The blocks `Eᵢ` are real normed spaces; the norm of `Eᵢ` is the local norm `‖·‖ᵢ`, and the
composite norm on `Π i, Eᵢ` is
`VectorNorm.composite (fun i => VectorNorm.induced (LinearEquiv.refl ℝ (E i))) hagg` for a monotonic
aggregating norm.  The field has one component per block, `F : ∀ i, ℝ → (Π j, E j) → E i`
(`ℕ` in discrete time), and the network is a `ContinuousSystem (Π i, E i) Unit Y` (a
`DiscreteSystem`) with `hs : ∀ t x, s.F t x () = fun i => F i t x`.  The state `x` with its block
`xᵢ` replaced by `z` is `Function.update x i z`, so `Fᵢ(t, xᵢ, y₋ᵢ)` is
`F i t (Function.update y i (x i))`.  The standing assumptions are hypotheses of the theorems that
use them:

* contractivity at each node, `osL (fun z => F i t (Function.update x i z)) ≤ -cᵢ` for all `t`,
  `x` (in discrete time: `LipschitzWith (γ i) fun z => F i k (Function.update x i z)`);
* Lipschitz interconnections,
  `‖F i t x - F i t (Function.update y i (x i))‖ ≤ ∑_{j ≠ i} ℓᵢⱼ ‖xⱼ - yⱼ‖` for all `t`, `x`, `y`.

This file holds:

* `Network.gainMatrix` — the gain matrix `Γ`, `Γᵢᵢ = -cᵢ`, `Γᵢⱼ = ℓᵢⱼ`, and
  `Network.isMetzler_gainMatrix`;
* `Network.norm_sub_update_le_of_linear` — linear interconnections `∑_{j ≠ i} Hᵢⱼ xⱼ` have the
  gains `ℓᵢⱼ = ‖Hᵢⱼ‖`;
* `Network.norm_sub_update_le_sum_of_lipschitzWith` — a map `ℓⱼ`-Lipschitz in each block `xⱼ`,
  `j ≠ i`, has the gains `ℓⱼ`;
* `Network.isHurwitz_gainMatrix_fin_two_iff`, `Network.isHurwitz_gainMatrix_fin_two_of_lt` — two
  subsystems: the small-gain condition `ℓ₁₂ ℓ₂₁ < c₁ c₂`;
* `Network.network_contraction` — the Network Contraction Theorem: for every `ε > 0` some weighted
  ℓ₂ composite norm `(∑ᵢ ηᵢ ‖xᵢ‖ᵢ²)^{1/2}` gives `osL(F(t, ·)) ≤ α(Γ) + ε` at every `t`, measured
  with `VectorNorm.oneSidedLipschitz`;
* `Network.network_contraction_prod` — the same for two subsystems on a product `X × Z`: for
  every `ε > 0` some norm on `X × Z` gives `osL(F(t, ·)) ≤ α(Γ) + ε`;
* `Network.oneSidedLipschitz_le_of_logNorm_aggregateMetzlerMajorant_le` — on `ℝⁿ`, the Jacobian
  test `μ_agg(⌈DF(t, x)⌉) ≤ -c` gives `osL(F(t, ·)) ≤ -c` in the composite norm;
* `Network.network_contraction_of_acyclic` — acyclic interconnections contract at every rate below
  all the `cᵢ`;
* `Network.discreteGainMatrix` — the nonnegative discrete-time gain matrix `Γ_d`,
  `(Γ_d)ᵢᵢ = γᵢ`, `(Γ_d)ᵢⱼ = ℓᵢⱼ` (`Network.isNonnegative_discreteGainMatrix`);
* `Network.discrete_network_contraction` — the discrete-time Network Contraction Theorem: for
  every `q > ρ(Γ_d)` some composite norm makes every next-state map `q`-Lipschitz.
-/

@[expose] public section

open Set Matrix Filter Topology

open scoped NNReal LogNorm

universe u v

namespace Network

variable {ι : Type*} [DecidableEq ι]

/-! ## Continuous time -/

/-- **The gain matrix of a network**: `Γᵢᵢ = -cᵢ` and `Γᵢⱼ = ℓᵢⱼ` for `i ≠ j`, built from the
contraction rates `cᵢ` of the subsystems and the interconnection gains `ℓᵢⱼ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (7.6). -/
@[blueprint "ctds:eq:gain-matrix"
  (title := "Gain matrix of a network")
  (statement := /-- For real numbers $c_1, \dots, c_r$ and nonnegative numbers $\ell_{ij}$,
    $i \ne j$, the \emph{gain matrix} is
    \[
      \Gamma =
      \begin{bmatrix}
        -c_1 & \dots & \ell_{1r} \\
        \vdots & & \vdots \\
        \ell_{r1} & \dots & -c_r
      \end{bmatrix} \in \mathbb{R}^{r \times r},
    \]
    that is, $\Gamma_{ii} = -c_i$ and $\Gamma_{ij} = \ell_{ij}$ for $i \ne j$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(7.6). -/)]
noncomputable def gainMatrix (c : ι → ℝ) (ℓ : ι → ι → ℝ≥0) : Matrix ι ι ℝ :=
  of fun i j => if i = j then -c i else ℓ i j

/-- **The gain matrix is Metzler**: its off-diagonal entries are the gains `ℓᵢⱼ ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), equation (7.6). -/
@[blueprint "ctds:eq:gain-matrix:metzler"
  (title := "The gain matrix of a network is Metzler")
  (latexEnv := "lemma")
  (statement := /-- The gain matrix $\Gamma$ (\cref{ctds:eq:gain-matrix}) is Metzler
    (\cref{def:isMetzler}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    equation~(7.6). -/)
  (proof := /-- For $i \ne j$, $\Gamma_{ij} = \ell_{ij} \ge 0$. -/)]
theorem isMetzler_gainMatrix (c : ι → ℝ) (ℓ : ι → ι → ℝ≥0) : IsMetzler (gainMatrix c ℓ) :=
  fun i j hij => by simp [gainMatrix, hij]

/-- **Linear interconnections are Lipschitz**: if `Fᵢ(t, x) = Gᵢ(t, xᵢ) + ∑_{j ≠ i} Hᵢⱼ xⱼ` with
bounded linear maps `Hᵢⱼ : Eⱼ → Eᵢ`, then
`‖Fᵢ(t, xᵢ, x₋ᵢ) - Fᵢ(t, xᵢ, y₋ᵢ)‖ ≤ ∑_{j ≠ i} ‖Hᵢⱼ‖ ‖xⱼ - yⱼ‖`: the interconnection gains are
`ℓᵢⱼ = ‖Hᵢⱼ‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 7.3.1. -/
@[blueprint "ctds:fact:A:Lip-interconnections:linear"
  (title := "Linear interconnections are Lipschitz")
  (latexEnv := "lemma")
  (statement := /-- Let $E_1, \dots, E_r$ be real normed spaces, $\mathsf{G}_i : \mathbb{R} \times
    E_i \to E_i$ and $H_{ij} : E_j \to E_i$ bounded linear maps, and
    $\mathsf{F}_i(t, x_i, x_{-i}) = \mathsf{G}_i(t, x_i) + \sum_{j \ne i} H_{ij} x_j$.  Then
    \[ \|\mathsf{F}_i(t, x_i, x_{-i}) - \mathsf{F}_i(t, x_i, y_{-i})\|_i \le
      \sum_{j \ne i} \|H_{ij}\|_{j \to i} \|x_j - y_j\|_j \]
    for every $t$ and all $x$, $y$, with the induced norm $\|H_{ij}\|_{j \to i}$ of $H_{ij}$ from
    $\|\cdot\|_j$ to $\|\cdot\|_i$; that is, the interconnections are Lipschitz with
    $\ell_{ij} = \|H_{ij}\|_{j \to i}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~7.3.1. -/)
  (proof := /-- The terms $\mathsf{G}_i(t, x_i)$ cancel, leaving
    $\sum_{j \ne i} H_{ij} (x_j - y_j)$ by linearity.  The triangle inequality and
    $\|H_{ij} u\|_i \le \|H_{ij}\|_{j \to i} \|u\|_j$ bound its norm. -/)]
theorem norm_sub_update_le_of_linear [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {F : ∀ i, ℝ → (Π j, E j) → E i}
    {G : ∀ i, ℝ → E i → E i}
    {H : ∀ i j, E j →L[ℝ] E i}
    (hF : ∀ i t x, F i t x = G i t (x i) + ∑ j ∈ Finset.univ.erase i, H i j (x j))
    (i : ι) (t : ℝ) (x y : Π j, E j) :
    ‖F i t x - F i t (Function.update y i (x i))‖ ≤
      ∑ j ∈ Finset.univ.erase i, ‖H i j‖ * ‖x j - y j‖ :=
  -- the terms `Gᵢ(t, xᵢ)` cancel, leaving `∑_{j ≠ i} Hᵢⱼ (xⱼ - yⱼ)`
  calc ‖F i t x - F i t (Function.update y i (x i))‖
        = ‖∑ j ∈ Finset.univ.erase i, H i j (x j - y j)‖ := by
        rw [hF, hF, Function.update_self, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine congrArg _ (Finset.sum_congr rfl fun j hj => ?_)
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), map_sub]
    _ ≤ ∑ j ∈ Finset.univ.erase i, ‖H i j (x j - y j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ Finset.univ.erase i, ‖H i j‖ * ‖x j - y j‖ :=
        Finset.sum_le_sum fun j _ => (H i j).le_opNorm _

/-- **Lipschitz dependence on each other block gives Lipschitz interconnections**: if `F` is
`ℓⱼ`-Lipschitz in each block `xⱼ`, `j ≠ i`, uniformly in the other blocks, then
`‖F(x) - F(xᵢ, y₋ᵢ)‖ ≤ ∑_{j ≠ i} ℓⱼ ‖xⱼ - yⱼ‖`. -/
@[blueprint "lem:network-norm-sub-update-le-sum-of-lipschitzWith"
  (title := "Lipschitz dependence on each other block gives Lipschitz interconnections")
  (latexEnv := "lemma")
  (statement := /-- Let $E_1, \dots, E_r$ and $G$ be real normed spaces, $i \in \{1, \dots, r\}$,
    and $\mathsf{F} : E_1 \times \dots \times E_r \to G$ such that, for each $j \ne i$, the map
    $x_j \mapsto \mathsf{F}(x)$ is $\ell_j$-Lipschitz, uniformly in the remaining blocks.  Then
    \[ \|\mathsf{F}(x_i, x_{-i}) - \mathsf{F}(x_i, y_{-i})\| \le
      \sum_{j \ne i} \ell_j \|x_j - y_j\|_j \qquad \text{for all } x, y. \] -/)
  (proof := /-- Enumerate the blocks $j \ne i$ as $j_1, \dots, j_{r-1}$ and pass from
    $(x_i, x_{-i})$ to $(x_i, y_{-i})$ by replacing one block at a time.  The profiles before and
    after the $k$-th replacement differ only in block $j_k$, so their images differ by at most
    $\ell_{j_k} \|x_{j_k} - y_{j_k}\|$.  The triangle inequality over the $r - 1$ steps gives the
    bound. -/)]
theorem norm_sub_update_le_sum_of_lipschitzWith [Fintype ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] {G : Type*} [NormedAddCommGroup G]
    {F : (Π j, E j) → G}
    {i : ι}
    {ℓ : ι → ℝ≥0}
    (hF : ∀ j, j ≠ i → ∀ x, LipschitzWith (ℓ j) fun w => F (Function.update x j w))
    (x y : Π j, E j) :
    ‖F x - F (Function.update y i (x i))‖ ≤ ∑ j ∈ Finset.univ.erase i, ℓ j * ‖x j - y j‖ := by
  -- replace the blocks `j ∈ S` of `x` by those of `y`, one block at a time
  have key : ∀ S : Finset ι, i ∉ S →
      ‖F x - F (fun j => if j ∈ S then y j else x j)‖ ≤ ∑ j ∈ S, ℓ j * ‖x j - y j‖ := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih =>
      intro hi
      set z : Π j, E j := fun j => if j ∈ S then y j else x j
      have hai : a ≠ i := fun h => hi (h ▸ Finset.mem_insert_self a S)
      -- the profiles before and after the step differ only in block `a`
      have hz : Function.update z a (x a) = z := Function.update_eq_self_iff.2 (by simp [z, ha])
      have hz' : (fun j => if j ∈ insert a S then y j else x j) = Function.update z a (y a) := by
        ext j
        by_cases hj : j = a
        · subst hj; simp
        · simp [z, hj]
      calc ‖F x - F (fun j => if j ∈ insert a S then y j else x j)‖
          ≤ ‖F x - F z‖ + ‖F z - F (fun j => if j ∈ insert a S then y j else x j)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ ∑ j ∈ S, ℓ j * ‖x j - y j‖ + ℓ a * ‖x a - y a‖ := by
            gcongr
            · exact ih fun h => hi (Finset.mem_insert_of_mem h)
            · have := (hF a hai z).dist_le_mul (x a) (y a)
              rwa [hz, dist_eq_norm, dist_eq_norm, ← hz'] at this
        _ = ∑ j ∈ insert a S, ℓ j * ‖x j - y j‖ := by rw [Finset.sum_insert ha, add_comm]
  convert key _ (Finset.notMem_erase i _) using 4
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-! ## The Network Contraction Theorem -/

/-- **Two subsystems: the small-gain condition**: for two subsystems with rates `c 0, c 1 > 0`,
the gain matrix `!![-c 0, ℓ 0 1; ℓ 1 0, -c 1]` is Hurwitz if and only if
`ℓ 0 1 * ℓ 1 0 < c 0 * c 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 7.3.3. -/
@[blueprint "ctds:thm:contractivity-interconnected:two"
  (title := "Two subsystems: the small-gain condition")
  (latexEnv := "lemma")
  (statement := /-- Let $c_1, c_2 > 0$ and $\ell_{12}, \ell_{21} \ge 0$.  The gain matrix
    (\cref{ctds:eq:gain-matrix}) of two subsystems,
    \[ \Gamma = \begin{bmatrix} -c_1 & \ell_{12} \\ \ell_{21} & -c_2 \end{bmatrix}, \]
    is Hurwitz (\cref{def:stability-isHurwitz}) if and only if $c_1 c_2 > \ell_{12} \ell_{21}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~7.3.3. -/)
  (proof := /-- $\Gamma$ is Metzler (\cref{ctds:eq:gain-matrix:metzler}), so by
    \cref{ctds:ex:2x2-Hurwitz:ii} it is Hurwitz if and only if $-c_1 < 0$, $-c_2 < 0$ and
    $(-c_1)(-c_2) > \ell_{12} \ell_{21}$.  The first two conditions hold since $c_1, c_2 > 0$, and
    the third is $c_1 c_2 > \ell_{12} \ell_{21}$. -/)]
theorem isHurwitz_gainMatrix_fin_two_iff {c : Fin 2 → ℝ}
    (hc : ∀ i, 0 < c i)
    (ℓ : Fin 2 → Fin 2 → ℝ≥0) :
    LinearSystems.IsHurwitz (gainMatrix c ℓ) ↔ (ℓ 0 1 * ℓ 1 0 : ℝ) < c 0 * c 1 := by
  have h : gainMatrix c ℓ = !![-c 0, (ℓ 0 1 : ℝ); ℓ 1 0, -c 1] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gainMatrix]
  rw [h, LinearSystems.isHurwitz_fin_two_iff_of_isMetzler (h ▸ isMetzler_gainMatrix c ℓ)]
  constructor
  · rintro ⟨-, -, h⟩; linarith
  · intro h; exact ⟨by linarith [hc 0], by linarith [hc 1], by linarith⟩

/-- **Two subsystems: rates larger than the gains**: if `c 0 > ℓ 0 1` and `c 1 > ℓ 1 0`, the gain
matrix `!![-c 0, ℓ 0 1; ℓ 1 0, -c 1]` of two subsystems is Hurwitz.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 7.3.3. -/
@[blueprint "ctds:thm:contractivity-interconnected:two:rates"
  (title := "Two subsystems: rates larger than the gains")
  (latexEnv := "lemma")
  (statement := /-- Let $\ell_{12}, \ell_{21} \ge 0$ and $c_1 > \ell_{12}$, $c_2 > \ell_{21}$.
    Then the gain matrix (\cref{ctds:eq:gain-matrix}) of two subsystems,
    $\Gamma = \begin{bmatrix} -c_1 & \ell_{12} \\ \ell_{21} & -c_2 \end{bmatrix}$, is Hurwitz
    (\cref{def:stability-isHurwitz}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~7.3.3. -/)
  (proof := /-- $c_1 > \ell_{12} \ge 0$ and $c_2 > \ell_{21} \ge 0$, so $c_1, c_2 > 0$ and
    $c_1 c_2 > \ell_{12} \ell_{21}$ (multiply the two inequalities between nonnegative numbers).
    Conclude by \cref{ctds:thm:contractivity-interconnected:two}. -/)]
theorem isHurwitz_gainMatrix_fin_two_of_lt {c : Fin 2 → ℝ}
    {ℓ : Fin 2 → Fin 2 → ℝ≥0}
    (h₀ : ℓ 0 1 < c 0)
    (h₁ : ℓ 1 0 < c 1) :
    LinearSystems.IsHurwitz (gainMatrix c ℓ) := by
  have h₀' : 0 < c 0 := (ℓ 0 1).coe_nonneg.trans_lt h₀
  have h₁' : 0 < c 1 := (ℓ 1 0).coe_nonneg.trans_lt h₁
  exact (isHurwitz_gainMatrix_fin_two_iff (Fin.forall_fin_two.2 ⟨h₀', h₁'⟩) ℓ).2
    (mul_lt_mul'' h₀ h₁ (ℓ 0 1).coe_nonneg (ℓ 1 0).coe_nonneg)

variable [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  [∀ i, FiniteDimensional ℝ (E i)] {Y : Type*}

/-- **Network Contraction Theorem**: let the components `Fᵢ` of a network be continuous in the
state, one-sided Lipschitz in their own state with `osL ≤ -cᵢ`, uniformly in the others and in
`t`, and depend on the other states with gains `ℓᵢⱼ`,
`‖Fᵢ(t, xᵢ, x₋ᵢ) - Fᵢ(t, xᵢ, y₋ᵢ)‖ ≤ ∑_{j ≠ i} ℓᵢⱼ ‖xⱼ - yⱼ‖`.  Then for every `ε > 0` there are
weights `η > 0` such that, in the weighted ℓ₂ composite norm `‖x‖_η = (∑ᵢ ηᵢ ‖xᵢ‖ᵢ²)^{1/2}`, the
vector field satisfies `osL(F(t, ·)) ≤ α(Γ) + ε` at every `t`, with `Γ` the gain matrix.  When `Γ`
is Hurwitz and `0 < c < -α(Γ)`, `ε = -α(Γ) - c` makes the network strongly infinitesimally
contracting with rate `c`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.3. -/
@[blueprint "ctds:thm:contractivity-interconnected"
  (title := "Network Contraction Theorem")
  (statement := /-- Let $E_1, \dots, E_r$ be finite-dimensional real normed spaces, with norms
    $\|\cdot\|_i$, and consider the interconnection
    \[ \dot{x}_i = \mathsf{F}_i(t, x_i, x_{-i}), \qquad i \in \{1, \dots, r\}, \]
    where $x_{-i}$ collects the states $x_j$, $j \ne i$, and each map
    $x \mapsto \mathsf{F}_i(t, x)$ is continuous.  Let $c_i \in \mathbb{R}$ and
    $\ell_{ij} \ge 0$ be such that
    \begin{enumerate}
    \item[(A1)] $\operatorname{osL}\bigl(x_i \mapsto \mathsf{F}_i(t, x_i, x_{-i})\bigr) \le -c_i$
      (\cref{def:oneSidedLipschitz}) for every $t$ and $x_{-i}$;
    \item[(A2)] $\|\mathsf{F}_i(t, x_i, x_{-i}) - \mathsf{F}_i(t, x_i, y_{-i})\|_i \le
      \sum_{j \ne i} \ell_{ij} \|x_j - y_j\|_j$ for every $t$ and all $x, y$.
    \end{enumerate}
    Let $\Gamma$ be the gain matrix (\cref{ctds:eq:gain-matrix}).  Then, for every
    $\varepsilon > 0$, there are weights $\eta \in \mathbb{R}^r_{>0}$ such that, in the weighted
    $\ell_2$ composite norm $\|x\|_\eta = \bigl(\sum_i \eta_i \|x_i\|_i^2\bigr)^{1/2}$
    (\cref{ctds:eq:gain-matrix:step-iii}), the one-sided Lipschitz constant
    (\cref{def:vectorNorm-oneSidedLipschitz}) of the vector field satisfies
    \[ \operatorname{osL}_\eta\bigl(\mathsf{F}(t, \cdot)\bigr) \le \alpha(\Gamma) + \varepsilon
      \qquad \text{for every } t. \]
    In particular, if $\Gamma$ is Hurwitz, then for every rate $c \in (0, -\alpha(\Gamma))$ the
    choice $\varepsilon = -\alpha(\Gamma) - c$ gives weights $\eta$, depending on $c$, in whose
    composite norm the interconnection is strongly infinitesimally contracting with rate $c$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.3. -/)
  (proof := /-- Fix $\varepsilon > 0$.

    \emph{Weights.}  $\Gamma$ is Metzler (\cref{ctds:eq:gain-matrix:metzler}).  Take $\delta > 0$
    small enough for \cref{ctds:eq:gain-matrix:step-ii}.  The matrix
    $\Gamma + \delta \mathbb{1}_r \mathbb{1}_r^\top$ is Metzler, so it has positive right and left
    eigenvectors $v$, $w$ for its spectral abscissa
    (\cref{lem:isMetzler-exists-pos-eigenvector-add-smul-vecMulVec-one},
    \cref{lem:isMetzler-exists-pos-eigenvector-add-smul-vecMulVec-one:left}), and
    $\eta = w \oslash v > 0$ satisfies
    $\Gamma^\top [\eta] + [\eta] \Gamma \preceq 2 (\alpha(\Gamma) + \varepsilon) [\eta]$.

    \emph{Pairing.}  Equip each $E_i$ with the regular pairing of its norm
    (\cref{def:regularPairing-ofNorm}); then
    $\pair{x}{y}_\eta = \sum_i \eta_i \pair{x_i}{y_i}_i$ is a regular pairing compatible with
    $\|\cdot\|_\eta$ (\cref{ctds:eq:gain-matrix:step-iii}).

    \emph{Incremental bound.}  Fix $t$, $x$, $y$ and write $e_j = \|x_j - y_j\|_j$.  For each
    $i$, the maps $f(z) = \mathsf{F}_i(t, z, x_{-i})$ and $g(z) = \mathsf{F}_i(t, z, y_{-i})$
    satisfy $f(x_i) = \mathsf{F}_i(t, x)$, $g(y_i) = \mathsf{F}_i(t, y)$ and, by (A1),
    $\operatorname{osL}(f) \le -c_i$.  Splitting the pairing through $f(y_i)$
    (\cref{thm:regularPairing-pairing-sub-le-of-oneSidedLipschitz-le}) and then (A2) at the
    states $(y_i, x_{-i})$ and $y$ give
    \[ \pair{\mathsf{F}_i(t, x) - \mathsf{F}_i(t, y)}{x_i - y_i}_i \le -c_i e_i^2 +
      \|\mathsf{F}_i(t, y_i, x_{-i}) - \mathsf{F}_i(t, y_i, y_{-i})\|_i \, e_i \le
      -c_i e_i^2 + \sum_{j \ne i} \ell_{ij} e_j e_i = e_i (\Gamma e)_i. \]
    Multiply by $\eta_i > 0$ and sum over $i$:
    \[ \pair{\mathsf{F}(t, x) - \mathsf{F}(t, y)}{x - y}_\eta \le e^\top [\eta] \Gamma e =
      \tfrac{1}{2} e^\top \bigl(\Gamma^\top [\eta] + [\eta] \Gamma\bigr) e \le
      (\alpha(\Gamma) + \varepsilon) \, e^\top [\eta] e =
      (\alpha(\Gamma) + \varepsilon) \|x - y\|_\eta^2. \]
    So the one-sided Lipschitz constant of $\mathsf{F}(t, \cdot)$ for the pairing
    $\pair{\cdot}{\cdot}_\eta$ is at most $\alpha(\Gamma) + \varepsilon$.

    \emph{Pairing independence.}  The field $\mathsf{F}(t, \cdot)$ is continuous: each component
    is, and on the finite-dimensional space $E_1 \times \dots \times E_r$ the norm
    $\|\cdot\|_\eta$ is equivalent to the product norm.  For a continuous field on an open set of a
    finite-dimensional space, the one-sided Lipschitz constant is the same for every compatible
    regular pairing (\cref{thm:regularPairing-oneSidedLipschitz-eq-ofNorm-oneSidedLipschitz}), so
    $\operatorname{osL}_\eta(\mathsf{F}(t, \cdot)) \le \alpha(\Gamma) + \varepsilon$. -/)]
theorem network_contraction {s : ContinuousSystem (Π i, E i) Unit Y}
    {F : ∀ i, ℝ → (Π j, E j) → E i}
    (hs : ∀ t x, s.F t x () = fun i => F i t x)
    (hF : ∀ i t, Continuous (F i t))
    {c : ι → ℝ}
    {ℓ : ι → ι → ℝ≥0}
    (hc : ∀ i t x, osL (fun z => F i t (Function.update x i z)) ≤ ((-c i : ℝ) : EReal))
    (hℓ : ∀ i t x y, ‖F i t x - F i t (Function.update y i (x i))‖ ≤
      ∑ j ∈ Finset.univ.erase i, ℓ i j * ‖x j - y j‖)
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (η : ι → ℝ) (hη : (diagonal η).PosDef), ∀ t,
      (VectorNorm.composite (fun i => VectorNorm.induced (LinearEquiv.refl ℝ (E i)))
          (VectorNorm.isMonotone_weightedEuclidean_diagonal hη)).oneSidedLipschitz univ
          (s.vectorField (fun _ => ()) t) ≤
        (((gainMatrix c ℓ).spectralAbscissa + ε : ℝ) : EReal) := by
  set Γ := gainMatrix c ℓ
  -- Weights: `η = w ⊘ v`, from positive right and left eigenvectors of `Γ + δ 𝟙 𝟙ᵀ` for its
  -- spectral abscissa, with `δ > 0` small; they satisfy `Γᵀ [η] + [η] Γ ⪯ 2 (α(Γ) + ε) [η]`
  obtain ⟨δ, hlmi, hδ : 0 < δ⟩ := ((eventually_lyapunovInequality_diagonal_div
    (isMetzler_gainMatrix c ℓ) hε).and self_mem_nhdsWithin).exists
  obtain ⟨v, hv, hΓv⟩ :=
    (isMetzler_gainMatrix c ℓ).exists_pos_eigenvector_add_smul_vecMulVec_one hδ
  obtain ⟨w, hw, hwΓ⟩ :=
    (isMetzler_gainMatrix c ℓ).exists_pos_left_eigenvector_add_smul_vecMulVec_one hδ
  set η : ι → ℝ := fun i => w i / v i
  have hη : (diagonal η).PosDef := posDef_diagonal_iff.2 fun i => div_pos (hw i) (hv i)
  refine ⟨η, hη, fun t => ?_⟩
  -- Pairing: the composite norm `‖·‖_η` has the regular pairing `⟦x; y⟧_η = ∑ᵢ ηᵢ ⟦xᵢ; yᵢ⟧ᵢ`
  set N := VectorNorm.composite (fun i => VectorNorm.induced (LinearEquiv.refl ℝ (E i)))
    (VectorNorm.isMonotone_weightedEuclidean_diagonal hη)
  set p := RegularPairing.weightedEuclideanComposite (fun i => RegularPairing.ofNorm (E i)) hη
  -- Pairing independence: the field is continuous, so its one-sided Lipschitz constant may be
  -- measured with `p`
  rw [show s.vectorField (fun _ => ()) t = fun x i => F i t x from funext (hs t)]
  have hcont : Continuous fun x : WithVectorNorm N =>
      WithVectorNorm.equiv N (fun i => F i t x.vec) :=
    (WithVectorNorm.continuousLinearEquiv N).continuous.comp ((continuous_pi fun i => hF i t).comp
      (WithVectorNorm.continuousLinearEquiv N).symm.continuous)
  rw [VectorNorm.oneSidedLipschitz, image_univ_of_surjective (WithVectorNorm.equiv N).surjective,
    ← p.oneSidedLipschitz_eq_ofNorm_oneSidedLipschitz isOpen_univ hcont.continuousOn,
    p.oneSidedLipschitz_le_iff]
  -- Incremental bound
  intro x _ y _
  set e : ι → ℝ := fun j => ‖x.vec j - y.vec j‖
  -- each block, through the state `(yᵢ, x₋ᵢ)`: `⟦Fᵢ(t, x) - Fᵢ(t, y); xᵢ - yᵢ⟧ᵢ ≤ eᵢ (Γ e)ᵢ`
  have hblock (i : ι) : RegularPairing.ofNorm (E i) (F i t x.vec - F i t y.vec)
      (x.vec i - y.vec i) ≤ e i * (Γ *ᵥ e) i :=
    calc RegularPairing.ofNorm (E i) (F i t x.vec - F i t y.vec) (x.vec i - y.vec i)
        ≤ -c i * e i ^ 2 + ‖F i t (Function.update x.vec i (y.vec i)) - F i t y.vec‖ * e i := by
          -- (A1): `osL(z ↦ Fᵢ(t, z, x₋ᵢ)) ≤ -cᵢ`
          simpa only [Function.update_eq_self] using
            (RegularPairing.ofNorm (E i)).pairing_sub_le_of_oneSidedLipschitz_le
              (g := fun z => F i t (Function.update y.vec i z)) (hc i t x.vec)
              (mem_univ (x.vec i)) (mem_univ (y.vec i))
      _ ≤ -c i * e i ^ 2 + (∑ j ∈ Finset.univ.erase i, ℓ i j * e j) * e i := by
          -- (A2) at the states `(yᵢ, x₋ᵢ)` and `y`
          have h := hℓ i t (Function.update x.vec i (y.vec i)) y.vec
          rw [Function.update_self, Function.update_eq_self] at h
          gcongr
          refine h.trans_eq (Finset.sum_congr rfl fun j hj => ?_)
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      _ = e i * (Γ *ᵥ e) i := by
          -- row `i` of `Γ`: `-cᵢ` on the diagonal, `ℓᵢⱼ` off it
          have hoff : ∑ j ∈ Finset.univ.erase i, Γ i j * e j =
              ∑ j ∈ Finset.univ.erase i, ℓ i j * e j := Finset.sum_congr rfl fun j hj => by
            simp only [Γ, gainMatrix, of_apply, (Finset.ne_of_mem_erase hj).symm, ↓reduceIte]
          rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hoff]
          simp only [Γ, gainMatrix, of_apply, ite_true]
          ring
  -- multiply by `ηᵢ > 0` and sum over `i`, with `‖x - y‖_η² = ⟦x - y; x - y⟧_η = ∑ᵢ ηᵢ eᵢ²`
  rw [← p.self]
  simp only [p, RegularPairing.weightedEuclideanComposite_apply]
  simp only [RegularPairing.self, WithVectorNorm.vec_sub, WithVectorNorm.equiv_apply, Pi.sub_apply]
  calc ∑ i, η i * RegularPairing.ofNorm (E i) (F i t x.vec - F i t y.vec) (x.vec i - y.vec i)
      ≤ ∑ i, η i * (e i * (Γ *ᵥ e) i) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hblock i) (div_pos (hw i) (hv i)).le
    _ = e ⬝ᵥ (diagonal η * Γ) *ᵥ e := by
        simp only [dotProduct, ← mulVec_mulVec, mulVec_diagonal]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = e ⬝ᵥ (Γᵀ * diagonal η + diagonal η * Γ) *ᵥ e / 2 := by
        -- `eᵀ Γᵀ [η] e = eᵀ [η] Γ e`, as `Γᵀ [η] = ([η] Γ)ᵀ`
        have hT : e ⬝ᵥ (Γᵀ * diagonal η) *ᵥ e = e ⬝ᵥ (diagonal η * Γ) *ᵥ e := by
          rw [show Γᵀ * diagonal η = (diagonal η * Γ)ᵀ by rw [transpose_mul, diagonal_transpose],
            dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
        rw [add_mulVec, dotProduct_add, hT]
        ring
    _ ≤ e ⬝ᵥ ((2 * (Γ.spectralAbscissa + ε)) • diagonal η) *ᵥ e / 2 := by
        -- the Lyapunov inequality
        have h := (Matrix.le_iff.mp (hlmi v w hv hw hΓv hwΓ)).dotProduct_mulVec_nonneg e
        rw [star_trivial, sub_mulVec, dotProduct_sub, sub_nonneg] at h
        gcongr
    _ = (Γ.spectralAbscissa + ε) * (e ⬝ᵥ diagonal η *ᵥ e) := by
        rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
        ring
    _ = (Γ.spectralAbscissa + ε) * ∑ i, η i * ‖x.vec i - y.vec i‖ ^ 2 := by
        simp only [dotProduct, mulVec_diagonal]
        exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

/-- **Network Contraction Theorem for two subsystems on a product**: let the components
`F₁ : X × Z → X` and `F₂ : X × Z → Z` of a field on `X × Z` be continuous, `F₁(t, ·, z)`
one-sided Lipschitz with `-c 0` and `F₂(t, x, ·)` with `-c 1`, and let `F₁(t, x, ·)` be
`ℓ 0 1`-Lipschitz and `F₂(t, ·, z)` be `ℓ 1 0`-Lipschitz.  Then for every `ε > 0` some norm on
`X × Z` gives `osL(F(t, ·)) ≤ α(Γ) + ε` at every `t`, with `Γ` the gain matrix of the two
subsystems. -/
@[blueprint "thm:network-contraction-prod"
  (title := "Network Contraction Theorem for two subsystems on a product")
  (statement := /-- Let $X$ and $Z$ be finite-dimensional real normed spaces and consider the
    interconnection $\dot x = \mathsf{F}_1(t, x, z)$, $\dot z = \mathsf{F}_2(t, x, z)$ on
    $X \times Z$, with $\mathsf{F}_1(t, \cdot)$ and $\mathsf{F}_2(t, \cdot)$ continuous on
    $X \times Z$ for every $t$.  Let $c_1, c_2 \in \mathbb{R}$ and $\ell_{12}, \ell_{21} \ge 0$
    be such that, for every $t$, $x$ and $z$,
    $\operatorname{osL}\bigl(\mathsf{F}_1(t, \cdot, z)\bigr) \le -c_1$,
    $\operatorname{osL}\bigl(\mathsf{F}_2(t, x, \cdot)\bigr) \le -c_2$
    (\cref{def:oneSidedLipschitz}), $\mathsf{F}_1(t, x, \cdot)$ is $\ell_{12}$-Lipschitz and
    $\mathsf{F}_2(t, \cdot, z)$ is $\ell_{21}$-Lipschitz.  Let $\Gamma$ be the gain matrix
    (\cref{ctds:eq:gain-matrix}) with rates $c_1, c_2$ and gains $\ell_{12}, \ell_{21}$.  Then for
    every $\varepsilon > 0$ there is a norm $N$ on $X \times Z$ (\cref{def:vectorNorm}) such that
    \[ \operatorname{osL}_N\bigl(\mathsf{F}(t, \cdot)\bigr) \le \alpha(\Gamma) + \varepsilon
      \qquad \text{for every } t \]
    (\cref{def:vectorNorm-oneSidedLipschitz}), where
    $\mathsf{F} = (\mathsf{F}_1, \mathsf{F}_2)$. -/)
  (proof := /-- Identify $X \times Z$ with the product $E_1 \times E_2$ of the family
    $E_1 = X$, $E_2 = Z$ by the linear isometry $(x, z) \mapsto (x, z)$, and the field
    $\mathsf{F}$ with the network field of two blocks.  Hypotheses (A1) and (A2) of the
    Network Contraction Theorem (\cref{ctds:thm:contractivity-interconnected}) hold with rates
    $c_1, c_2$ and gains $\ell_{12}, \ell_{21}$: for block $1$,
    $\|\mathsf{F}_1(t, x, z) - \mathsf{F}_1(t, x, z')\| \le \ell_{12} \|z - z'\|$, and
    symmetrically for block $2$.  The theorem gives weights $\eta$ and the composite norm
    $\|(x_1, x_2)\|_\eta$ with the bound for the network field.  Pull this norm back to
    $X \times Z$ along the identification; the one-sided Lipschitz constant of the field in the
    pulled-back norm is that of the network field in $\|\cdot\|_\eta$, since the identification
    is linear and conjugates the two fields. -/)]
theorem network_contraction_prod {X : Type u} {Z : Type v} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z]
    {s : ContinuousSystem (X × Z) Unit Y}
    {F₁ : ℝ → X → Z → X}
    {F₂ : ℝ → X → Z → Z}
    (hs : ∀ t p, s.F t p () = (F₁ t p.1 p.2, F₂ t p.1 p.2))
    (hF₁ : ∀ t, Continuous (Function.uncurry (F₁ t)))
    (hF₂ : ∀ t, Continuous (Function.uncurry (F₂ t)))
    {c : Fin 2 → ℝ}
    {ℓ : Fin 2 → Fin 2 → ℝ≥0}
    (hc₁ : ∀ t z, osL (fun x => F₁ t x z) ≤ ((-c 0 : ℝ) : EReal))
    (hc₂ : ∀ t x, osL (F₂ t x) ≤ ((-c 1 : ℝ) : EReal))
    (hℓ₁₂ : ∀ t x, LipschitzWith (ℓ 0 1) (F₁ t x))
    (hℓ₂₁ : ∀ t z, LipschitzWith (ℓ 1 0) (fun x => F₂ t x z))
    {ε : ℝ}
    (hε : 0 < ε) :
    ∃ N : VectorNorm ℝ (X × Z), ∀ t,
      N.oneSidedLipschitz univ (s.vectorField (fun _ => ()) t) ≤
        (((gainMatrix c ℓ).spectralAbscissa + ε : ℝ) : EReal) := by
  -- the blocks `E₁ = X` and `E₂ = Z`, lifted to the universe of `X × Z` (`u`, `v` are the
  -- universes of `X` and `Z`)
  let B : Fin 2 → Type (max u v) := ![ULift.{v} X, ULift.{u} Z]
  let _ : ∀ i, NormedAddCommGroup (B i) := Fin.cases
    (inferInstance : NormedAddCommGroup (ULift.{v} X))
    (Fin.cases (inferInstance : NormedAddCommGroup (ULift.{u} Z)) finZeroElim)
  let _ : ∀ i, NormedSpace ℝ (B i) := Fin.cases
    (inferInstance : NormedSpace ℝ (ULift.{v} X))
    (Fin.cases (inferInstance : NormedSpace ℝ (ULift.{u} Z)) finZeroElim)
  have : ∀ i, FiniteDimensional ℝ (B i) := Fin.cases
    (inferInstance : FiniteDimensional ℝ (ULift.{v} X))
    (Fin.cases (inferInstance : FiniteDimensional ℝ (ULift.{u} Z)) finZeroElim)
  -- the network field of the two blocks
  let G : ∀ i, ℝ → (Π j, B j) → B i := Fin.cases
    (fun t y => ULift.up (F₁ t (ULift.down (y 0)) (ULift.down (y 1))))
    (Fin.cases (fun t y => ULift.up (F₂ t (ULift.down (y 0)) (ULift.down (y 1)))) finZeroElim)
  have hG : ∀ i t, Continuous (G i t) := by
    have h₀ : Continuous fun y : Π j, B j => (ULift.down (y 0) : X) :=
      continuous_uliftDown.comp (continuous_apply 0)
    have h₁ : Continuous fun y : Π j, B j => (ULift.down (y 1) : Z) :=
      continuous_uliftDown.comp (continuous_apply 1)
    intro i t
    fin_cases i
    · exact continuous_uliftUp.comp ((hF₁ t).comp (h₀.prodMk h₁))
    · exact continuous_uliftUp.comp ((hF₂ t).comp (h₀.prodMk h₁))
  -- (A1): the rates `c 0`, `c 1`, read through the isometries `X ≃ ULift X`, `Z ≃ ULift Z`
  have hc : ∀ i t x, oneSidedLipschitz univ (fun z => G i t (Function.update x i z)) ≤
      ((-c i : ℝ) : EReal) := by
    intro i t x
    fin_cases i
    · have h := oneSidedLipschitz_conj (LinearIsometryEquiv.ulift.{0, u, v} ℝ X).symm univ
        (fun x' => F₁ t x' (ULift.down (x 1)))
      rw [image_univ_of_surjective (LinearIsometryEquiv.surjective _)] at h
      exact h.trans_le (hc₁ t _)
    · have h := oneSidedLipschitz_conj (LinearIsometryEquiv.ulift.{0, v, u} ℝ Z).symm univ
        (F₂ t (ULift.down (x 0)))
      rw [image_univ_of_surjective (LinearIsometryEquiv.surjective _)] at h
      exact h.trans_le (hc₂ t _)
  -- (A2): the gains `ℓ 0 1`, `ℓ 1 0`
  have hℓ : ∀ i t x y, ‖G i t x - G i t (Function.update y i (x i))‖ ≤
      ∑ j ∈ Finset.univ.erase i, ℓ i j * ‖x j - y j‖ := by
    intro i t x y
    fin_cases i
    · calc ‖G 0 t x - G 0 t (Function.update y 0 (x 0))‖
          = ‖F₁ t (ULift.down (x 0)) (ULift.down (x 1)) -
              F₁ t (ULift.down (x 0)) (ULift.down (y 1))‖ := rfl
        _ ≤ ℓ 0 1 * ‖ULift.down (x 1) - ULift.down (y 1)‖ := (hℓ₁₂ t _).norm_sub_le _ _
        _ = ∑ j ∈ Finset.univ.erase 0, ℓ 0 j * ‖x j - y j‖ := by
          rw [show Finset.univ.erase (0 : Fin 2) = {1} by decide, Finset.sum_singleton]
          rfl
    · calc ‖G 1 t x - G 1 t (Function.update y 1 (x 1))‖
          = ‖F₂ t (ULift.down (x 0)) (ULift.down (x 1)) -
              F₂ t (ULift.down (y 0)) (ULift.down (x 1))‖ := rfl
        _ ≤ ℓ 1 0 * ‖ULift.down (x 0) - ULift.down (y 0)‖ :=
          (hℓ₂₁ t _).norm_sub_le _ _
        _ = ∑ j ∈ Finset.univ.erase 1, ℓ 1 j * ‖x j - y j‖ := by
          rw [show Finset.univ.erase (1 : Fin 2) = {0} by decide, Finset.sum_singleton]
          rfl
  obtain ⟨η, hη, h⟩ := network_contraction
    (s := (⟨fun t y _ i => G i t y, fun _ _ _ => ()⟩ : ContinuousSystem (Π i, B i) Unit Unit))
    (fun _ _ => rfl) hG hc hℓ hε
  set M := VectorNorm.composite (fun i => VectorNorm.induced (LinearEquiv.refl ℝ (B i)))
    (VectorNorm.isMonotone_weightedEuclidean_diagonal hη)
  -- pull the composite norm back along `X × Z ≃ Π i, B i`, `(x, z) ↦ (x, z)`
  let e : (X × Z) ≃ₗ[ℝ] Π i, B i :=
    ((LinearIsometryEquiv.ulift.{0, u, v} ℝ X).symm.toLinearEquiv.prodCongr
      (LinearIsometryEquiv.ulift.{0, v, u} ℝ Z).symm.toLinearEquiv).trans
      (LinearEquiv.piFinTwo ℝ B).symm
  refine ⟨M.comap e.toLinearMap e.injective, fun t => le_of_eq_of_le ?_ (h t)⟩
  -- `e` is an isometry from `X × Z` carrying the pulled-back norm onto `Π i, B i` carrying `M`
  rw [VectorNorm.oneSidedLipschitz, VectorNorm.oneSidedLipschitz,
    ← oneSidedLipschitz_conj (WithVectorNorm.comapLinearIsometryEquiv M e),
    image_univ_of_surjective (WithVectorNorm.equiv _).surjective,
    image_univ_of_surjective (WithVectorNorm.equiv _).surjective,
    image_univ_of_surjective (WithVectorNorm.comapLinearIsometryEquiv M e).surjective]
  -- `e` conjugates the two fields
  congr 1
  funext y
  change WithVectorNorm.of M (e (s.F t (e.symm y.vec) ())) =
    WithVectorNorm.of M fun i => G i t y.vec
  rw [hs]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- **Every one-sided Lipschitz bound holds on a point**: on a space with at most one vector,
`osL_N(F) ≤ b` on every `C`, in every norm `N` and for every `b`.  This is the case of a network
without subsystems. -/
@[blueprint "lem:vectorNorm-oneSidedLipschitz-le-of-subsingleton"
  (title := "Every one-sided Lipschitz bound holds on a point")
  (latexEnv := "lemma")
  (statement := /-- Let $V$ be a real vector space with at most one vector, $N$ a norm on $V$
    (\cref{def:vectorNorm}), $C \subseteq V$ and $F : V \to V$.  Then
    $\operatorname{osL}_N(F) \le b$ on $C$ (\cref{def:vectorNorm-oneSidedLipschitz}) for every
    $b \in [-\infty, \infty]$. -/)
  (proof := /-- There are no two distinct vectors, so the supremum defining the one-sided
    Lipschitz constant is over the empty set: it is $-\infty$. -/)]
theorem _root_.VectorNorm.oneSidedLipschitz_le_of_subsingleton {V : Type*} [AddCommGroup V]
    [Module ℝ V] [Subsingleton V] (N : VectorNorm ℝ V) {C : Set V} {F : V → V} {b : EReal} :
    N.oneSidedLipschitz C F ≤ b :=
  oneSidedLipschitz_le_of_forall fun _ _ _ _ hxy =>
    (hxy ((WithVectorNorm.equiv N).symm.injective (Subsingleton.elim _ _))).elim

/-- **Contraction from the aggregate Metzler majorant of the Jacobian**: for a system on
`ℝⁿ = ℝ^{n₁} × ⋯ × ℝ^{n_r}` with local norms `‖·‖ᵢ` and a monotonic aggregating norm, if at every
`(t, x)` the vector field has Jacobian `DF(t, x)` with `μ_agg(⌈DF(t, x)⌉) ≤ -c`, then
`osL(F(t, ·)) ≤ -c` in the composite norm at every `t`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Remarks 7.4(ii). -/
@[blueprint "ctds:thm:contractivity-interconnected:jacobian"
  (title := "Contraction from the aggregate Metzler majorant of the Jacobian")
  (statement := /-- Let $\|\cdot\|_i$ be local norms on $\mathbb{R}^{n_i}$,
    $\|\cdot\|_{\mathrm{agg}}$ a monotonic aggregating norm on $\mathbb{R}^r$ and
    $\|\cdot\|_{\mathrm{comp}}$ the composite norm on $\mathbb{R}^n$, $n = n_1 + \dots + n_r$
    (\cref{def:vectorNorm-stackedComposite}).  Suppose that, for every $t$, the vector field
    $x \mapsto \mathsf{F}(t, x)$ is differentiable at every $x$ with Jacobian matrix
    $D\mathsf{F}(t, x)$ (\cref{def:hasJacobianAt}), and that, for some $c \in \mathbb{R}$,
    \[ \mu_{\mathrm{agg}}\bigl(\lceil D\mathsf{F}(t, x) \rceil\bigr) \le -c
      \qquad \text{for all } (t, x), \]
    with the aggregate Metzler majorant (\cref{ctds:eq:aggregate-Metzler-majorant}).  Then the
    one-sided Lipschitz constant in the composite norm
    (\cref{def:vectorNorm-oneSidedLipschitz}) satisfies
    $\operatorname{osL}_{\mathrm{comp}}(\mathsf{F}(t, \cdot)) \le -c$ for every $t$; for $c > 0$
    the system is strongly infinitesimally contracting with rate $c$ in
    $\|\cdot\|_{\mathrm{comp}}$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Remarks~7.4(ii). -/)
  (proof := /-- Fix $t$.  If $n = 0$, the space $\mathbb{R}^0$ is a point and the one-sided
    Lipschitz constant is $-\infty$ (\cref{def:oneSidedLipschitz}).  Let $n \ge 1$.  On the open
    convex set $\mathbb{R}^n$, the Jacobian test in the
    composite norm (\cref{thm:vectorNorm-oneSidedLipschitz-eq-iSup-logNorm}) gives
    $\operatorname{osL}_{\mathrm{comp}}(\mathsf{F}(t, \cdot)) =
    \sup_x \mu_{\mathrm{comp}}(D\mathsf{F}(t, x))$.  For each $x$, the upper bound of the composite
    log norm (\cref{ctds:eq:bound:Strom-Dahlquist:b:upper}) gives
    $\mu_{\mathrm{comp}}(D\mathsf{F}(t, x)) \le
    \mu_{\mathrm{agg}}(\lceil D\mathsf{F}(t, x) \rceil) \le -c$. -/)]
theorem oneSidedLipschitz_le_of_logNorm_aggregateMetzlerMajorant_le {m : ι → Type*}
    [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)] {U : Type*}
    {s : ContinuousSystem ((Σ i, m i) → ℝ) U Y}
    {u : ℝ → U}
    (N : ∀ i, VectorNorm ℝ (m i → ℝ))
    {Nagg : VectorNorm ℝ (ι → ℝ)}
    (hagg : Nagg.IsMonotone)
    {J : ℝ → ((Σ i, m i) → ℝ) → Matrix (Σ i, m i) (Σ i, m i) ℝ}
    (hJ : ∀ t x, HasJacobianAt (s.vectorField u t) (J t x) x)
    {c : ℝ}
    (hμ : ∀ t x, Nagg.logNorm (aggregateMetzlerMajorant N (J t x)) ≤ -c)
    (t : ℝ) :
    (VectorNorm.stackedComposite N hagg).oneSidedLipschitz univ (s.vectorField u t) ≤
      ((-c : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty (Σ i, m i) with _ | _
  · -- `ℝ⁰` is a point
    exact VectorNorm.oneSidedLipschitz_le_of_subsingleton _
  rw [VectorNorm.oneSidedLipschitz_eq_iSup_logNorm _ isOpen_univ convex_univ
    fun x _ => hJ t x]
  exact iSup₂_le fun x _ => EReal.coe_le_coe_iff.2
    ((logNorm_stackedComposite_le_logNorm_aggregateMetzlerMajorant N hagg _).trans (hμ t x))

/-- **Acyclic interconnections**: let the network satisfy the hypotheses of the Network
Contraction Theorem, and let its interconnection graph have no directed cycle: following edges
`j → i` with gain `ℓᵢⱼ > 0`, `i ≠ j`, no node ever leads back to itself (cascades are the typical
example).  Then for every `c₀` below all the rates `cᵢ` there are weights `η > 0` such that, in the
weighted ℓ₂ composite norm `‖x‖_η`, the vector field satisfies `osL(F(t, ·)) ≤ -c₀` at every `t`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Corollary 7.5. -/
@[blueprint "ctds:cor:dag-interconnections"
  (title := "Acyclic interconnections of contracting systems")
  (latexEnv := "corollary")
  (statement := /-- Consider the interconnection of \cref{ctds:thm:contractivity-interconnected},
    with each $x \mapsto \mathsf{F}_i(t, x)$ continuous, satisfying (A1) and (A2) there.  Assume
    that the interconnection graph, with an edge from node $j$ to node $i \ne j$ whenever
    $\ell_{ij} > 0$, is acyclic: it has no directed cycle.  Then, for every $c_0$ with
    $c_0 < c_i$ for all $i$, there are weights $\eta \in \mathbb{R}^r_{>0}$ such that, in the
    weighted $\ell_2$ composite norm $\|\cdot\|_\eta$ (\cref{ctds:eq:gain-matrix:step-iii}),
    \[ \operatorname{osL}_\eta\bigl(\mathsf{F}(t, \cdot)\bigr) \le -c_0
      \qquad \text{for every } t \]
    (\cref{def:vectorNorm-oneSidedLipschitz}).  In particular, for every rate
    $c_0 \in (0, \min_i c_i)$ the interconnection is strongly infinitesimally contracting with
    rate $c_0$ in a composite norm depending on $c_0$.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Corollary~7.5. -/)
  (proof := /-- If $r = 0$, the state space is $\{0\}$ and every one-sided Lipschitz constant on
    it is $-\infty$ (\cref{def:oneSidedLipschitz}); take any weights.  Let $r \ge 1$.

    \emph{The spectral abscissa of $\Gamma$.}  For a node $i$ let $\rho(i)$ be the number of
    nodes $j$ with a directed path from $j$ to $i$.  If there is an edge $j \to i$, every node with
    a path to $j$ has a path to $i$, and $j$ has a path to $i$ but none to itself, since the graph
    is acyclic; so $\rho(j) < \rho(i)$.  An off-diagonal entry $\Gamma_{ij} = \ell_{ij}$ is nonzero
    only for an edge $j \to i$, so $\Gamma_{ij} \ne 0$ and $i \ne j$ imply $\rho(j) < \rho(i)$.
    Hence $\Gamma$ is block triangular for the nodes listed by decreasing $\rho$, and each diagonal
    block, formed by the nodes of one rank, is diagonal with entries $-c_i$.  By
    \cref{lem:blockTriangular-spectralAbscissa} and \cref{ctds:eq:diagonal-lognorm:alpha},
    $\alpha(\Gamma) = \max_i (-c_i) < -c_0$.

    \emph{Conclusion.}  Apply \cref{ctds:thm:contractivity-interconnected} with
    $\varepsilon = -c_0 - \alpha(\Gamma) > 0$: the weights it gives satisfy
    $\operatorname{osL}_\eta(\mathsf{F}(t, \cdot)) \le \alpha(\Gamma) + \varepsilon = -c_0$. -/)]
theorem network_contraction_of_acyclic {s : ContinuousSystem (Π i, E i) Unit Y}
    {F : ∀ i, ℝ → (Π j, E j) → E i}
    (hs : ∀ t x, s.F t x () = fun i => F i t x)
    (hF : ∀ i t, Continuous (F i t))
    {c : ι → ℝ}
    {ℓ : ι → ι → ℝ≥0}
    (hc : ∀ i t x, osL (fun z => F i t (Function.update x i z)) ≤ ((-c i : ℝ) : EReal))
    (hℓ : ∀ i t x y, ‖F i t x - F i t (Function.update y i (x i))‖ ≤
      ∑ j ∈ Finset.univ.erase i, ℓ i j * ‖x j - y j‖)
    (hacyc : ∀ i, ¬ Relation.TransGen (fun j k => k ≠ j ∧ 0 < ℓ k j) i i)
    {c₀ : ℝ}
    (hc₀ : ∀ i, c₀ < c i) :
    ∃ (η : ι → ℝ) (hη : (diagonal η).PosDef), ∀ t,
      (VectorNorm.composite (fun i => VectorNorm.induced (LinearEquiv.refl ℝ (E i)))
          (VectorNorm.isMonotone_weightedEuclidean_diagonal hη)).oneSidedLipschitz univ
          (s.vectorField (fun _ => ()) t) ≤ ((-c₀ : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty ι with _ | _
  · -- no subsystems: the state space is a point
    exact ⟨0, posDef_diagonal_iff.2 isEmptyElim, fun _ =>
      VectorNorm.oneSidedLipschitz_le_of_subsingleton _⟩
  classical
  -- the rank `ρ(i)` of a node: its number of ancestors; an edge `j → i` gives `ρ(j) < ρ(i)`
  set R : ι → ι → Prop := fun j k => k ≠ j ∧ 0 < ℓ k j
  set ρ : ι → ℕ := fun i => (Finset.univ.filter fun j => Relation.TransGen R j i).card
  have hρ {i j : ι} (hij : i ≠ j) (hℓij : 0 < ℓ i j) : ρ j < ρ i := by
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun k hk => ?_).2 ⟨j, ?_, ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hk.tail ⟨hij, hℓij⟩
    · simpa using Relation.TransGen.single ⟨hij, hℓij⟩
    · simpa using hacyc j
  -- listing the nodes by increasing rank makes `Γ` lower triangular
  have hΓ : (gainMatrix c ℓ).BlockTriangular fun i => OrderDual.toDual (ρ i) := fun i j hji => by
    have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hji
    simp only [gainMatrix, of_apply, hij, ↓reduceIte, NNReal.coe_eq_zero]
    by_contra h
    exact lt_asymm (OrderDual.toDual_lt_toDual.1 hji) (hρ hij (pos_iff_ne_zero.2 h))
  -- its diagonal blocks are diagonal, so `α(Γ) = maxᵢ (-cᵢ) < -c₀`
  have hα : (gainMatrix c ℓ).spectralAbscissa < -c₀ := by
    rw [hΓ.spectralAbscissa_eq_sup', Finset.sup'_lt_iff]
    intro a ha
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    have : Nonempty {j // OrderDual.toDual (ρ j) = OrderDual.toDual (ρ i)} := ⟨⟨i, rfl⟩⟩
    have hdiag : ((gainMatrix c ℓ).toSquareBlock (fun i => OrderDual.toDual (ρ i))
        (OrderDual.toDual (ρ i))).IsDiag := fun k l hkl => by
      have hkl' : k.1 ≠ l.1 := fun h => hkl (Subtype.ext h)
      simp only [toSquareBlock_def, gainMatrix, of_apply, hkl', ↓reduceIte, NNReal.coe_eq_zero]
      by_contra h
      exact (hρ hkl' (pos_iff_ne_zero.2 h)).ne (by simpa using l.2.trans k.2.symm)
    rw [spectralAbscissa_eq_sup'_of_isDiag hdiag, Finset.sup'_lt_iff]
    intro k _
    simp only [toSquareBlock_def, gainMatrix, of_apply, ↓reduceIte]
    linarith [hc₀ k.1]
  -- the Network Contraction Theorem with `ε = -c₀ - α(Γ) > 0`
  obtain ⟨η, hη, h⟩ := network_contraction hs hF hc hℓ (sub_pos.2 hα)
  exact ⟨η, hη, fun t => (h t).trans_eq (congrArg _ (add_sub_cancel _ _))⟩

end Network

namespace Network

variable {ι : Type*} [DecidableEq ι]

/-! ## Discrete time -/

/-- **The discrete-time gain matrix of a network**: `(Γ_d)ᵢᵢ = γᵢ` and `(Γ_d)ᵢⱼ = ℓᵢⱼ` for
`i ≠ j`, built from the contraction factors `γᵢ` of the subsystems and the interconnection gains
`ℓᵢⱼ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 7.6.1. -/
@[blueprint "ctds:eq:interconnected-dt:gain-matrix"
  (title := "Gain matrix of a discrete-time network")
  (statement := /-- For nonnegative numbers $\gamma_1, \dots, \gamma_r$ and $\ell_{ij}$,
    $i \ne j$, the \emph{discrete-time gain matrix} $\Gamma_{\mathrm{d}} \in
    \mathbb{R}^{r \times r}$ is
    \[
      (\Gamma_{\mathrm{d}})_{ij} =
      \begin{cases}
        \gamma_i, & \text{if } j = i, \\
        \ell_{ij}, & \text{if } j \ne i.
      \end{cases}
    \]

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~7.6.1. -/)]
noncomputable def discreteGainMatrix (γ : ι → ℝ≥0) (ℓ : ι → ι → ℝ≥0) : Matrix ι ι ℝ :=
  of fun i j => if i = j then γ i else ℓ i j

/-- **The discrete-time gain matrix is nonnegative**: its entries are the factors `γᵢ ≥ 0` and
the gains `ℓᵢⱼ ≥ 0`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 7.6.1. -/
@[blueprint "ctds:eq:interconnected-dt:gain-matrix:nonnegative"
  (title := "The discrete-time gain matrix of a network is nonnegative")
  (latexEnv := "lemma")
  (statement := /-- The discrete-time gain matrix $\Gamma_{\mathrm{d}}$
    (\cref{ctds:eq:interconnected-dt:gain-matrix}) is nonnegative (\cref{def:isNonnegative}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Section~7.6.1. -/)
  (proof := /-- Its entries are $\gamma_i \ge 0$ and $\ell_{ij} \ge 0$. -/)]
theorem isNonnegative_discreteGainMatrix (γ : ι → ℝ≥0) (ℓ : ι → ι → ℝ≥0) :
    IsNonnegative (discreteGainMatrix γ ℓ) :=
  fun i j => by
    simp only [discreteGainMatrix, of_apply]
    split_ifs <;> exact NNReal.coe_nonneg _

variable [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  {Y : Type*}

/-- **Discrete-time Network Contraction Theorem**: let the components `Fᵢ` of a discrete-time
network be `γᵢ`-Lipschitz in their own state, uniformly in the others and in `k`, and depend on
the other states with gains `ℓᵢⱼ`,
`‖Fᵢ(k, xᵢ, x₋ᵢ) - Fᵢ(k, xᵢ, y₋ᵢ)‖ ≤ ∑_{j ≠ i} ℓᵢⱼ ‖xⱼ - yⱼ‖`.  Then for every `q > ρ(Γ_d)` there is
a monotonic aggregating norm whose composite norm of the local norms satisfies
`‖F(k, x) - F(k, y)‖_comp ≤ q ‖x - y‖_comp` for all `k`, `x`, `y`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Theorem 7.17. -/
@[blueprint "ctds:thm:contractivity-interconnected-dt"
  (title := "Discrete-time Network Contraction Theorem")
  (statement := /-- Let $E_1, \dots, E_r$ be real normed spaces, with norms $\|\cdot\|_i$, and
    consider the discrete-time interconnection
    \[ x_i(k+1) = \mathsf{F}_i\bigl(k, x_i(k), x_{-i}(k)\bigr), \qquad i \in \{1, \dots, r\}, \]
    where $x_{-i}$ collects the states $x_j$, $j \ne i$.  Let $\gamma_i \ge 0$ and
    $\ell_{ij} \ge 0$ be such that
    \begin{enumerate}
    \item[(A1-DT)] each map $x_i \mapsto \mathsf{F}_i(k, x_i, x_{-i})$ is Lipschitz with
      constant $\gamma_i$, for every $k$ and $x_{-i}$;
    \item[(A2-DT)] $\|\mathsf{F}_i(k, x_i, x_{-i}) - \mathsf{F}_i(k, x_i, y_{-i})\|_i \le
      \sum_{j \ne i} \ell_{ij} \|x_j - y_j\|_j$ for every $k$ and all $x, y$.
    \end{enumerate}
    Then, for every $q > \rho(\Gamma_{\mathrm{d}})$, with the discrete-time gain matrix
    $\Gamma_{\mathrm{d}}$ (\cref{ctds:eq:interconnected-dt:gain-matrix}), there is a monotonic
    aggregating norm on $\mathbb{R}^r$ such that, in the composite norm
    $\|\cdot\|_{\mathrm{comp}}$ (\cref{ctds:thm:composite-norm-majorants:i}) of the local norms
    $\|\cdot\|_i$,
    \[ \|\mathsf{F}(k, x) - \mathsf{F}(k, y)\|_{\mathrm{comp}} \le q \|x - y\|_{\mathrm{comp}}
      \qquad \text{for all } k, x, y. \]
    In particular, for $\rho(\Gamma_{\mathrm{d}}) < q < 1$ the interconnection is strongly
    contracting with factor $q$ in this composite norm.

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems} (ed.~2),
    Theorem~7.17. -/)
  (proof := /-- \emph{Choice of the aggregating norm.}  Let $\varepsilon = q -
    \rho(\Gamma_{\mathrm{d}}) > 0$.  The matrix $\Gamma_{\mathrm{d}}$ is nonnegative
    (\cref{ctds:eq:interconnected-dt:gain-matrix:nonnegative}).  Take $\delta > 0$ as in
    \cref{ctds:fact:optimal-norms-nonnegative:epsilon-optimal} (with $p = 2$, say); the matrix
    $\Gamma_{\mathrm{d}} + \delta \mathbb{1}_r \mathbb{1}_r^\top$ is positive, so it has positive
    right and left eigenvectors $v$, $w$ for its spectral radius
    (\cref{lem:isPositive-exists-pos-perron-eigenvector},
    \cref{lem:isPositive-exists-pos-perron-eigenvector:left}).  The resulting diagonally weighted
    norm $\|\cdot\|_{\mathrm{agg}}$ is monotonic
    (\cref{ctds:sec:properties-norms:weighted-lpNorm-diagonal-monotone}) and
    $\varepsilon$-optimal for $\Gamma_{\mathrm{d}}$, so
    $\|\Gamma_{\mathrm{d}}\|_{\mathrm{agg}} \le \rho(\Gamma_{\mathrm{d}}) + \varepsilon = q$.

    \emph{Incremental bound.}  Fix $k$, $x$, $y$ and write $e_j = \|x_j - y_j\|_j$.  For each
    $i$, insert the state $(y_i, x_{-i})$:
    \[ \|\mathsf{F}_i(k, x) - \mathsf{F}_i(k, y)\|_i \le
      \|\mathsf{F}_i(k, x_i, x_{-i}) - \mathsf{F}_i(k, y_i, x_{-i})\|_i +
      \|\mathsf{F}_i(k, y_i, x_{-i}) - \mathsf{F}_i(k, y_i, y_{-i})\|_i
      \le \gamma_i e_i + \sum_{j \ne i} \ell_{ij} e_j = (\Gamma_{\mathrm{d}} e)_i, \]
    by (A1-DT) at $x_{-i}$ and (A2-DT) at the states $(y_i, x_{-i})$ and $y$.  By the domination
    lemma (\cref{lem:vectorNorm-composite-le-opNorm-mul-composite}) with the matrix
    $\Gamma_{\mathrm{d}}$,
    $\|\mathsf{F}(k, x) - \mathsf{F}(k, y)\|_{\mathrm{comp}} \le
    \|\Gamma_{\mathrm{d}}\|_{\mathrm{agg}} \|x - y\|_{\mathrm{comp}} \le
    q \|x - y\|_{\mathrm{comp}}$. -/)]
theorem discrete_network_contraction {s : DiscreteSystem (Π i, E i) Unit Y}
    {F : ∀ i, ℕ → (Π j, E j) → E i}
    (hs : ∀ k x, s.F k x () = fun i => F i k x)
    {γ : ι → ℝ≥0}
    {ℓ : ι → ι → ℝ≥0}
    (hγ : ∀ i k x, LipschitzWith (γ i) fun z => F i k (Function.update x i z))
    (hℓ : ∀ i k x y, ‖F i k x - F i k (Function.update y i (x i))‖ ≤
      ∑ j ∈ Finset.univ.erase i, ℓ i j * ‖x j - y j‖)
    {q : ℝ}
    (hq : (discreteGainMatrix γ ℓ).realSpectralRadius < q) :
    ∃ (Nagg : VectorNorm ℝ (ι → ℝ)) (hagg : Nagg.IsMonotone), ∀ k x y,
      VectorNorm.composite (fun i => VectorNorm.induced (LinearEquiv.refl ℝ (E i))) hagg
          (s.F k x () - s.F k y ()) ≤
        q * VectorNorm.composite (fun i => VectorNorm.induced (LinearEquiv.refl ℝ (E i))) hagg
          (x - y) := by
  set Γd := discreteGainMatrix γ ℓ
  -- Choice of the aggregating norm: `‖·‖_{2,[η]}`, `ε`-optimal for `Γ_d` with `ε = q - ρ(Γ_d)`,
  -- weighted by positive right and left Perron eigenvectors of `Γ_d + δ 𝟙 𝟙ᵀ`, `δ > 0` small
  obtain ⟨δ, hopt, hδ : 0 < δ⟩ := ((eventually_isEpsilonOptimal_weighted_lpNorm_diagonal
    (isNonnegative_discreteGainMatrix γ ℓ) 2 2 (sub_pos.2 hq)).and self_mem_nhdsWithin).exists
  have hB : (Γd + δ • vecMulVec 1 1).IsPositive := fun i j => by
    simp only [Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.one_apply, mul_one,
      smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (isNonnegative_discreteGainMatrix γ ℓ i j) hδ
  obtain ⟨v, hv, hBv⟩ := hB.exists_pos_perron_eigenvector
  obtain ⟨w, hw, hwB⟩ := hB.exists_pos_perron_left_eigenvector
  have hη := VectorNorm.isUnit_diagonal_sqrt_div hv hw
  set Nagg := (VectorNorm.lpNorm ℝ 2).weighted hη
  -- `‖Γ_d‖_{2,[η]} ≤ ρ(Γ_d) + ε = q`
  have hΓd : Nagg.opNorm Γd ≤ q := by
    linarith [(VectorNorm.isEpsilonOptimal_iff_opNorm_mem_Icc.1 (hopt v w hv hw hBv hwB hη)).2]
  refine ⟨_, VectorNorm.isMonotone_weighted_lpNorm_diagonal 2 hη, fun k x y => ?_⟩
  -- Incremental bound
  set e : ι → ℝ := fun j => ‖x j - y j‖
  -- each block, through the state `(yᵢ, x₋ᵢ)`: `‖Fᵢ(k, x) - Fᵢ(k, y)‖ᵢ ≤ (Γ_d e)ᵢ`
  have hblock (i : ι) : ‖F i k x - F i k y‖ ≤ (Γd *ᵥ e) i :=
    calc ‖F i k x - F i k y‖
        ≤ ‖F i k x - F i k (Function.update x i (y i))‖ +
            ‖F i k (Function.update x i (y i)) - F i k y‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ γ i * e i + ∑ j ∈ Finset.univ.erase i, ℓ i j * e j := by
          gcongr
          · -- (A1-DT): `z ↦ Fᵢ(k, z, x₋ᵢ)` is `γᵢ`-Lipschitz
            simpa only [Function.update_eq_self, dist_eq_norm] using
              (hγ i k x).dist_le_mul (x i) (y i)
          · -- (A2-DT) at the states `(yᵢ, x₋ᵢ)` and `y`
            have h := hℓ i k (Function.update x i (y i)) y
            rw [Function.update_self, Function.update_eq_self] at h
            refine h.trans_eq (Finset.sum_congr rfl fun j hj => ?_)
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      _ = (Γd *ᵥ e) i := by
          -- row `i` of `Γ_d`: `γᵢ` on the diagonal, `ℓᵢⱼ` off it
          have hoff : ∑ j ∈ Finset.univ.erase i, Γd i j * e j =
              ∑ j ∈ Finset.univ.erase i, ℓ i j * e j := Finset.sum_congr rfl fun j hj => by
            simp only [Γd, discreteGainMatrix, of_apply, (Finset.ne_of_mem_erase hj).symm,
              ↓reduceIte]
          rw [mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hoff]
          simp only [Γd, discreteGainMatrix, of_apply, ite_true]
  -- the domination lemma with the matrix `Γ_d`
  set Ncomp := VectorNorm.composite (fun i => VectorNorm.induced (LinearEquiv.refl ℝ (E i)))
    (VectorNorm.isMonotone_weighted_lpNorm_diagonal 2 hη)
  rw [hs, hs]
  calc Ncomp ((fun i => F i k x) - fun i => F i k y)
      ≤ Nagg.opNorm Γd * Ncomp (x - y) := VectorNorm.composite_le_opNorm_mul_composite _ _ hblock
    _ ≤ q * Ncomp (x - y) := by gcongr

end Network
