/-
Copyright (c) 2026 Anand Gokhale. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anand Gokhale
-/
module

public import Mathlib.Analysis.Calculus.TangentCone.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Architect

/-!
# Tangent cones

The tangent (contingent) cone of a set `S` at `x` is Mathlib's `posTangentConeAt S x`: the limits
of `c_k d_k` with `c_k ≥ 0`, `d_k → 0` and `x + d_k ∈ S`.  For `x` in the closure of `S` it is
the set of `z` with `liminf_{h → 0⁺} dist(x + h z, S) / h = 0`.  This file computes it for
orthants `{x | a ≤ x}` and boxes `{x | a ≤ x ≤ b}` of `n → ℝ`: the product of the
one-dimensional cones, one sign condition for each active face.
-/

@[expose] public section

open Set Filter Topology Metric

/-- **The tangent cone as a distance liminf.**  For `x` in the closure of `S`, the tangent cone
`posTangentConeAt S x` is the set of `z` with `liminf_{h → 0⁺} infDist (x + h • z) S / h = 0`.
For `h > 0` the quotient lies in `[0, ‖z‖]`, so the `liminf` is a genuine one. -/
@[blueprint "lem:posTangentConeAt-eq-liminf-infDist"
  (title := "Tangent cone as a distance liminf")
  (latexEnv := "lemma")
  (statement := /-- Let $S$ be a subset of a real normed space $E$ and $x \in \overline{S}$.  The
    tangent cone to $S$ at $x$, the limits of $c_k d_k$ with $c_k \ge 0$, $d_k \to 0$ and
    $x + d_k \in S$, is
    \[
      \Bigl\{ z \in E : \liminf_{h \to 0^{+}} \frac{\mathrm{dist}(x + h z, S)}{h} = 0 \Bigr\}.
    \] -/)
  (proof := /-- Since $\mathrm{dist}(x, S) = 0$, for $h > 0$ we have
    $0 \le \mathrm{dist}(x + h z, S)/h \le \|z\|$, so the liminf is a real number.
    ($\subseteq$) For $z = 0$ the quotient vanishes.  For $z \ne 0$, $c_k d_k \to z$ and
    $d_k \to 0$ force $c_k \to \infty$; with $h_k = 1/c_k \to 0^{+}$,
    $\mathrm{dist}(x + h_k z, S)/h_k \le \|x + h_k z - (x + d_k)\|/h_k = \|z - c_k d_k\| \to 0$.
    ($\supseteq$) Choose $h_k \to 0^{+}$ with $\mathrm{dist}(x + h_k z, S)/h_k \to 0$ and
    $p_k \in S$ with $\|x + h_k z - p_k\| \le \mathrm{dist}(x + h_k z, S) + h_k^2$.  Then
    $d_k = p_k - x \to 0$, and with $c_k = 1/h_k$,
    $\|c_k d_k - z\| = \|p_k - x - h_k z\|/h_k \to 0$. -/)]
theorem posTangentConeAt_eq_liminf_infDist {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E}
    {x : E}
    (hx : x ∈ closure S) :
    posTangentConeAt S x =
      {z | liminf (fun h : ℝ => infDist (x + h • z) S / h) (𝓝[>] 0) = 0} := by
  -- for `h > 0` the quotient lies in `[0, ‖z‖]`, since `infDist x S = 0`
  have hbound (z : E) : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      0 ≤ infDist (x + h • z) S / h ∧ infDist (x + h • z) S / h ≤ ‖z‖ := by
    filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
    refine ⟨div_nonneg infDist_nonneg hh.le, (div_le_iff₀ hh).2 ?_⟩
    calc infDist (x + h • z) S ≤ infDist x S + dist (x + h • z) x := infDist_le_infDist_add_dist
      _ = ‖z‖ * h := by
        simp [infDist_zero_of_mem_closure hx, norm_smul, abs_of_pos hh, mul_comm]
  ext z
  have hcobdd := isCoboundedUnder_ge_of_eventually_le _ ((hbound z).mono fun _ => And.right)
  have hbdd := isBoundedUnder_of_eventually_ge ((hbound z).mono fun _ => And.left)
  simp only [mem_ofPred_eq]
  constructor
  · intro hz
    refine le_antisymm ?_ (le_liminf_of_le hcobdd ((hbound z).mono fun _ => And.left))
    rcases eq_or_ne z 0 with rfl | hz₀
    · -- for `z = 0` the quotient vanishes
      refine liminf_le_of_frequently_le (.of_forall fun h => ?_) hbdd
      simp [infDist_zero_of_mem_closure hx]
    -- `z = lim c k • d k` with `d k → 0` and `x + d k ∈ S`
    obtain ⟨α, l, hl, c, d, hd, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hz
    -- eventually `c k * ‖d k‖ = ‖c k • d k‖ > ‖z‖ / 2 > 0`, so `c k > 0`
    have hlarge : ∀ᶠ k in l, ‖z‖ / 2 < c k * ‖d k‖ := by
      have := (continuous_norm.tendsto z).comp hcd
      filter_upwards [this.eventually_const_lt (half_lt_self (norm_pos_iff.2 hz₀))] with k hk
      simpa [NNReal.smul_def, norm_smul] using hk
    have hcpos : ∀ᶠ k in l, 0 < (c k : ℝ) := hlarge.mono fun k hk =>
      pos_of_mul_pos_left ((half_pos (norm_pos_iff.2 hz₀)).trans hk) (norm_nonneg _)
    -- `c k → ∞` because `d k → 0`, so `h k = 1 / c k → 0⁺`
    have hc : Tendsto (fun k => (c k : ℝ)⁻¹) l (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hcpos.mono fun k hk => inv_pos.2 hk⟩
      refine squeeze_zero' (.of_forall fun k => inv_nonneg.2 (c k).2)
        ((hlarge.and hcpos).mono fun k hk => ?_) (by simpa using hd.norm.const_mul (2 / ‖z‖))
      · rw [inv_le_iff_one_le_mul₀ hk.2, mul_assoc, div_mul_eq_mul_div, one_le_div₀
          (norm_pos_iff.2 hz₀)]
        linarith [hk.1]
    -- `infDist (x + h k • z) S / h k ≤ ‖c k • d k - z‖ → 0`
    refine le_of_forall_pos_le_add fun ε hε => liminf_le_of_frequently_le (hc.frequently ?_) hbdd
    refine Eventually.frequently ?_
    filter_upwards [hcpos, hds, (tendsto_iff_norm_sub_tendsto_zero.1 hcd).eventually
      (gt_mem_nhds hε)] with k hk hkS hkε
    calc infDist (x + (c k : ℝ)⁻¹ • z) S / (c k : ℝ)⁻¹
        ≤ dist (x + (c k : ℝ)⁻¹ • z) (x + d k) / (c k : ℝ)⁻¹ := by
          gcongr
          exact infDist_le_dist_of_mem hkS
      _ = ‖c k • d k - z‖ := by
          rw [dist_add_left, div_inv_eq_mul, dist_eq_norm, NNReal.smul_def, norm_sub_rev _ z,
            mul_comm]
          conv_rhs => rw [← smul_inv_smul₀ hk.ne' z, ← smul_sub, norm_smul,
            Real.norm_of_nonneg hk.le]
      _ ≤ 0 + ε := by rw [zero_add]; exact hkε.le
  · intro hz
    -- `0` is a cluster value of the quotient as `h → 0⁺`: along the nontrivial filter `l` of
    -- those `h → 0⁺` at which the quotient tends to `0`, play the role of `h_k`
    have hclust : MapClusterPt 0 (𝓝[>] 0) fun h : ℝ => infDist (x + h • z) S / h := by
      have : MapClusterPt (liminf (fun h : ℝ => infDist (x + h • z) S / h) (𝓝[>] 0)) (𝓝[>] 0)
          fun h : ℝ => infDist (x + h • z) S / h :=
        ClusterPt.limsInf hcobdd hbdd
      rwa [hz] at this
    let l := comap (fun h : ℝ => infDist (x + h • z) S / h) (𝓝 0) ⊓ 𝓝[>] 0
    have : l.NeBot := neBot_inf_comap_iff_map'.2 hclust
    have hquot : Tendsto (fun h : ℝ => infDist (x + h • z) S / h) l (𝓝 0) :=
      tendsto_comap.mono_left inf_le_left
    have hl₀ : Tendsto id l (𝓝 0) := tendsto_id.mono_left (inf_le_right.trans nhdsWithin_le_nhds)
    have hpos : ∀ᶠ h in l, 0 < h := mem_inf_of_right self_mem_nhdsWithin
    -- nearly closest points `p h ∈ S`: `dist (x + h • z) (p h) < infDist (x + h • z) S + h ^ 2`
    have hS : S.Nonempty := closure_nonempty_iff.1 ⟨x, hx⟩
    have : ∀ h : ℝ, 0 < h → ∃ p ∈ S, dist (x + h • z) p < infDist (x + h • z) S + h ^ 2 :=
      fun h hh => (infDist_lt_iff hS).1 (lt_add_of_pos_right _ (by positivity))
    choose! p hpS hp using this
    -- `c h • d h → z` with `c h = 1 / h` and `d h = p h - x`:
    -- `‖c h • d h - z‖ < infDist (x + h • z) S / h + h → 0`
    have hcd : Tendsto (fun h : ℝ => (h⁻¹).toNNReal • (p h - x)) l (𝓝 z) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) (hpos.mono fun h hh => ?_)
        (by simpa using hquot.add hl₀)
      calc ‖(h⁻¹).toNNReal • (p h - x) - z‖ = ‖h⁻¹ • (p h - (x + h • z))‖ := by
            rw [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.2 hh.le)]
            congr 1
            rw [smul_sub, smul_sub, smul_add, inv_smul_smul₀ hh.ne']
            abel
        _ = dist (x + h • z) (p h) / h := by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hh.le), dist_comm, dist_eq_norm,
              inv_mul_eq_div]
        _ ≤ (infDist (x + h • z) S + h ^ 2) / h := by gcongr; exact (hp h hh).le
        _ = infDist (x + h • z) S / h + id h := by rw [id, add_div, sq, mul_self_div_self]
    refine mem_tangentConeAt_of_seq l (fun h => (h⁻¹).toNNReal) (fun h => p h - x) ?_
      (hpos.mono fun h hh => by simpa using hpS h hh) hcd
    -- `d h = h • (c h • d h) → 0 • z = 0`
    have := hl₀.smul hcd
    rw [zero_smul] at this
    refine this.congr' (hpos.mono fun h hh => ?_)
    simp [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.2 hh.le), smul_smul, hh.ne']

/-- **The cone condition on a closed set holds everywhere once it holds on the boundary.**  For
a closed set `S`, `f x ∈ posTangentConeAt S x` at every boundary point `x` if and only if at every
point of `S`: at an interior point the tangent cone is the whole space. -/
@[blueprint "lem:forall-mem-frontier-posTangentConeAt-iff"
  (title := "Cone condition on the boundary and on the set")
  (latexEnv := "lemma")
  (statement := /-- Let $S$ be a closed subset of a real normed space $E$ and $f : E \to E$.  Then
    $f(x)$ lies in the tangent cone to $S$ at $x$ for every $x \in \partial S$ if and only if it
    does for every $x \in S$. -/)
  (proof := /-- Since $S$ is closed, $\partial S \subseteq S$.  Conversely, a point of $S$ not on
    $\partial S$ is an interior point of $S$, where the tangent cone is all of $E$. -/)]
theorem IsClosed.forall_mem_frontier_posTangentConeAt_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E]
    {S : Set E}
    (hS : IsClosed S)
    {f : E → E} :
    (∀ x ∈ frontier S, f x ∈ posTangentConeAt S x) ↔ ∀ x ∈ S, f x ∈ posTangentConeAt S x := by
  refine ⟨fun h x hx => ?_, fun h x hx => h x (hS.frontier_subset hx)⟩
  by_cases hint : x ∈ interior S
  · rw [posTangentConeAt, tangentConeAt_of_mem_nhds (mem_interior_iff_mem_nhds.1 hint)]
    trivial
  · exact h x ⟨subset_closure hx, hint⟩

/-- **The tangent cone of a box** `{y | a ≤ y ≤ b}` of `n → ℝ` at `x`: the vectors `z` with
`z i ≥ 0` where `x i = a i` and `z i ≤ 0` where `x i = b i`. -/
@[blueprint "lem:posTangentConeAt-Icc-pi"
  (title := "Tangent cone of a box")
  (latexEnv := "lemma")
  (statement := /-- For $a \le x \le b$ in $\mathbb{R}^n$, the tangent cone
    to the box $\prod_i [a_i, b_i]$ at $x$ is
    $\{z : z_i \ge 0 \text{ if } x_i = a_i, \text{ and } z_i \le 0 \text{ if } x_i = b_i\}$. -/)
  (proof := /-- If $x + d_k$ lies in the box then $d_{k,i} \ge 0$ where $x_i = a_i$ and
    $d_{k,i} \le 0$ where $x_i = b_i$, and these closed conditions pass to $\lim c_k d_k$.
    Conversely, for such $z$, $x + h z$ lies in the box for all small $h > 0$: the active
    coordinates move inward and the inactive ones have room. -/)]
theorem posTangentConeAt_Icc_pi {n : Type*} [Finite n] {a b x : n → ℝ}
    (hx : x ∈ Icc a b) :
    posTangentConeAt (Icc a b) x =
      {z | ∀ i, (x i = a i → 0 ≤ z i) ∧ (x i = b i → z i ≤ 0)} := by
  ext z
  constructor
  · -- `z = lim c_k • d_k` with `c_k ≥ 0` and `x + d_k` in the box: on an active face the sign of
    -- `d_k i` is forced, and the closed sign condition passes to the limit
    intro hz
    obtain ⟨α, l, hl, c, d, -, hds, hcd⟩ := exists_fun_of_mem_tangentConeAt hz
    refine fun i => ⟨fun hi => ?_, fun hi => ?_⟩
    · refine ge_of_tendsto ((continuous_apply i).tendsto z |>.comp hcd) (hds.mono fun k hk => ?_)
      have hk : a i ≤ x i + d k i := hk.1 i
      simpa [NNReal.smul_def] using mul_nonneg (c k).2 (by linarith : 0 ≤ d k i)
    · refine le_of_tendsto ((continuous_apply i).tendsto z |>.comp hcd) (hds.mono fun k hk => ?_)
      have hk : x i + d k i ≤ b i := hk.2 i
      simpa [NNReal.smul_def] using
        mul_nonpos_of_nonneg_of_nonpos (c k).2 (by linarith : d k i ≤ 0)
  · -- `x + h • z` stays in the box for all small `h ≥ 0`: the active coordinates move inward
    -- and the inactive ones have room
    intro hz
    have hlim : Tendsto (fun h : NNReal => x + h • z) (𝓝 0) (𝓝 x) :=
      (by fun_prop : Continuous fun h : NNReal => x + h • z).tendsto' 0 x (by simp)
    refine mem_tangentConeAt_of_add_smul_mem (l := 𝓝[≠] (0 : NNReal)) tendsto_id
      (Eventually.filter_mono nhdsWithin_le_nhds ?_)
    simp only [mem_Icc, Pi.le_def, ← forall_and]
    refine eventually_all.2 fun i => ?_
    have hlimi := ((continuous_apply i).tendsto x).comp hlim
    simp only [id, Pi.add_apply, Pi.smul_apply, NNReal.smul_def, smul_eq_mul]
    refine Eventually.and ?_ ?_
    · rcases (hx.1 i).eq_or_lt with hi | hi
      · exact .of_forall fun h =>
          hi.le.trans <| le_add_of_nonneg_right (mul_nonneg h.2 ((hz i).1 hi.symm))
      · exact (hlimi.eventually_const_lt hi).mono fun h => le_of_lt
    · rcases (hx.2 i).eq_or_lt with hi | hi
      · exact .of_forall fun h =>
          add_le_of_le_of_nonpos hi.le (mul_nonpos_of_nonneg_of_nonpos h.2 ((hz i).2 hi))
      · exact (hlimi.eventually_lt_const hi).mono fun h => le_of_lt

/-- **The tangent cone of an orthant** `{y | a ≤ y}` of `n → ℝ` at `x`: the vectors `z` with
`z i ≥ 0` where `x i = a i`. -/
@[blueprint "lem:posTangentConeAt-Ici-pi"
  (title := "Tangent cone of an orthant")
  (latexEnv := "lemma")
  (statement := /-- For $a \le x$ in $\mathbb{R}^n$, the tangent cone
    to the orthant $\{y : a \le y\}$ at $x$ is
    $\{z : z_i \ge 0 \text{ whenever } x_i = a_i\}$. -/)
  (proof := /-- The tangent cone depends only on the set near $x$, and near $x$ the orthant
    agrees with the box $\prod_i [a_i, x_i + 1]$, whose upper faces are all inactive at $x$.
    Apply \cref{lem:posTangentConeAt-Icc-pi}. -/)]
theorem posTangentConeAt_Ici_pi {n : Type*} [Finite n] {a x : n → ℝ}
    (hx : x ∈ Ici a) :
    posTangentConeAt (Ici a) x = {z | ∀ i, x i = a i → 0 ≤ z i} := by
  -- near `x` the orthant agrees with the box `Icc a (x + 1)`, whose upper faces are inactive
  have hnear : Iic (x + 1) ∈ 𝓝 x := by
    rw [← pi_univ_Iic]
    exact set_pi_mem_nhds finite_univ fun i _ => Iic_mem_nhds (by simp)
  have hagree : Ici a ∩ Iic (x + 1) = Icc a (x + 1) ∩ Iic (x + 1) := by
    rw [Ici_inter_Iic, inter_eq_left.2 Icc_subset_Iic_self]
  calc posTangentConeAt (Ici a) x
      = posTangentConeAt (Icc a (x + 1)) x :=
        tangentConeAt_congr (nhdsWithin_eq_nhdsWithin' hnear hagree)
    _ = {z | ∀ i, x i = a i → 0 ≤ z i} := by
        rw [posTangentConeAt_Icc_pi ⟨hx, by simp [Pi.le_def]⟩]
        ext z
        simp
