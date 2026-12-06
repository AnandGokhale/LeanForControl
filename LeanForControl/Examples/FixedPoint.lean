import LeanForControl.Analysis.ConvexAnalysis.Prox
import LeanForControl.Analysis.FixedPoint
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Rat

/-!
# Examples: fixed points

Worked examples on metric spaces and fixed points that the rest of the library does not use: a
scalar Picard iteration, the incompleteness of `ℚ`, three metric spaces with an unusual distance
(`PosRealLog`, `ArcSphere n`, `PuncturedPlane`) and their completeness, affine scalar maps,
Euclidean projections and the saturation, expansive maps, the Newton–Raphson method as a
contraction, Ćirić's quasi-contractions, and minimal invariant sets of a contraction with a
compact disturbance.
-/

open Set Filter Topology Metric Function InnerProductGeometry
open scoped NNReal ENNReal Pointwise Lipschitz RealInnerProductSpace

/-! ## A scalar Picard iteration -/

-- The Picard iteration of `T x = x/3 + 2` from `x₀ = 1` starts `x₁ = 7/3`, `x₂ = 25/9`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 1.1.
example {T : ℝ → ℝ}
    (hT : ∀ x, T x = x / 3 + 2) :
    T 1 = 7 / 3 ∧ T (T 1) = 25 / 9 := by
  norm_num [hT]

-- The map `T x = x/3 + 2` has the unique fixed point `3`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 1.1.
example {T : ℝ → ℝ}
    (hT : ∀ x, T x = x / 3 + 2)
    (x : ℝ) :
    IsFixedPt T x ↔ x = 3 := by
  rw [IsFixedPt, hT]
  constructor <;> intro h <;> linarith

-- The Picard iteration of `T x = x/3 + 2` from `x₀ = 1` converges to `3`: `T` is a contraction
-- with factor `1/3` and fixed point `3`; apply `ContractingWith.banach_tendstoFixedPt`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 1.1.
example {T : ℝ → ℝ}
    (hT : ∀ x, T x = x / 3 + 2) :
    Tendsto (fun k => T^[k] 1) atTop (𝓝 3) := by
  refine ContractingWith.banach_tendstoFixedPt (ℓ := 1 / 3)
    ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩ (by norm_num [IsFixedPt, hT]) 1
  rw [hT, hT, Real.dist_eq, Real.dist_eq, show x / 3 + 2 - (y / 3 + 2) = (x - y) / 3 by ring,
    abs_div]
  norm_num
  linarith

/-! ## Three metric spaces -/

/-- The positive reals with the **logarithmic distance** `d(x, y) = |log (x / y)|`: the metric
induced by `log` from `ℝ` (`PosRealLog.dist_eq`). -/
structure PosRealLog where
  /-- The underlying real number. -/
  val : ℝ
  /-- It is positive. -/
  pos : 0 < val

noncomputable instance : MetricSpace PosRealLog :=
  MetricSpace.induced (fun x => Real.log x.val)
    (fun x y h => by
      obtain ⟨a, ha⟩ := x
      obtain ⟨b, hb⟩ := y
      simp only [PosRealLog.mk.injEq]
      exact Real.log_injOn_pos ha hb h)
    inferInstance

/-- The distance of `PosRealLog` is `|log (x / y)|`. -/
theorem PosRealLog.dist_eq (x y : PosRealLog) : dist x y = |Real.log (x.val / y.val)| := by
  rw [Real.log_div x.pos.ne' y.pos.ne']
  exact Real.dist_eq _ _

/-- The unit sphere of `ℝⁿ⁺¹` with the **arc-length distance**, the angle between two unit vectors
(`ArcSphere.dist_eq`: it is `arccos ⟪x, y⟫`). -/
structure ArcSphere (n : ℕ) where
  /-- The underlying vector of `ℝⁿ⁺¹`. -/
  val : EuclideanSpace ℝ (Fin (n + 1))
  /-- It has Euclidean norm `1`. -/
  norm_eq_one : ‖val‖ = 1

/-- A unit vector is nonzero. -/
theorem ArcSphere.val_ne_zero {n : ℕ} (x : ArcSphere n) : x.val ≠ 0 :=
  norm_ne_zero_iff.1 (by rw [x.norm_eq_one]; exact one_ne_zero)

noncomputable instance (n : ℕ) : MetricSpace (ArcSphere n) where
  dist x y := angle x.val y.val
  dist_self x := angle_self x.val_ne_zero
  dist_comm _ _ := angle_comm _ _
  dist_triangle _ _ _ := angle_le_angle_add_angle _ _ _
  eq_of_dist_eq_zero {x y} h := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    obtain ⟨-, r, hr, rfl⟩ := angle_eq_zero_iff.1 h
    have : r = 1 := by simpa [norm_smul, hx, abs_of_pos hr] using hy
    subst this
    simp

/-- The arc-length distance between unit vectors is `arccos ⟪x, y⟫`. -/
theorem ArcSphere.dist_eq {n : ℕ} (x y : ArcSphere n) : dist x y = Real.arccos ⟪x.val, y.val⟫ := by
  change angle x.val y.val = _
  rw [angle, x.norm_eq_one, y.norm_eq_one, mul_one, div_one]

/-- The punctured plane `ℝ² ∖ {0}` with the **logarithmic radial distance**
`d(x, y) = |log ‖x‖ - log ‖y‖| + θ`, `θ` the angle between `x` and `y`. -/
structure PuncturedPlane where
  /-- The underlying vector of `ℝ²`. -/
  val : EuclideanSpace ℝ (Fin 2)
  /-- It is nonzero. -/
  ne_zero : val ≠ 0

noncomputable instance : MetricSpace PuncturedPlane where
  dist x y := |Real.log ‖x.val‖ - Real.log ‖y.val‖| + angle x.val y.val
  dist_self x := by simp [angle_self x.ne_zero]
  dist_comm x y := by rw [abs_sub_comm, angle_comm]
  dist_triangle x y z := by
    have := angle_le_angle_add_angle x.val y.val z.val
    have := abs_sub_le (Real.log ‖x.val‖) (Real.log ‖y.val‖) (Real.log ‖z.val‖)
    linarith
  eq_of_dist_eq_zero {x y} h := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    -- both summands are nonnegative and add up to `0`, so both vanish
    obtain ⟨hlog, ha⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (angle_nonneg x y)).1 h
    -- equal logarithms: equal norms
    have hn : ‖x‖ = ‖y‖ := Real.log_injOn_pos (norm_pos_iff.2 hx) (norm_pos_iff.2 hy)
      (sub_eq_zero.1 (abs_eq_zero.1 hlog))
    -- zero angle: `y` is a positive multiple `r • x`, and equal norms force `r = 1`
    obtain ⟨-, r, hr, rfl⟩ := angle_eq_zero_iff.1 ha
    have : r = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr] at hn
      have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
      field_simp at hn
      linarith
    subst this
    simp

/-- The distance of `PuncturedPlane`. -/
theorem PuncturedPlane.dist_eq (x y : PuncturedPlane) :
    dist x y = |Real.log ‖x.val‖ - Real.log ‖y.val‖| + angle x.val y.val :=
  rfl

/-! ## The rationals are not complete -/

-- The rational sequence `(1 + 1/k)^k` is a Cauchy sequence in `ℚ`: it converges to `e` in `ℝ`
-- (Mathlib `Real.tendsto_one_add_div_pow_exp`) and `ℚ → ℝ` preserves distances.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 1.2.
example : CauchySeq fun k : ℕ => (1 + 1 / (k : ℚ)) ^ k := by
  refine Rat.isUniformEmbedding_coe_real.isUniformInducing.cauchy_map_iff.1 ?_
  simpa [CauchySeq, Filter.map_map, Function.comp_def] using
    (Real.tendsto_one_add_div_pow_exp 1).cauchySeq

/-- Euler's number `e = exp 1` is irrational: if `e = p/q`, then `q!(e − Σ_{k≤q} 1/k!)` is an
integer in `(0, 1)`. -/
theorem irrational_exp_one : Irrational (Real.exp 1) := by
  rintro ⟨q, hq⟩
  set n := q.den
  set S := ∑ m ∈ Finset.range (n + 1), (1 : ℝ) ^ m / m.factorial
  -- `n! e` and `n! S` are integers
  obtain ⟨N, hN⟩ : ∃ N : ℤ, (N : ℝ) = n.factorial * (Real.exp 1 - S) := by
    obtain ⟨c, hc⟩ := Nat.dvd_factorial q.pos le_rfl
    refine ⟨c * q.num - ((∑ m ∈ Finset.range (n + 1), n.factorial / m.factorial : ℕ) : ℤ), ?_⟩
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Nat.cast_sum,
      Finset.sum_congr rfl fun m hm => Nat.cast_div
        (Nat.factorial_dvd_factorial (Finset.mem_range_succ_iff.1 hm)) (by positivity),
      mul_sub, Finset.mul_sum, ← hq, Rat.cast_def, hc]
    congr 1
    · push_cast
      field_simp
    · simp [div_eq_mul_inv]
  have hf : (0 : ℝ) < n.factorial := by positivity
  -- `0 < n! (e − S)`: the next term of the series is positive
  have h0 : 0 < N := by
    have hS : S + 1 ^ (n + 1) / (n + 1).factorial ≤ Real.exp 1 := by
      rw [← Finset.sum_range_succ]
      exact Real.sum_le_exp_of_nonneg zero_le_one (n + 2)
    have hnext : (0 : ℝ) < 1 ^ (n + 1) / (n + 1).factorial := by positivity
    exact_mod_cast (hN ▸ mul_pos hf (by linarith) : (0 : ℝ) < N)
  -- `n! (e − S) < 1`: the tail is at most `(n + 2) / ((n + 1)! (n + 1))`
  have h1 : N < 1 := by
    have h := Real.exp_bound' zero_le_one le_rfl (Nat.succ_pos n)
    have hn : (1 : ℝ) ≤ n := by exact_mod_cast q.pos
    rw [Nat.factorial_succ] at h
    push_cast at h
    have : (N : ℝ) < 1 := by
      rw [hN, ← lt_div_iff₀' hf]
      calc Real.exp 1 - S
          ≤ 1 ^ (n + 1) * (↑n + 1 + 1) / ((↑n + 1) * ↑n.factorial * (↑n + 1)) := by linarith
        _ < 1 / n.factorial := by
          rw [one_pow, div_lt_div_iff₀ (by positivity) hf]
          nlinarith [mul_pos hf (by nlinarith : (0 : ℝ) < n * n + n - 1)]
    exact_mod_cast this
  omega

-- The rational sequence `(1 + 1/k)^k` has no limit in `ℚ`: a rational limit would be `e`, which is
-- irrational (not in Mathlib).  With `e = Σ 1/k!` (Mathlib `Real.exp_eq_exp_ℝ`,
-- `NormedSpace.exp_eq_tsum_div`), `e = p/q` makes `q!(e − Σ_{k≤q} 1/k!)` an integer in `(0, 1)`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 1.2.
example (q : ℚ) :
    ¬ Tendsto (fun k : ℕ => (1 + 1 / (k : ℚ)) ^ k) atTop (𝓝 q) := fun h =>
  irrational_exp_one ⟨q, tendsto_nhds_unique
    (by simpa [Function.comp_def] using (Rat.continuous_coe_real.tendsto q).comp h)
    (Real.tendsto_one_add_div_pow_exp 1)⟩

-- `ℚ` is not complete: the Cauchy sequence `(1 + 1/k)^k` has no limit in `ℚ`.
-- Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Section 1.2.
example : ¬ CompleteSpace ℚ := by
  intro _
  obtain ⟨q, hq⟩ := cauchySeq_tendsto_of_complete (u := fun k : ℕ => (1 + 1 / (k : ℚ)) ^ k) <|
    Rat.isUniformEmbedding_coe_real.isUniformInducing.cauchy_map_iff.1 <| by
      simpa [CauchySeq, Filter.map_map, Function.comp_def] using
        (Real.tendsto_one_add_div_pow_exp 1).cauchySeq
  exact irrational_exp_one ⟨q, tendsto_nhds_unique
    (by simpa [Function.comp_def] using (Rat.continuous_coe_real.tendsto q).comp hq)
    (Real.tendsto_one_add_div_pow_exp 1)⟩

/-! ## Complete metric spaces -/

/-- The positive reals with the logarithmic distance are complete.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.1(i). -/
instance PosRealLog.completeSpace : CompleteSpace PosRealLog := by
  -- `log` is an isometry of `PosRealLog` onto `ℝ`, which is complete
  have hφ : Isometry fun x : PosRealLog => Real.log x.val := Isometry.of_dist_eq fun _ _ => rfl
  rw [completeSpace_iff_isComplete_range hφ.isUniformInducing]
  convert (isComplete_univ : IsComplete (univ : Set ℝ))
  exact eq_univ_of_forall fun a => ⟨⟨Real.exp a, Real.exp_pos a⟩, Real.log_exp a⟩

/-- The unit sphere with the arc-length distance is complete.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.1(v). -/
instance ArcSphere.completeSpace (n : ℕ) : CompleteSpace (ArcSphere n) := by
  have hcos (x y : ArcSphere n) :
      ‖x.val - y.val‖ ^ 2 = 2 - 2 * Real.cos (angle x.val y.val) := by
    rw [norm_sub_sq_real, ← cos_angle_mul_norm_mul_norm, x.norm_eq_one, y.norm_eq_one]
    ring
  -- the chordal and arc-length distances are Lipschitz equivalent
  have chord_le (x y : ArcSphere n) : ‖x.val - y.val‖ ≤ dist x y := by
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) dist_nonneg two_ne_zero).1 ?_
    rw [hcos]
    change _ ≤ angle x.val y.val ^ 2
    linarith [Real.one_sub_sq_div_two_le_cos (x := angle x.val y.val)]
  have le_arc (x y : ArcSphere n) : dist x y ≤ Real.pi / 2 * ‖x.val - y.val‖ := by
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, hcos]
    change angle x.val y.val ^ 2 ≤ _
    calc angle x.val y.val ^ 2
        = (Real.pi / 2) ^ 2 * (2 - 2 * (1 - 2 / Real.pi ^ 2 * angle x.val y.val ^ 2)) := by
          field_simp
          ring
      _ ≤ _ := by
          gcongr
          exact Real.cos_le_one_sub_mul_cos_sq
            (by rw [abs_of_nonneg (angle_nonneg _ _)]; exact angle_le_pi _ _)
  refine Metric.complete_of_cauchySeq_tendsto fun s hs => ?_
  -- a Cauchy sequence for the arc length is Cauchy for the chord, so converges in `ℝⁿ⁺¹`
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete <|
    (LipschitzWith.mk_one (f := fun x : ArcSphere n => x.val) fun x y => by
      simpa [dist_eq_norm] using chord_le x y).uniformContinuous.comp_cauchySeq hs
  -- the limit lies on the closed sphere
  have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 <| isClosed_sphere.mem_of_tendsto hv <|
    Eventually.of_forall fun k => mem_sphere_zero_iff_norm.2 (s k).norm_eq_one
  refine ⟨⟨v, hv1⟩, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  refine squeeze_zero (fun _ => dist_nonneg) (fun k => le_arc (s k) ⟨v, hv1⟩) ?_
  simpa using (tendsto_iff_norm_sub_tendsto_zero.1 hv).const_mul (Real.pi / 2)

/-- The punctured plane with the logarithmic radial distance is complete.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.1(vi). -/
instance PuncturedPlane.completeSpace : CompleteSpace PuncturedPlane := by
  -- `x ↦ (log ‖x‖, x / ‖x‖)` sends the distance to the sum of the distances of `ℝ` and the circle
  let u : PuncturedPlane → ArcSphere 1 := fun x => ⟨‖x.val‖⁻¹ • x.val, by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 x.ne_zero)]⟩
  have hu (x : PuncturedPlane) (w : ArcSphere 1) : angle x.val w.val = dist (u x) w :=
    (angle_smul_left_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 x.ne_zero))).symm
  -- each component is bounded by the sum, so is `1`-Lipschitz
  have hlog : LipschitzWith 1 fun x : PuncturedPlane => Real.log ‖x.val‖ :=
    LipschitzWith.mk_one fun x y => by
      rw [PuncturedPlane.dist_eq, Real.dist_eq]
      linarith [angle_nonneg x.val y.val]
  have hdir : LipschitzWith 1 u := LipschitzWith.mk_one fun x y => by
    rw [PuncturedPlane.dist_eq, ← hu,
      angle_smul_right_of_pos _ _ (inv_pos.2 (norm_pos_iff.2 y.ne_zero))]
    linarith [abs_nonneg (Real.log ‖x.val‖ - Real.log ‖y.val‖)]
  refine Metric.complete_of_cauchySeq_tendsto fun s hs => ?_
  -- both components of a Cauchy sequence are Cauchy, hence converge
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (hlog.uniformContinuous.comp_cauchySeq hs)
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete (hdir.uniformContinuous.comp_cauchySeq hs)
  -- the limit is `x = exp a • w`, whose components are `a` and `w`
  let x : PuncturedPlane := ⟨Real.exp a • w.val, smul_ne_zero (Real.exp_pos a).ne' w.val_ne_zero⟩
  have hd (k : ℕ) : dist (s k) x = dist (Real.log ‖(s k).val‖) a + dist (u (s k)) w := by
    rw [PuncturedPlane.dist_eq, angle_smul_right_of_pos _ _ (Real.exp_pos a), hu, Real.dist_eq]
    simp only [x, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos a), w.norm_eq_one, mul_one,
      Real.log_exp]
  refine ⟨x, tendsto_iff_dist_tendsto_zero.2 ?_⟩
  simp only [hd]
  simpa using (tendsto_iff_dist_tendsto_zero.1 ha).add (tendsto_iff_dist_tendsto_zero.1 hw)

/-! ## Lipschitz maps along curves -/

/-! Rademacher's theorem for locally Lipschitz maps. -/

open MeasureTheory in
/-- **Rademacher's theorem**, local form: a map between finite-dimensional spaces that is locally
Lipschitz on `s` is differentiable within `s` at almost every point of `s`. -/
theorem LocallyLipschitzOn.ae_differentiableWithinAt_of_mem {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {μ : Measure E}
    [μ.IsAddHaarMeasure] {f : E → F} {s : Set E}
    (hf : LocallyLipschitzOn s f) :
    ∀ᵐ x ∂μ, x ∈ s → DifferentiableWithinAt ℝ f s x := by
  have hε : ∀ x ∈ s, ∃ ε > 0, ∃ K, LipschitzOnWith K f (s ∩ Metric.ball x ε) := fun x hx => by
    obtain ⟨K, t, ht, hft⟩ := hf hx
    obtain ⟨ε, hε, hεt⟩ := Metric.mem_nhdsWithin_iff.1 ht
    exact ⟨ε, hε, K, hft.mono fun y hy => hεt ⟨hy.2, hy.1⟩⟩
  choose! ε hε K hK using hε
  -- Lindelöf: countably many of the sets `s ∩ ball x (ε x)` cover `s`
  obtain ⟨c, hcs, hc, hsc⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x => s ∩ Metric.ball x (ε x)) fun x hx =>
      inter_mem_nhdsWithin s (Metric.ball_mem_nhds x (hε x hx))
  filter_upwards [(ae_ball_iff hc).2 fun z hz =>
    (hK z (hcs hz)).ae_differentiableWithinAt_of_mem (μ := μ)] with x hx hxs
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.1 (hsc hxs)
  exact (hx z hz hxz).mono_of_mem_nhdsWithin
    (inter_mem_nhdsWithin s (Metric.isOpen_ball.mem_nhds hxz.2))

section Curves

variable {X₁ X₂ Y : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [NormedAddCommGroup X₂]
  [NormedSpace ℝ X₂] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Along differentiable curves `x₁`, `x₂`, a map `T` that is `ℓ₁`-Lipschitz in its first argument
and `ℓ₂`-Lipschitz in its second (each uniformly in the other) has
`‖d/dt T(x₁ t, x₂ t)‖ ≤ ℓ₁ ‖ẋ₁ t‖ + ℓ₂ ‖ẋ₂ t‖`.  (Where `t ↦ T(x₁ t, x₂ t)` is not differentiable,
`deriv` is `0` and the bound is trivial.) -/
theorem norm_deriv_comp_le_of_lipschitzWith {T : X₁ × X₂ → Y} {ℓ₁ ℓ₂ : ℝ≥0} {x₁ : ℝ → X₁}
    {x₂ : ℝ → X₂} {t : ℝ}
    (h₁ : ∀ z₂, LipschitzWith ℓ₁ fun z₁ => T (z₁, z₂))
    (h₂ : ∀ z₁, LipschitzWith ℓ₂ fun z₂ => T (z₁, z₂))
    (hx₁ : DifferentiableAt ℝ x₁ t)
    (hx₂ : DifferentiableAt ℝ x₂ t) :
    ‖deriv (fun s => T (x₁ s, x₂ s)) t‖ ≤ ℓ₁ * ‖deriv x₁ t‖ + ℓ₂ * ‖deriv x₂ t‖ := by
  by_cases hy : DifferentiableAt ℝ (fun s => T (x₁ s, x₂ s)) t
  · -- pass to the limit `s → t` in the bound on the difference quotients
    refine le_of_tendsto_of_tendsto hy.hasDerivAt.tendsto_slope.norm
      ((hx₁.hasDerivAt.tendsto_slope.norm.const_mul (ℓ₁ : ℝ)).add
        (hx₂.hasDerivAt.tendsto_slope.norm.const_mul (ℓ₂ : ℝ)))
      (Filter.Eventually.of_forall fun s => ?_)
    simp only [slope_def_module, norm_smul]
    rw [mul_left_comm, mul_left_comm (ℓ₂ : ℝ), ← mul_add]
    gcongr
    -- split through `T (x₁ t, x₂ s)`
    exact (norm_sub_le_norm_sub_add_norm_sub _ (T (x₁ t, x₂ s)) _).trans
      (add_le_add ((h₁ _).norm_sub_le _ _) ((h₂ _).norm_sub_le _ _))
  · rw [deriv_zero_of_not_differentiableAt hy, norm_zero]
    positivity

omit [NormedSpace ℝ Y] in
/-- A Lipschitz map sends a locally Lipschitz curve on `ℝ≥0` (Lipschitz on every compact
interval) to a locally Lipschitz curve.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.2(i). -/
theorem LipschitzWith.locallyLipschitzOn_comp {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] {T : X → Y} {ℓ : ℝ≥0} {x : ℝ → X}
    (hT : LipschitzWith ℓ T)
    (hx : LocallyLipschitzOn (Ici 0) x) :
    LocallyLipschitzOn (Ici 0) (T ∘ x) := fun t ht => by
  obtain ⟨K, U, hU, hxU⟩ := hx ht
  exact ⟨ℓ * K, U, hU, hT.comp_lipschitzOnWith hxU⟩

open MeasureTheory in
/-- Along a locally Lipschitz curve in a finite-dimensional space, the image under an `ℓ`-Lipschitz
map is differentiable almost everywhere, with speed at most `ℓ` times the speed of the curve.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.2(ii). -/
theorem LipschitzWith.ae_norm_deriv_comp_le {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y] {T : X → Y} {ℓ : ℝ≥0}
    {x : ℝ → X}
    (hT : LipschitzWith ℓ T)
    (hx : LocallyLipschitzOn (Ici 0) x) :
    ∀ᵐ t ∂(volume.restrict (Ici 0)),
      DifferentiableAt ℝ (T ∘ x) t ∧ ‖deriv (T ∘ x) t‖ ≤ ℓ * ‖deriv x t‖ := by
  -- `0` is a null set, and at `t > 0` differentiability within `[0, ∞)` is differentiability
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae hx.ae_differentiableWithinAt_of_mem,
    ae_restrict_of_ae (hT.locallyLipschitzOn_comp hx).ae_differentiableWithinAt_of_mem]
    with t ht hxt hyt
  have hs : Ici 0 ∈ nhds t := Ici_mem_nhds ht
  refine ⟨(hyt (mem_of_mem_nhds hs)).differentiableAt hs, ?_⟩
  simpa [Function.comp_def] using
    norm_deriv_comp_le_of_lipschitzWith (T := fun p : X × X => T p.1) (ℓ₂ := 0) (x₂ := fun _ => 0)
      (fun _ => hT) (fun z₁ => LipschitzWith.const (T z₁))
      ((hxt (mem_of_mem_nhds hs)).differentiableAt hs) (differentiableAt_const _)

open MeasureTheory in
/-- Along locally Lipschitz curves `x₁`, `x₂` in finite-dimensional spaces, a map that is
`ℓ₁`-Lipschitz in its first argument and `ℓ₂`-Lipschitz in its second (each uniformly in the
other) gives a curve `t ↦ T(x₁ t, x₂ t)` that is differentiable almost everywhere, with
`‖d/dt T(x₁ t, x₂ t)‖ ≤ ℓ₁ ‖ẋ₁ t‖ + ℓ₂ ‖ẋ₂ t‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.2(iii). -/
theorem ae_norm_deriv_comp_le_of_lipschitzWith [FiniteDimensional ℝ X₁] [FiniteDimensional ℝ X₂]
    [FiniteDimensional ℝ Y] {T : X₁ × X₂ → Y} {ℓ₁ ℓ₂ : ℝ≥0} {x₁ : ℝ → X₁} {x₂ : ℝ → X₂}
    (h₁ : ∀ z₂, LipschitzWith ℓ₁ fun z₁ => T (z₁, z₂))
    (h₂ : ∀ z₁, LipschitzWith ℓ₂ fun z₂ => T (z₁, z₂))
    (hx₁ : LocallyLipschitzOn (Ici 0) x₁)
    (hx₂ : LocallyLipschitzOn (Ici 0) x₂) :
    ∀ᵐ t ∂(volume.restrict (Ici 0)),
      DifferentiableAt ℝ (fun s => T (x₁ s, x₂ s)) t ∧
        ‖deriv (fun s => T (x₁ s, x₂ s)) t‖ ≤ ℓ₁ * ‖deriv x₁ t‖ + ℓ₂ * ‖deriv x₂ t‖ := by
  -- `y` is locally Lipschitz: `T` is `(ℓ₁ + ℓ₂)`-Lipschitz and `t ↦ (x₁ t, x₂ t)` is locally
  -- Lipschitz
  have hy : LocallyLipschitzOn (Ici 0) fun s => T (x₁ s, x₂ s) :=
    (LipschitzWith.uncurry (f := fun z₁ z₂ => T (z₁, z₂)) h₁ h₂).locallyLipschitzOn_comp
      (x := fun s => (x₁ s, x₂ s)) fun t ht => by
        obtain ⟨K₁, U₁, hU₁, hxU₁⟩ := hx₁ ht
        obtain ⟨K₂, U₂, hU₂, hxU₂⟩ := hx₂ ht
        exact ⟨max K₁ K₂, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂,
          (hxU₁.mono inter_subset_left).prodMk (hxU₂.mono inter_subset_right)⟩
  rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
  filter_upwards [ae_restrict_mem measurableSet_Ioi,
    ae_restrict_of_ae hx₁.ae_differentiableWithinAt_of_mem,
    ae_restrict_of_ae hx₂.ae_differentiableWithinAt_of_mem,
    ae_restrict_of_ae hy.ae_differentiableWithinAt_of_mem] with t ht hx₁t hx₂t hyt
  have hs : Ici 0 ∈ nhds t := Ici_mem_nhds ht
  exact ⟨(hyt (mem_of_mem_nhds hs)).differentiableAt hs,
    norm_deriv_comp_le_of_lipschitzWith h₁ h₂ ((hx₁t (mem_of_mem_nhds hs)).differentiableAt hs)
      ((hx₂t (mem_of_mem_nhds hs)).differentiableAt hs)⟩

end Curves

/-! ## Elementary contracting and nonexpansive maps -/

/-- The affine map `x ↦ a x + b` has minimal Lipschitz constant `|a|`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.4(i). -/
theorem lipschitzConstant_affine (a b : ℝ) :
    Lip (fun x : ℝ => a * x + b) = ENNReal.ofReal |a| := by
  -- every quotient `d(T x, T y) / d(x, y)` with `x ≠ y` equals `|a|`
  have hq : ∀ x y : ℝ, x ≠ y → edist (a * x + b) (a * y + b) / edist x y = ENNReal.ofReal |a| := by
    intro x y hxy
    rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq,
      show a * x + b - (a * y + b) = a * (x - y) by ring, abs_mul,
      ENNReal.ofReal_mul (abs_nonneg a), ENNReal.mul_div_cancel_right
        (ENNReal.ofReal_pos.2 (abs_pos.2 (sub_ne_zero.2 hxy))).ne' ENNReal.ofReal_ne_top]
  refine le_antisymm ?_ ?_
  · -- the supremum of these quotients is at most `|a|`
    exact iSup₂_le fun x _ => iSup₂_le fun y _ => iSup_le fun hxy => (hq x y hxy).le
  · -- the quotient at the pair `0 ≠ 1` is `|a|`
    exact le_iSup₂_of_le 0 (mem_univ 0) (le_iSup₂_of_le 1 (mem_univ 1)
      (le_iSup_of_le zero_ne_one (hq 0 1 zero_ne_one).ge))

/-- The affine map `x ↦ a x + b` is nonexpansive iff `|a| ≤ 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.4(i). -/
theorem lipschitzWith_one_affine_iff (a b : ℝ) :
    LipschitzWith 1 (fun x : ℝ => a * x + b) ↔ |a| ≤ 1 := by
  rw [← lipschitzOnWith_univ, ← lipschitzConstant_le_iff, lipschitzConstant_affine,
    ENNReal.coe_one, ENNReal.ofReal_le_one]

/-- The affine map `x ↦ a x + b` is a contraction iff `|a| < 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.4(i). -/
theorem exists_contractingWith_affine_iff (a b : ℝ) :
    (∃ ℓ, ContractingWith ℓ (fun x : ℝ => a * x + b)) ↔ |a| < 1 := by
  constructor
  · rintro ⟨ℓ, hℓ, hT⟩
    have h := lipschitzConstant_le_iff.2 (hT.lipschitzOnWith (s := univ))
    rw [lipschitzConstant_affine, ENNReal.ofReal_le_iff_le_toReal ENNReal.coe_ne_top,
      ENNReal.coe_toReal] at h
    exact h.trans_lt (by exact_mod_cast hℓ)
  · intro ha
    refine ⟨‖a‖₊, by rwa [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_one], ?_⟩
    rw [← lipschitzOnWith_univ, ← lipschitzConstant_le_iff, lipschitzConstant_affine,
      ← Real.eNorm_eq_ofReal_abs, eNorm_eq_nnNorm]

section Projections

open scoped ConvexAnalysis

/-- The **saturation** of `x : ι → ℝ` to the box `[a, b]`, for `a i ∈ [-∞, +∞)` and
`b i ∈ (-∞, +∞]`: componentwise `min (b i) (max (a i) (x i))`.  With `a i ≤ b i` the value is
finite; otherwise it is an unspecified real number. -/
noncomputable def saturation {ι : Type*} (a b : ι → EReal) (x : ι → ℝ) : ι → ℝ :=
  fun i => (min (b i) (max (a i) (x i : EReal))).toReal

/- Proof sketch: $\operatorname{Lip} \le 1$ since the projection, the proximal operator of the
indicator of $C$, is nonexpansive; the projection fixes the points of $C$, so the quotient at two
distinct points of $C$ is $1$. -/
/-- The Euclidean projection onto a closed convex set with at least two points has minimal
Lipschitz constant `1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.4(iii). -/
theorem lipschitzConstant_proj {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hC : C.Nontrivial)
    (hcl : IsClosed C)
    (hconv : Convex ℝ C) :
    Lip (proj[C]) = 1 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hC
  refine le_antisymm ?_ ?_
  · -- the projection, a proximal operator, is nonexpansive
    exact lipschitzConstant_le_iff.2 ((lipschitzWith_prox
      (isClosedConvexProper_convexIndicator ⟨x, hx⟩ hconv hcl) one_pos).lipschitzOnWith)
  · -- the projection fixes the points of `C`
    have hfix : ∀ z ∈ C, proj[C] z = z := fun z hz =>
      ((eq_prox_convexIndicator_iff_isMinOn ⟨x, hx⟩ hconv hcl one_pos).2
        ⟨hz, fun w _ => by simp⟩).symm
    -- so the quotient at the pair `x ≠ y` of points of `C` is `1`
    refine le_iSup₂_of_le x (mem_univ x) (le_iSup₂_of_le y (mem_univ y) (le_iSup_of_le hxy ?_))
    rw [hfix x hx, hfix y hy, ENNReal.div_self (edist_pos.2 hxy).ne' (edist_ne_top x y)]

/- Proof sketch: The box is a product, so the projection problem separates into scalar problems
$\min_{a_i \le y_i \le b_i} |x_i - y_i|$, solved by clipping $x_i$ to $[a_i, b_i]$. -/
/-- The saturation is the Euclidean projection onto the box `{x | a i ≤ x i ≤ b i}`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.4(iv). -/
theorem proj_box_eq_saturation {n : ℕ} {a b : Fin n → EReal}
    (ha : ∀ i, a i ≠ ⊤)
    (hb : ∀ i, b i ≠ ⊥)
    (hab : ∀ i, a i ≤ b i)
    (x : EuclideanSpace ℝ (Fin n)) :
    proj[{y : EuclideanSpace ℝ (Fin n) | ∀ i, a i ≤ (y i : EReal) ∧ (y i : EReal) ≤ b i}] x =
      WithLp.toLp 2 (saturation a b (WithLp.ofLp x)) := by
  set B := {y : EuclideanSpace ℝ (Fin n) | ∀ i, a i ≤ (y i : EReal) ∧ (y i : EReal) ≤ b i}
  -- the box is the intersection of the slabs `a i ≤ y i ≤ b i`, so it is convex and closed
  have hB : B = ⋂ i, EuclideanSpace.proj i ⁻¹' ((↑) ⁻¹' Icc (a i) (b i)) := by
    ext
    simp [B]
  have hconv : Convex ℝ B := hB ▸ convex_iInter fun i =>
    ((ordConnected_Icc.preimage_mono EReal.coe_strictMono.monotone).convex).linear_preimage
      (EuclideanSpace.proj i).toLinearMap
  have hcl : IsClosed B := hB ▸ isClosed_iInter fun i =>
    (isClosed_Icc.preimage continuous_coe_real_ereal).preimage (EuclideanSpace.proj i).continuous
  -- clipping `r₀` to `[a i, b i]` gives a point of `[a i, b i]` nearest to `r₀`
  have hclip : ∀ i (r₀ : ℝ), (a i ≤ ((min (b i) (max (a i) r₀)).toReal : EReal) ∧
      ((min (b i) (max (a i) r₀)).toReal : EReal) ≤ b i) ∧
      ∀ r : ℝ, a i ≤ r → (r : EReal) ≤ b i →
        |r₀ - (min (b i) (max (a i) r₀)).toReal| ≤ |r₀ - r| := by
    intro i r₀
    have hai := ha i
    have hbi := hb i
    have habi := hab i
    generalize a i = α at hai habi
    generalize b i = β at hbi habi
    induction α using EReal.rec <;> induction β using EReal.rec <;>
      simp_all [← EReal.coe_strictMono.monotone.map_max,
        ← EReal.coe_strictMono.monotone.map_min]
    all_goals grind
  -- so the saturation lies in the box and is a point of the box nearest to `x`
  have hmem : WithLp.toLp 2 (saturation a b (WithLp.ofLp x)) ∈ B := fun i => (hclip i (x i)).1
  refine ((eq_prox_convexIndicator_iff_isMinOn ⟨_, hmem⟩ hconv hcl one_pos).2
    ⟨hmem, isMinOn_iff.2 fun y hy => ?_⟩).symm
  -- the squared distance to `x` is a sum over the components
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  gcongr with i
  simpa [saturation] using (hclip i (x i)).2 (y i) (hy i).1 (hy i).2

/- Proof sketch: Each component $x_i \mapsto \min\{b_i, \max\{a_i, x_i\}\}$ is a composition of two
$1$-Lipschitz maps, so $|\operatorname{sat}(x)_i - \operatorname{sat}(z)_i| \le |x_i - z_i|$ for
every $i$, and every $p$-norm is monotone in the absolute values of the entries. -/
/-- The saturation is nonexpansive in every `p`-norm.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.4(iv). -/
theorem norm_saturation_sub_le {n : ℕ} {a b : Fin n → EReal} {p : ℝ≥0∞}
    (ha : ∀ i, a i ≠ ⊤)
    (hb : ∀ i, b i ≠ ⊥)
    (hp : 1 ≤ p)
    (x z : Fin n → ℝ) :
    ‖WithLp.toLp p (saturation a b x) - WithLp.toLp p (saturation a b z)‖ ≤
      ‖WithLp.toLp p x - WithLp.toLp p z‖ := by
  -- each component `r ↦ min (b i) (max (a i) r)` is `1`-Lipschitz
  have hcomp : ∀ i, ‖saturation a b x i - saturation a b z i‖ ≤ ‖x i - z i‖ := by
    intro i
    have hL : LipschitzWith 1 fun r : ℝ => (min (b i) (max (a i) (r : EReal))).toReal := by
      have hai := ha i
      have hbi := hb i
      generalize a i = α at hai
      generalize b i = β at hbi
      induction α using EReal.rec <;> induction β using EReal.rec <;>
        simp_all only [ne_eq, not_true_eq_false, bot_le, sup_of_le_right, le_top,
          inf_of_le_right, ← EReal.coe_strictMono.monotone.map_max,
          ← EReal.coe_strictMono.monotone.map_min, EReal.toReal_coe]
      exacts [LipschitzWith.id.const_min _, LipschitzWith.id,
        (LipschitzWith.id.const_max _).const_min _, LipschitzWith.id.const_max _]
    simpa [saturation, ← dist_eq_norm] using hL.dist_le_mul (x i) (z i)
  -- every `p`-norm is monotone in the absolute values of the entries
  rw [← WithLp.toLp_sub, ← WithLp.toLp_sub]
  rcases eq_or_ne p ⊤ with rfl | hp_top
  · exact ciSup_mono (Finite.bddAbove_range _) fun i => by simpa using hcomp i
  · have hp₀ : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top
    rw [PiLp.norm_eq_sum hp₀, PiLp.norm_eq_sum hp₀]
    gcongr with i
    simpa using hcomp i

/- Proof sketch: Case split on the sign of $x_i$ and on $|x_i| \le \delta$. -/
/-- The symmetric saturation has components `sign (x i) * min |x i| δ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.4(iv). -/
theorem saturation_symmetric {n : ℕ} {δ : ℝ}
    (hδ : 0 < δ)
    (x : Fin n → ℝ)
    (i : Fin n) :
    saturation (fun _ => ((-δ : ℝ) : EReal)) (fun _ => (δ : EReal)) x i =
      Real.sign (x i) * min |x i| δ := by
  rw [saturation, ← EReal.coe_strictMono.monotone.map_max,
    ← EReal.coe_strictMono.monotone.map_min, EReal.toReal_coe]
  rcases lt_trichotomy (x i) 0 with h | h | h
  · rw [Real.sign_of_neg h, abs_of_neg h, min_def, max_def, min_def]
    split_ifs <;> linarith
  · rw [h, Real.sign_zero, abs_zero, zero_mul, max_eq_right (by linarith), min_eq_right hδ.le]
  · rw [Real.sign_of_pos h, abs_of_pos h, min_def, max_def, min_def]
    split_ifs <;> linarith

/- Proof sketch: $\min\{+\infty, \max\{0, x_i\}\} = \max\{0, x_i\}$. -/
/-- The saturation to `[0, +∞]` is the positive part (rectified linear unit).

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.4(iv). -/
theorem saturation_zero_top {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    saturation 0 (fun _ => ⊤) x i = max 0 (x i) := by
  rw [saturation, Pi.zero_apply, ← EReal.coe_zero, ← EReal.coe_strictMono.monotone.map_max,
    min_top_left, EReal.toReal_coe]

/- Proof sketch: $\operatorname{proj}_C$ is nonexpansive (it is the proximal operator of the
indicator of $C$) and $x \mapsto \ell x + v$ is $\ell$-Lipschitz. -/
/-- The projected affine map `x ↦ proj[C] (ℓ x + v)` is a contraction with factor `ℓ`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.4(iv). -/
theorem contractingWith_proj_affine {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {ℓ : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n)}
    (hne : C.Nonempty)
    (hcl : IsClosed C)
    (hconv : Convex ℝ C)
    (hℓ : ℓ < 1) :
    ContractingWith ℓ fun x => proj[C] ((ℓ : ℝ) • x + v) := by
  refine ⟨hℓ, ?_⟩
  convert (lipschitzWith_prox (isClosedConvexProper_convexIndicator hne hconv hcl)
    one_pos).comp ((lipschitzWith_smul (ℓ : ℝ)).add (LipschitzWith.const v)) using 1 <;>
    simp [Function.comp_def]

/- Proof sketch: `banach_existsUniqueFixedPt` for the contraction of `contractingWith_proj_affine`;
the fixed point is in the range $C$ of $\operatorname{proj}_C$. -/
/-- The projected affine map has a unique fixed point, and it lies in `C`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.4(iv). -/
theorem existsUnique_isFixedPt_proj_affine {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {ℓ : ℝ≥0}
    {v : EuclideanSpace ℝ (Fin n)}
    (hne : C.Nonempty)
    (hcl : IsClosed C)
    (hconv : Convex ℝ C)
    (hℓ : ℓ < 1) :
    ∃ xstar ∈ C, IsFixedPt (fun x => proj[C] ((ℓ : ℝ) • x + v)) xstar ∧
      ∀ y, IsFixedPt (fun x => proj[C] ((ℓ : ℝ) • x + v)) y → y = xstar := by
  obtain ⟨xstar, hxstar, huniq⟩ :=
    (contractingWith_proj_affine (v := v) hne hcl hconv hℓ).banach_existsUniqueFixedPt
  refine ⟨xstar, ?_, hxstar, huniq⟩
  -- `xstar` is a value of `proj[C]`, which lies in `C`
  rw [← hxstar.eq]
  exact ((eq_prox_convexIndicator_iff_isMinOn hne hconv hcl one_pos).1 rfl).1

/- Proof sketch: `banach_tendstoFixedPt` for the contraction `contractingWith_proj_affine`. -/
/-- The Picard iteration of the projected affine map converges to its fixed point from every
initial condition.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.4(iv). -/
theorem tendsto_iterate_proj_affine {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {ℓ : ℝ≥0}
    {v xstar : EuclideanSpace ℝ (Fin n)}
    (hne : C.Nonempty)
    (hcl : IsClosed C)
    (hconv : Convex ℝ C)
    (hℓ : ℓ < 1)
    (hxstar : IsFixedPt (fun x => proj[C] ((ℓ : ℝ) • x + v)) xstar)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun k => (fun x => proj[C] ((ℓ : ℝ) • x + v))^[k] x₀) atTop (𝓝 xstar) :=
  (contractingWith_proj_affine hne hcl hconv hℓ).banach_tendstoFixedPt hxstar x₀

end Projections

/-! ## Expansive maps -/

/-- A surjective expansive self-map of a nonempty complete metric space has a unique fixed point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.7(ii). -/
theorem expansive_existsUnique_isFixedPt {X : Type*} [MetricSpace X] [CompleteSpace X]
    [Nonempty X] {T : X → X} {K : ℝ≥0}
    (hsurj : Surjective T)
    (hT : AntilipschitzWith K T)
    (hK : K < 1) :
    ∃! x, IsFixedPt T x := by
  -- the inverse `surjInv hsurj` is a `K`-contraction with the same fixed points as `T`
  obtain ⟨x, hx, huniq⟩ := ContractingWith.banach_existsUniqueFixedPt
    ⟨hK, hT.to_rightInverse (rightInverse_surjInv hsurj)⟩
  exact ⟨x, hx.to_leftInverse (rightInverse_surjInv hsurj), fun y hy =>
    huniq y (hy.to_leftInverse (leftInverse_surjInv ⟨hT.injective, hsurj⟩))⟩

/-- The iterates of the inverse of a surjective expansive map converge to its fixed point.  The
inverse is any left inverse `Tinv` of `T`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.7(ii). -/
theorem expansive_tendsto_iterate_inverse {X : Type*} [MetricSpace X] {T Tinv : X → X}
    {K : ℝ≥0} {xstar : X}
    (hsurj : Surjective T)
    (hT : AntilipschitzWith K T)
    (hK : K < 1)
    (hinv : LeftInverse Tinv T)
    (hxstar : IsFixedPt T xstar)
    (x₀ : X) :
    Tendsto (fun n => Tinv^[n] x₀) atTop (𝓝 xstar) :=
  -- `Tinv` is a `K`-contraction fixing `x⋆`
  ContractingWith.banach_tendstoFixedPt
    ⟨hK, hT.to_rightInverse (hinv.rightInverse_of_surjective hsurj)⟩ (hxstar.to_leftInverse hinv) x₀

/-! ## The Newton–Raphson method -/

/-- The Newton map `g x = x - h x / h' x` is a contraction with factor `ℓ` when
`|h h''| ≤ ℓ |h'|²`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.5(i). -/
theorem newton_contractingWith {h g : ℝ → ℝ} {ℓ : ℝ≥0}
    (h2 : ContDiff ℝ 2 h)
    (hne : ∀ x, deriv h x ≠ 0)
    (hℓ : ℓ < 1)
    (hbound : ∀ x, |h x * deriv (deriv h) x| ≤ ℓ * |deriv h x| ^ 2)
    (hg : ∀ x, g x = x - h x / deriv h x) :
    ContractingWith ℓ g := by
  obtain ⟨hd, -, hd'⟩ := contDiff_succ_iff_deriv (n := 1) |>.1 h2
  -- `g' = 1 - (h'² - h h'') / h'² = h h'' / h'²`
  have hg' (x : ℝ) : HasDerivAt g (h x * deriv (deriv h) x / deriv h x ^ 2) x := by
    rw [show g = fun x => x - h x / deriv h x from funext hg]
    refine ((hasDerivAt_id x).sub ((hd x).hasDerivAt.div
      ((hd'.differentiable one_ne_zero) x).hasDerivAt (hne x))).congr_deriv ?_
    field_simp [hne x]
    ring
  -- `|g'| ≤ ℓ` everywhere, so `g` is `ℓ`-Lipschitz (Mathlib: the mean value theorem)
  refine ⟨hℓ, lipschitzWith_of_nnNorm_deriv_le (fun x => (hg' x).differentiableAt) fun x => ?_⟩
  rw [(hg' x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_div, abs_pow,
    div_le_iff₀ (pow_pos (abs_pos.2 (hne x)) 2)]
  exact hbound x

/-- The fixed points of the Newton map are the zeros of `h`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.5(ii). -/
theorem newton_isFixedPt_iff {h g : ℝ → ℝ}
    (hne : ∀ x, deriv h x ≠ 0)
    (hg : ∀ x, g x = x - h x / deriv h x)
    (x : ℝ) :
    IsFixedPt g x ↔ h x = 0 := by
  simp [IsFixedPt, hg, hne x]

/-- Under the Newton contraction hypotheses `h` has exactly one zero.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.5(ii). -/
theorem newton_existsUnique_zero {h : ℝ → ℝ} {ℓ : ℝ≥0}
    (h2 : ContDiff ℝ 2 h)
    (hne : ∀ x, deriv h x ≠ 0)
    (hℓ : ℓ < 1)
    (hbound : ∀ x, |h x * deriv (deriv h) x| ≤ ℓ * |deriv h x| ^ 2) :
    ∃! x, h x = 0 := by
  have hg (x : ℝ) : (fun x => x - h x / deriv h x) x = x - h x / deriv h x := rfl
  simpa only [newton_isFixedPt_iff hne hg] using
    (newton_contractingWith h2 hne hℓ hbound hg).banach_existsUniqueFixedPt

/-- The Newton–Raphson iteration converges to the zero of `h`, with the a-priori estimate of
Banach's theorem.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.5(iii). -/
theorem newton_apriori {h g : ℝ → ℝ} {ℓ : ℝ≥0} {xstar : ℝ}
    (h2 : ContDiff ℝ 2 h)
    (hne : ∀ x, deriv h x ≠ 0)
    (hℓ : ℓ < 1)
    (hbound : ∀ x, |h x * deriv (deriv h) x| ≤ ℓ * |deriv h x| ^ 2)
    (hg : ∀ x, g x = x - h x / deriv h x)
    (hxstar : h xstar = 0)
    (x₀ : ℝ)
    (k : ℕ) :
    dist (g^[k] x₀) xstar ≤ ℓ ^ k / (1 - ℓ) * dist x₀ (g x₀) :=
  (newton_contractingWith h2 hne hℓ hbound hg).banach_apriori
    ((newton_isFixedPt_iff hne hg xstar).2 hxstar) x₀ k

/-! ## Quasi-contractions -/

section QuasiContraction

variable {X : Type*} [MetricSpace X]

/-- `f` is a **quasi-contraction** (Ćirić) with constant `K < 1`: `d(f x, f y)` is at most `K`
times the largest of the five distances `d(x, y)`, `d(x, f x)`, `d(y, f y)`, `d(x, f y)`,
`d(y, f x)`. -/
structure QuasiContractingWith (K : ℝ≥0) (f : X → X) : Prop where
  /-- The constant is below `1`. -/
  lt_one : K < 1
  /-- The quasi-contraction inequality. -/
  dist_le : ∀ x y, dist (f x) (f y) ≤
    K * max (dist x y) (max (dist x (f x)) (max (dist y (f y)) (max (dist x (f y)) (dist y (f x)))))

end QuasiContraction

/- Proof sketch: $d(T(x), T(y)) \le K \, d(x, y)$, and $d(x, y)$ is one of the five terms of the
maximum. -/
/-- Every contraction is a quasi-contraction with the same constant.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.12(i). -/
theorem ContractingWith.quasiContractingWith {X : Type*} [MetricSpace X] {T : X → X} {K : ℝ≥0}
    (hT : ContractingWith K T) :
    QuasiContractingWith K T :=
  ⟨hT.1, fun x y => (hT.2.dist_le_mul x y).trans
    (mul_le_mul_of_nonneg_left (le_max_left _ _) K.coe_nonneg)⟩

/- Proof sketch: Write $x_k = T^k(x_0)$ and $C = d(x_0, x_1)/(1 - K)$. (1) In the finite orbit
$S = \{x_0, \dots, x_N\}$, two points other than $x_0$ are at distance at most
$K \operatorname{diam} S$ (the five distances of the quasi-contraction inequality are between
points of $S$), and
$d(x_0, x_l) \le d(x_0, x_1) + d(x_1, x_l)$; hence $\operatorname{diam} S \le d(x_0, x_1) + K
\operatorname{diam} S$, so every $d(x_i, x_j) \le C$. (2) By induction on $n$, $d(x_{n+i},
x_{n+j}) \le K^n C$: the quasi-contraction inequality bounds $d(x_{n+1+i}, x_{n+1+j})$ by $K$ times
distances between points of index at least $n$. So $d(x_n, x_{n+1}) \le K^n C$, the iterates are
Cauchy and converge to some $x^\star$. (3) $d(x^\star, T(x^\star)) \le d(x^\star, x_{n+1}) +
d(T(x_n), T(x^\star))$; bound the last term by the quasi-contraction inequality and let $n \to
\infty$: $d(x^\star, T(x^\star)) \le K \, d(x^\star, T(x^\star))$, so $T(x^\star) = x^\star$. -/
/-- Every Picard orbit of a quasi-contraction of a complete metric space converges to a fixed
point. -/
theorem QuasiContractingWith.exists_isFixedPt_tendsto_iterate {X : Type*} [MetricSpace X]
    [CompleteSpace X] {T : X → X} {K : ℝ≥0}
    (hT : QuasiContractingWith K T)
    (x₀ : X) :
    ∃ x, IsFixedPt T x ∧ Tendsto (fun k => T^[k] x₀) atTop (𝓝 x) := by
  have hK : (K : ℝ) < 1 := hT.lt_one
  -- Step 1: the orbit is bounded, `d(Tⁱ x₀, Tʲ x₀) ≤ d(x₀, T x₀) / (1 - K)`
  have horbit (i j : ℕ) : dist (T^[i] x₀) (T^[j] x₀) ≤ dist x₀ (T x₀) / (1 - K) := by
    -- `S` is the finite orbit `{x₀, T x₀, …, Tᴺ x₀}`, `N = max i j`
    set N := max i j
    set S := (fun k => T^[k] x₀) '' Iic N
    have hmem (k l : ℕ) (hk : k ≤ N) (hl : l ≤ N) : dist (T^[k] x₀) (T^[l] x₀) ≤ diam S :=
      dist_le_diam_of_mem ((finite_Iic N).image _).isBounded ⟨k, hk, rfl⟩ ⟨l, hl, rfl⟩
    -- two points of `S` other than `x₀` are images of points of `S`: at distance `≤ K diam S`
    have hshrink (k l : ℕ) (hk : k + 1 ≤ N) (hl : l + 1 ≤ N) :
        dist (T^[k + 1] x₀) (T^[l + 1] x₀) ≤ K * diam S := by
      rw [iterate_succ_apply', iterate_succ_apply']
      refine (hT.dist_le _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
      simp only [← iterate_succ_apply' T]
      exact max_le (hmem k l (by omega) (by omega)) (max_le (hmem k _ (by omega) hk)
        (max_le (hmem l _ (by omega) hl) (max_le (hmem k _ (by omega) hl)
          (hmem l _ (by omega) hk))))
    have hdiam : diam S ≤ dist x₀ (T x₀) + K * diam S := by
      refine diam_le_of_forall_dist_le (by positivity) ?_
      rintro _ ⟨k, hk, rfl⟩ _ ⟨l, hl, rfl⟩
      -- `d(x₀, Tˡ x₀) ≤ d(x₀, T x₀) + d(T x₀, Tˡ x₀)`
      have hx₀ (l : ℕ) (hl : l + 1 ≤ N) :
          dist x₀ (T^[l + 1] x₀) ≤ dist x₀ (T x₀) + K * diam S :=
        (dist_triangle _ (T^[0 + 1] x₀) _).trans
          (add_le_add_right (hshrink 0 l (by omega) hl) _)
      rcases k with _ | k <;> rcases l with _ | l
      · rw [dist_self]; positivity
      · exact hx₀ l hl
      · rw [dist_comm]; exact hx₀ k hk
      · linarith [hshrink k l hk hl, dist_nonneg (x := x₀) (y := T x₀)]
    refine (hmem i j (le_max_left _ _) (le_max_right _ _)).trans ?_
    rw [le_div_iff₀ (sub_pos.2 hK)]
    linarith
  -- Step 2: `d(Tⁿ⁺ⁱ x₀, Tⁿ⁺ʲ x₀) ≤ Kⁿ d(x₀, T x₀) / (1 - K)`, by induction on `n`
  have htail (n : ℕ) : ∀ i j, dist (T^[n + i] x₀) (T^[n + j] x₀) ≤
      K ^ n * (dist x₀ (T x₀) / (1 - K)) := by
    induction n with
    | zero => simpa using horbit
    | succ n ih =>
      intro i j
      rw [add_right_comm, iterate_succ_apply', add_right_comm, iterate_succ_apply', pow_succ',
        mul_assoc]
      refine (hT.dist_le _ _).trans (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
      simp only [← iterate_succ_apply' T]
      exact max_le (ih i j) (max_le (ih i (i + 1)) (max_le (ih j (j + 1))
        (max_le (ih i (j + 1)) (ih j (i + 1)))))
  obtain ⟨xstar, hlim⟩ := cauchySeq_tendsto_of_complete <|
    cauchySeq_of_le_geometric (K : ℝ) (dist x₀ (T x₀) / (1 - K)) hK fun n => by
      rw [mul_comm]; exact htail n 0 1
  -- Step 3: the limit is a fixed point.  With `x_n = Tⁿ x₀`, the triangle inequality and the
  -- quasi-contraction inequality give `d(x⋆, T x⋆) ≤ d(x⋆, x_{n+1}) + K max{d(x_n, x⋆),
  -- d(x_n, x_{n+1}), d(x⋆, T x⋆), d(x_n, T x⋆), d(x⋆, x_{n+1})}`; as `n → ∞` the right side tends
  -- to `K d(x⋆, T x⋆)`, so `d(x⋆, T x⋆) ≤ K d(x⋆, T x⋆)` and `d(x⋆, T x⋆) = 0`
  refine ⟨xstar, ?_, hlim⟩
  have hlim1 : Tendsto (fun n => T (T^[n] x₀)) atTop (𝓝 xstar) := by
    simpa only [comp_def, iterate_succ_apply'] using hlim.comp (tendsto_add_atTop_nat 1)
  have hle := ge_of_tendsto' ((tendsto_const_nhds.dist hlim1).add
    (((hlim.dist tendsto_const_nhds).max ((hlim.dist hlim1).max (tendsto_const_nhds.max
      ((hlim.dist tendsto_const_nhds).max (tendsto_const_nhds.dist hlim1))))).const_mul (K : ℝ)))
    fun n => (dist_triangle xstar (T (T^[n] x₀)) (T xstar)).trans
      (add_le_add_right (hT.dist_le _ _) _)
  simp only [dist_self, zero_add, max_self, max_eq_right dist_nonneg,
    max_eq_left dist_nonneg] at hle
  exact (dist_le_zero.1 (by nlinarith [dist_nonneg (x := xstar) (y := T xstar)])).symm

/- Proof sketch: Existence from `QuasiContractingWith.exists_isFixedPt_tendsto_iterate`. For two
fixed points, $d(x, y) = d(T(x), T(y)) \le K \max\{d(x, y), 0, 0, d(x, y), d(y, x)\} = K \, d(x,
y)$, so $d(x, y) = 0$. -/
/-- **Ćirić's fixed-point theorem**: a quasi-contraction of a nonempty complete metric space has a
unique fixed point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.12(ii). -/
theorem ciric {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {T : X → X} {K : ℝ≥0}
    (hT : QuasiContractingWith K T) :
    ∃! x, IsFixedPt T x := by
  obtain ⟨x, hx, -⟩ := hT.exists_isFixedPt_tendsto_iterate (Classical.arbitrary X)
  refine ⟨x, hx, fun y hy => ?_⟩
  -- uniqueness: `d(y, x) = d(T y, T x) ≤ K max{d(y, x), 0, 0, d(y, x), d(x, y)} = K d(y, x)`
  have hle := hT.dist_le y x
  simp only [hx.eq, hy.eq, dist_self, dist_comm x y, max_eq_right dist_nonneg, max_self] at hle
  have hK : (K : ℝ) < 1 := hT.lt_one
  exact dist_le_zero.1 (by nlinarith [dist_nonneg (x := y) (y := x)])

/- Proof sketch: The orbit converges to a fixed point
(`QuasiContractingWith.exists_isFixedPt_tendsto_iterate`), which is $x^\star$ by uniqueness
(`ciric`). -/
/-- Every Picard iteration of a quasi-contraction of a complete space converges to its fixed point.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.12(iii). -/
theorem QuasiContractingWith.tendsto_iterate {X : Type*} [MetricSpace X] [CompleteSpace X]
    {T : X → X} {K : ℝ≥0} {xstar : X}
    (hT : QuasiContractingWith K T)
    (hxstar : IsFixedPt T xstar)
    (x₀ : X) :
    Tendsto (fun k => T^[k] x₀) atTop (𝓝 xstar) := by
  have : Nonempty X := ⟨xstar⟩
  obtain ⟨x, hx, hlim⟩ := hT.exists_isFixedPt_tendsto_iterate x₀
  rwa [(ciric hT).unique hx hxstar] at hlim

/-! ## Hausdorff distance -/

/- Proof sketch: For $x \in s$ and $y \in t$, $d(f(x), f(t)) \le d(f(x), f(y)) \le K \, d(x, y)$;
take the infimum over $y$, then the supremum over $x$, and symmetrically. -/
/-- The Hausdorff distance between the images of two sets under a `K`-Lipschitz map is at most `K`
times the Hausdorff distance between the sets (when the latter is finite). -/
theorem LipschitzWith.hausdorffDist_image_le {α β : Type*} [MetricSpace α]
    [MetricSpace β] {f : α → β} {K : ℝ≥0} {s t : Set α}
    (hf : LipschitzWith K f)
    (hst : hausdorffEDist s t ≠ ⊤) :
    hausdorffDist (f '' s) (f '' t) ≤ K * hausdorffDist s t := by
  -- for `x ∈ s`: `d(f(x), f(t)) ≤ K d(x, t) ≤ K d_H(s, t)`; the same with `s` and `t` swapped
  have key : ∀ {s t : Set α}, hausdorffEDist s t ≠ ⊤ →
      ∀ y ∈ f '' s, infDist y (f '' t) ≤ K * hausdorffDist s t := by
    rintro s t hst _ ⟨x, hx, rfl⟩
    have := (nonempty_of_hausdorffEDist_ne_top ⟨x, hx⟩ hst).to_subtype
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (infDist_le_hausdorffDist_of_mem hx hst)
      K.coe_nonneg)
    -- `d(f(x), f(t)) ≤ d(f(x), f(y)) ≤ K d(x, y)` for each `y ∈ t`; take the infimum over `y`
    rw [infDist_eq_iInf (s := t), Real.mul_iInf_of_nonneg K.coe_nonneg]
    exact le_ciInf fun y => (infDist_le_dist_of_mem (mem_image_of_mem f y.2)).trans
      (hf.dist_le_mul x y)
  refine hausdorffDist_le_of_infDist (mul_nonneg K.coe_nonneg hausdorffDist_nonneg) (key hst) ?_
  rw [hausdorffDist_comm]
  exact key (by rwa [hausdorffEDist_comm])

/- Proof sketch: For $a \in s$ and $b \in t$ and any $a' \in s'$, $b' \in t'$, $\|(a + b) - (a' +
b')\| \le \|a - a'\| + \|b - b'\|$; take infima over $a'$ and $b'$, then the supremum over $a$ and
$b$, and symmetrically. -/
/-- The Hausdorff distance between two Minkowski sums is at most the sum of the Hausdorff
distances between the summands (when these are finite). -/
theorem Metric.hausdorffDist_add_le {E : Type*} [SeminormedAddCommGroup E] {s t s' t' : Set E}
    (hs : hausdorffEDist s s' ≠ ⊤)
    (ht : hausdorffEDist t t' ≠ ⊤) :
    hausdorffDist (s + t) (s' + t') ≤ hausdorffDist s s' + hausdorffDist t t' := by
  -- for `a + b ∈ s + t`: `d(a + b, s' + t') ≤ d_H(s, s') + d_H(t, t')`; the same with the primed
  -- and unprimed sets swapped
  have key : ∀ {s t s' t' : Set E}, hausdorffEDist s s' ≠ ⊤ → hausdorffEDist t t' ≠ ⊤ →
      ∀ x ∈ s + t, infDist x (s' + t') ≤ hausdorffDist s s' + hausdorffDist t t' := by
    rintro s t s' t' hs ht _ ⟨a, ha, b, hb, rfl⟩
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    -- `a' ∈ s'` and `b' ∈ t'` within `d_H(s, s') + ε/2` of `a` and `d_H(t, t') + ε/2` of `b`
    obtain ⟨a', ha', haa'⟩ :=
      exists_dist_lt_of_hausdorffDist_lt ha (lt_add_of_pos_right _ (half_pos hε)) hs
    obtain ⟨b', hb', hbb'⟩ :=
      exists_dist_lt_of_hausdorffDist_lt hb (lt_add_of_pos_right _ (half_pos hε)) ht
    calc infDist (a + b) (s' + t')
        ≤ dist (a + b) (a' + b') := infDist_le_dist_of_mem (add_mem_add ha' hb')
      _ ≤ dist a a' + dist b b' := dist_add_add_le a b a' b'
      _ < _ := by linarith
  refine hausdorffDist_le_of_infDist (add_nonneg hausdorffDist_nonneg hausdorffDist_nonneg)
    (key hs ht) ?_
  rw [hausdorffDist_comm, hausdorffDist_comm (s := t)]
  exact key (by rwa [hausdorffEDist_comm]) (by rwa [hausdorffEDist_comm])

/-! ## Minimal invariant sets -/

section MinimalInvariantSets

open TopologicalSpace

variable {E : Type*} [NormedAddCommGroup E]

/-- The **successor set** `T(K, W) = F(K) + W` of a nonempty compact set `K` under the map `F`
and the disturbance set `W`, as a nonempty compact set. -/
def successorSet (F : C(E, E)) (W K : NonemptyCompacts E) : NonemptyCompacts E :=
  ⟨⟨F '' K + (W : Set E), (K.isCompact.image F.continuous).add W.isCompact⟩,
    (K.nonempty.image F).add W.nonempty⟩

/- Proof sketch: `LipschitzWith.hausdorffDist_image_le` for $F$ and `Metric.hausdorffDist_add_le`
with $d_{\mathcal{K}}(W, W) = 0$. -/
/-- The successor map `K ↦ F(K) + W` of a contraction `F` is a contraction with factor `ℓ` in the
Hausdorff distance.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.13(i). -/
theorem successorSet_contractingWith {F : C(E, E)} {ℓ : ℝ≥0}
    (hF : ContractingWith ℓ F)
    (W : NonemptyCompacts E) :
    ContractingWith ℓ (successorSet F W) := by
  refine ⟨hF.1, LipschitzWith.of_dist_le_mul fun K L => ?_⟩
  -- `d_H(F(K) + W, F(L) + W) ≤ d_H(F(K), F(L)) + d_H(W, W) ≤ ℓ d_H(K, L)`
  calc hausdorffDist (F '' K + (W : Set E)) (F '' L + W)
      ≤ hausdorffDist (F '' K) (F '' L) + hausdorffDist (W : Set E) W :=
        hausdorffDist_add_le (edist_ne_top (K.map F F.continuous) (L.map F F.continuous))
          (hausdorffEDist_self.trans_ne ENNReal.zero_ne_top)
    _ ≤ ℓ * hausdorffDist (K : Set E) L := by
        rw [hausdorffDist_self_zero, add_zero]
        exact hF.2.hausdorffDist_image_le (edist_ne_top K L)

/- Proof sketch: `Metric.hausdorffDist_add_le` with $d_{\mathcal{K}}(F(K), F(K)) = 0$. -/
/-- The successor set is `1`-Lipschitz in the disturbance set, in the Hausdorff distance.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.13(i). -/
theorem successorSet_lipschitzWith_disturbance (F : C(E, E))
    (K : NonemptyCompacts E) :
    LipschitzWith 1 fun W => successorSet F W K := by
  refine LipschitzWith.of_dist_le_mul fun W₁ W₂ => ?_
  -- `d_H(F(K) + W₁, F(K) + W₂) ≤ d_H(F(K), F(K)) + d_H(W₁, W₂) = d_H(W₁, W₂)`
  calc hausdorffDist (F '' K + (W₁ : Set E)) (F '' K + W₂)
      ≤ hausdorffDist (F '' K) (F '' K) + hausdorffDist (W₁ : Set E) W₂ :=
        hausdorffDist_add_le (hausdorffEDist_self.trans_ne ENNReal.zero_ne_top)
          (edist_ne_top W₁ W₂)
    _ = 1 * hausdorffDist (W₁ : Set E) W₂ := by rw [hausdorffDist_self_zero, zero_add, one_mul]

/- Proof sketch: The nonempty compact sets with the Hausdorff distance form a complete space;
`successorSet_contractingWith` and `banach_existsUniqueFixedPt`. -/
/-- The successor map of a contraction has a unique fixed point `K⋆(W)` among nonempty compact
sets.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.13(ii). -/
theorem minimalInvariantSet_existsUnique [CompleteSpace E] {F : C(E, E)} {ℓ : ℝ≥0}
    (hF : ContractingWith ℓ F)
    (W : NonemptyCompacts E) :
    ∃! K, IsFixedPt (successorSet F W) K :=
  -- `NonemptyCompacts E` is complete (Mathlib)
  (successorSet_contractingWith hF W).banach_existsUniqueFixedPt

/- Proof sketch: Starting from $K_0 = K$, monotonicity of $T$ gives $K_k \subseteq K$; the iterates
converge to $K^\star(W)$ (`banach_tendstoFixedPt` for `successorSet_contractingWith`) and $K$ is
closed. -/
/-- The fixed point `K⋆(W)` is contained in every invariant nonempty compact set.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.13(ii). -/
theorem minimalInvariantSet_subset {F : C(E, E)} {ℓ : ℝ≥0} {W Kstar K : NonemptyCompacts E}
    (hF : ContractingWith ℓ F)
    (hKstar : IsFixedPt (successorSet F W) Kstar)
    (hK : (successorSet F W K : Set E) ⊆ K) :
    (Kstar : Set E) ⊆ K := by
  -- `K_k ⊆ K` for all `k`, as the successor map is monotone
  have hsub : ∀ k, ((successorSet F W)^[k] K : Set E) ⊆ K := by
    intro k
    induction k with
    | zero => exact subset_rfl
    | succ k ih =>
      rw [iterate_succ_apply']
      exact (add_subset_add_right (image_mono ih)).trans hK
  -- the nonempty compact subsets of the closed set `K` are closed in the Hausdorff distance
  exact ((Closeds.isClosed_subsets_of_isClosed K.isCompact.isClosed).preimage
    NonemptyCompacts.isometry_toCloseds.continuous).mem_of_tendsto
      ((successorSet_contractingWith hF W).banach_tendstoFixedPt hKstar K)
      (Eventually.of_forall hsub)

/- Proof sketch: `banach_tendstoFixedPt` for the contraction `successorSet_contractingWith`. -/
/-- The set iteration `K_{k+1} = F(K_k) + W` converges to `K⋆(W)` in the Hausdorff distance.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.13(iii). -/
theorem minimalInvariantSet_tendsto {F : C(E, E)} {ℓ : ℝ≥0} {W Kstar : NonemptyCompacts E}
    (hF : ContractingWith ℓ F)
    (hKstar : IsFixedPt (successorSet F W) Kstar)
    (K₀ : NonemptyCompacts E) :
    Tendsto (fun k => (successorSet F W)^[k] K₀) atTop (𝓝 Kstar) :=
  (successorSet_contractingWith hF W).banach_tendstoFixedPt hKstar K₀

/- Proof sketch: With $y \in K^\star(W)$ nearest to $x(k)$, $F(y) + w(k) \in K^\star(W)$, so
$\operatorname{dist}(x(k+1), K^\star(W)) \le \|F(x(k)) - F(y)\| \le \ell \operatorname{dist}(x(k),
K^\star(W))$; induct. -/
/-- Every trajectory of the disturbed system `x(k+1) = F(x(k)) + w(k)`, `w(k) ∈ W`, approaches
`K⋆(W)` geometrically.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.13(iii). -/
theorem minimalInvariantSet_infDist_le {F : C(E, E)} {ℓ : ℝ≥0} {W Kstar : NonemptyCompacts E}
    {x w : ℕ → E}
    (hF : ContractingWith ℓ F)
    (hKstar : IsFixedPt (successorSet F W) Kstar)
    (hw : ∀ k, w k ∈ W)
    (hx : ∀ k, x (k + 1) = F (x k) + w k)
    (k : ℕ) :
    infDist (x k) Kstar ≤ ℓ ^ k * infDist (x 0) Kstar := by
  induction k with
  | zero => simp
  | succ k ih =>
    -- `y ∈ K⋆(W)` nearest to `x(k)`; then `F(y) + w(k) ∈ F(K⋆(W)) + W = K⋆(W)`
    obtain ⟨y, hy, hxy⟩ := Kstar.isCompact.exists_infDist_eq_dist Kstar.nonempty (x k)
    have hmem : F y + w k ∈ (successorSet F W Kstar : Set E) :=
      add_mem_add (mem_image_of_mem F hy) (hw k)
    rw [hKstar.eq] at hmem
    calc infDist (x (k + 1)) Kstar
        ≤ dist (F (x k) + w k) (F y + w k) := hx k ▸ infDist_le_dist_of_mem hmem
      _ = dist (F (x k)) (F y) := dist_add_right _ _ _
      _ ≤ ℓ * infDist (x k) Kstar := hxy ▸ hF.2.dist_le_mul (x k) y
      _ ≤ ℓ * (ℓ ^ k * infDist (x 0) Kstar) := mul_le_mul_of_nonneg_left ih ℓ.coe_nonneg
      _ = ℓ ^ (k + 1) * infDist (x 0) Kstar := by ring

/- Proof sketch: The successor maps for $W_1$ and $W_2$ are uniformly $d_{\mathcal{K}}(W_1,
W_2)$-close (`successorSet_lipschitzWith_disturbance`), and the first is a contraction with factor
$\ell$ (`successorSet_contractingWith`); so their fixed points are within $d_{\mathcal{K}}(W_1,
W_2) / (1 - \ell)$, the estimate behind `parametrized_contraction_lipschitzWith`, here applied to
the two fixed points directly since no completeness of $E$ is assumed. -/
/-- The minimal invariant set depends `1/(1 - ℓ)`-Lipschitz on the disturbance set.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Exercise E1.13(iv). -/
theorem minimalInvariantSet_dist_le {F : C(E, E)} {ℓ : ℝ≥0}
    {W₁ W₂ Kstar₁ Kstar₂ : NonemptyCompacts E}
    (hF : ContractingWith ℓ F)
    (h₁ : IsFixedPt (successorSet F W₁) Kstar₁)
    (h₂ : IsFixedPt (successorSet F W₂) Kstar₂) :
    dist Kstar₁ Kstar₂ ≤ dist W₁ W₂ / (1 - ℓ) := by
  -- the successor maps for `W₁` and `W₂` are uniformly `d_H(W₁, W₂)`-close (Mathlib, given fixed
  -- points, no completeness)
  refine (successorSet_contractingWith hF W₁).dist_fixedPoint_fixedPoint_of_dist_le' _ h₁ h₂
    fun K => ?_
  simpa using (successorSet_lipschitzWith_disturbance F K).dist_le_mul W₁ W₂

end MinimalInvariantSets
