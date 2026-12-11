/-
Copyright (c) 2026 Francesco Bullo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Francesco Bullo
-/
module

public import Architect
public import Mathlib.Analysis.Convex.Deriv
public import ControlLib.Contraction.Norms.Defs
public import ControlLib.Contraction.Semicontraction.Defs
public import ControlLib.Contraction.Semicontraction.Seminorms
import ControlLib.Analysis.Norm
import Mathlib.Analysis.LocallyConvex.AbsConvexOpen

/-!
# Induced seminorms and log seminorms

Basic properties of the induced matrix seminorm `‖A‖` and of the induced log seminorm `μ(A)` of
a seminorm `p` on `ℝⁿ` with kernel `K`:

* `‖A‖` is the least `b ≥ 0` with `p (A v) ≤ b p v` on `Kᗮ`, it is a seminorm on matrices, and
  `h ↦ ‖I + h A‖` is convex, so that the limit defining `μ(A)` exists;
* for a norm, `‖A‖` and `μ(A)` are ControlLib's induced norm and log norm;
* homogeneity, subadditivity and submultiplicativity of `‖·‖`, and its invariance under the
  projection onto `Kᗮ`;
* the existence of the limit defining `μ(A)`, positive homogeneity and subadditivity of `μ`,
  the bound `|μ(A) - μ(B)| ≤ ‖A - B‖`, and the invariance of `μ` under the projection onto `Kᗮ`.

The conditional Coppel inequality is in `Semicontraction/LinearBounds.lean`.
-/

@[expose] public section

open Matrix Set Filter Topology

namespace Semicontraction

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### The induced seminorm as a least bound -/

omit [DecidableEq ι] in
/-- The induced seminorm is nonnegative. -/
@[blueprint "lem:semicontraction-inducedSeminorm-nonneg"
  (title := "Induced seminorms are nonnegative")
  (latexEnv := "lemma")
  (statement := /-- For a seminorm $p$ on $\mathbb{R}^n$ and $A \in \mathbb{R}^{n \times n}$,
    the induced seminorm (\cref{ctds:def:induced-norm:seminorm}) satisfies
    $\|A\| \ge 0$. -/)
  (proof := /-- $\|A\|$ is the supremum of a set of values of $p$, which are
    nonnegative. -/)]
theorem inducedSeminorm_nonneg
    (p : Seminorm ℝ (ι → ℝ))
    (A : Matrix ι ι ℝ) :
    0 ≤ inducedSeminorm p A :=
  Real.sSup_nonneg (by rintro _ ⟨v, -, rfl⟩; exact apply_nonneg _ _)

omit [DecidableEq ι] in
/-- The set whose supremum defines the induced seminorm is bounded above. -/
@[blueprint "lem:semicontraction-bddAbove-inducedSeminorm-set"
  (title := "The set defining the induced seminorm is bounded above")
  (latexEnv := "lemma")
  (statement := /-- For a seminorm $p$ on $\mathbb{R}^n$ with kernel $K$
    (\cref{ctds:sec:seminorms:kernel}) and $A \in \mathbb{R}^{n \times n}$, the set
    $\{ p(A v) : v \in K^\perp,\ p(v) = 1 \}$, whose supremum is the induced seminorm
    (\cref{ctds:def:induced-norm:seminorm}), is bounded above. -/)
  (proof := /-- On $K^\perp$ the seminorm $p$ is bounded below by $m \|\cdot\|_2$ for some
    $m > 0$ (\cref{lem:semicontraction-exists-mul-norm-le-of-mem-perp}), so every $v \in K^\perp$
    with $p(v) = 1$ lies in the closed ball of radius $m^{-1}$. The continuous function
    $v \mapsto p(A v)$ is bounded on this compact ball. -/)]
theorem bddAbove_inducedSeminorm_set (p : Seminorm ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) :
    BddAbove ((fun v ↦ p (A *ᵥ v)) '' {v | v ∈ perp (kernel p) ∧ p v = 1}) := by
  classical
  -- `p` is bounded below by a multiple `m ‖·‖` on `Kᗮ`, so the set lies in a compact ball
  obtain ⟨m, hm, hmle⟩ := exists_mul_norm_le_of_mem_perp p
  have hcont : Continuous fun v ↦ p (A *ᵥ v) :=
    (seminorm_continuous p).comp (LinearMap.continuous_of_finiteDimensional A.mulVecLin)
  obtain ⟨b, hb⟩ := (isCompact_closedBall (0 : ι → ℝ) m⁻¹).bddAbove_image hcont.continuousOn
  refine ⟨b, ?_⟩
  rintro _ ⟨v, ⟨hv, hv1⟩, rfl⟩
  refine hb ⟨v, ?_, rfl⟩
  rw [mem_closedBall_zero_iff]
  have := hmle v hv
  rw [hv1] at this
  calc ‖v‖ = m⁻¹ * (m * ‖v‖) := by rw [← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
    _ ≤ m⁻¹ * 1 := by gcongr
    _ = m⁻¹ := mul_one _

omit [DecidableEq ι] in
/-- The induced seminorm bounds `A` on `Kᗮ`: `p (A v) ≤ ‖A‖ p v` for `v ⊥ kernel p`. -/
@[blueprint "lem:semicontraction-le-inducedSeminorm"
  (title := "The induced seminorm bounds the matrix on the perpendicular complement")
  (latexEnv := "lemma")
  (statement := /-- For a seminorm $p$ on $\mathbb{R}^n$ with kernel $K$
    (\cref{ctds:sec:seminorms:kernel}), $A \in \mathbb{R}^{n \times n}$ and
    $v \in K^\perp$ (\cref{def:semicontraction-perp}),
    \[ p(A v) \le \|A\|\, p(v). \] -/)
  (proof := /-- If $p(v) = 0$, then $v \in K \cap K^\perp$, so $v = 0$. Otherwise
    $v / p(v)$ is in the set whose supremum is $\|A\|$
    (\cref{ctds:def:induced-norm:seminorm}), and this set is bounded above
    (\cref{lem:semicontraction-bddAbove-inducedSeminorm-set}). -/)]
theorem le_inducedSeminorm
    (p : Seminorm ℝ (ι → ℝ))
    (A : Matrix ι ι ℝ)
    {v : ι → ℝ}
    (hv : v ∈ perp (kernel p)) :
    p (A *ᵥ v) ≤ inducedSeminorm p A * p v := by
  rcases eq_or_ne (p v) 0 with h0 | h0
  · simp [eq_zero_of_mem_perp_kernel p hv h0]
  · have hpos : 0 < p v := lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm h0)
    have hmem : (p v)⁻¹ • v ∈ {v | v ∈ perp (kernel p) ∧ p v = 1} :=
      ⟨(perp (kernel p)).smul_mem _ hv, by
        rw [map_smul_eq_mul, norm_inv, Real.norm_of_nonneg hpos.le, inv_mul_cancel₀ h0]⟩
    have := le_csSup (bddAbove_inducedSeminorm_set p A) ⟨_, hmem, rfl⟩
    simp only [mulVec_smul, map_smul_eq_mul, norm_inv, Real.norm_of_nonneg hpos.le] at this
    calc p (A *ᵥ v) = p v * ((p v)⁻¹ * p (A *ᵥ v)) := by field_simp
      _ ≤ p v * inducedSeminorm p A := mul_le_mul_of_nonneg_left this hpos.le
      _ = inducedSeminorm p A * p v := mul_comm _ _

omit [DecidableEq ι] in
/-- The induced seminorm is the least such bound. -/
@[blueprint "lem:semicontraction-inducedSeminorm-le"
  (title := "The induced seminorm is the least bound")
  (latexEnv := "lemma")
  (statement := /-- For a seminorm $p$ on $\mathbb{R}^n$ with kernel $K$,
    $A \in \mathbb{R}^{n \times n}$ and $b \ge 0$, if $p(A v) \le b\, p(v)$ for every
    $v \in K^\perp$, then $\|A\| \le b$ (\cref{ctds:def:induced-norm:seminorm}). -/)
  (proof := /-- Every element of the set whose supremum is $\|A\|$ is $p(A v) \le b$ with
    $v \in K^\perp$ and $p(v) = 1$. -/)]
theorem inducedSeminorm_le
    (p : Seminorm ℝ (ι → ℝ))
    (A : Matrix ι ι ℝ)
    {b : ℝ}
    (hb : 0 ≤ b)
    (h : ∀ v ∈ perp (kernel p), p (A *ᵥ v) ≤ b * p v) :
    inducedSeminorm p A ≤ b := by
  unfold inducedSeminorm
  refine Real.sSup_le ?_ hb
  rintro _ ⟨v, ⟨hv, hv1⟩, rfl⟩
  simpa [hv1] using h v hv

omit [DecidableEq ι] in
/-- The induced seminorm is subadditive.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.5(i), (IS2). -/
@[blueprint "ctds:eq:induced-matrix-seminorm:subadditivity"
  (title := "Subadditivity of the induced seminorm")
  (latexEnv := "lemma")
  (statement := /-- For a seminorm $p$ on $\mathbb{R}^n$ and
    $A, B \in \mathbb{R}^{n \times n}$, $\|A + B\| \le \|A\| + \|B\|$
    (\cref{ctds:def:induced-norm:seminorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.5 (i). -/)
  (proof := /-- For $v \in K^\perp$, $p((A + B) v) \le p(A v) + p(B v) \le (\|A\| + \|B\|)
    p(v)$ by \cref{lem:semicontraction-le-inducedSeminorm}; conclude with
    \cref{lem:semicontraction-inducedSeminorm-le}. -/)]
theorem inducedSeminorm_add_le (p : Seminorm ℝ (ι → ℝ)) (A B : Matrix ι ι ℝ) :
    inducedSeminorm p (A + B) ≤ inducedSeminorm p A + inducedSeminorm p B :=
  inducedSeminorm_le p _ (add_nonneg (inducedSeminorm_nonneg p A) (inducedSeminorm_nonneg p B))
    fun v hv ↦ by
      rw [add_mulVec, add_mul]
      exact (map_add_le_add p _ _).trans
        (add_le_add (le_inducedSeminorm p A hv) (le_inducedSeminorm p B hv))

omit [DecidableEq ι] in
/-- The induced seminorm is absolutely homogeneous.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.5(i), (IS1). -/
@[blueprint "ctds:eq:induced-matrix-seminorm:homogeneity"
  (title := "Homogeneity of the induced seminorm")
  (latexEnv := "lemma")
  (statement := /-- For a seminorm $p$ on $\mathbb{R}^n$, $a \in \mathbb{R}$ and
    $A \in \mathbb{R}^{n \times n}$, $\|a A\| = |a|\, \|A\|$
    (\cref{ctds:def:induced-norm:seminorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.5 (i). -/)
  (proof := /-- The bound $\|c B\| \le |c|\, \|B\|$ follows from
    \cref{lem:semicontraction-le-inducedSeminorm} and
    \cref{lem:semicontraction-inducedSeminorm-le}; for $a \neq 0$ apply it also to
    $c = a^{-1}$ and $B = a A$. -/)]
theorem inducedSeminorm_smul (p : Seminorm ℝ (ι → ℝ)) (a : ℝ) (A : Matrix ι ι ℝ) :
    inducedSeminorm p (a • A) = |a| * inducedSeminorm p A := by
  have hle : ∀ (c : ℝ) (B : Matrix ι ι ℝ), inducedSeminorm p (c • B) ≤ |c| * inducedSeminorm p B :=
    fun c B ↦ inducedSeminorm_le p _ (mul_nonneg (abs_nonneg c) (inducedSeminorm_nonneg p B))
      fun v hv ↦ by
        rw [smul_mulVec, map_smul_eq_mul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left (le_inducedSeminorm p B hv) (abs_nonneg c)
  rcases eq_or_ne a 0 with rfl | ha
  · simp only [zero_smul, abs_zero, zero_mul]
    exact le_antisymm (by simpa using hle 0 A) (inducedSeminorm_nonneg p _)
  · refine le_antisymm (hle a A) ?_
    calc |a| * inducedSeminorm p A = |a| * inducedSeminorm p (a⁻¹ • a • A) := by
          rw [smul_smul, inv_mul_cancel₀ ha, one_smul]
      _ ≤ |a| * (|a⁻¹| * inducedSeminorm p (a • A)) :=
          mul_le_mul_of_nonneg_left (hle _ _) (abs_nonneg a)
      _ = inducedSeminorm p (a • A) := by
          rw [← mul_assoc, abs_inv, mul_inv_cancel₀ (abs_ne_zero.2 ha), one_mul]

omit [DecidableEq ι] in
/-- A nonzero seminorm takes the value `1` on the perpendicular complement of its kernel. -/
@[blueprint "lem:semicontraction-exists-mem-perp-kernel-apply-eq-one"
  (title := "Unit vectors on the complement of the kernel")
  (latexEnv := "lemma")
  (statement := /-- For a nonzero seminorm $p$ on $\mathbb{R}^n$ with kernel $K$
    (\cref{ctds:sec:seminorms:kernel}), there is $v \in K^\perp$
    (\cref{def:semicontraction-perp}) with $p(v) = 1$. -/)
  (proof := /-- Pick $x$ with $p(x) \neq 0$ and let $\Pi$ be the orthogonal projection onto
    $K^\perp$ (\cref{lem:semicontraction-exists-isPerpProj}).  Then $p(\Pi x) = p(x)$ by kernel
    invariance (\cref{ctds:eq:seminorm:kernel-invariance:proj}), and $v = \Pi x / p(x)$
    works. -/)]
theorem exists_mem_perp_kernel_apply_eq_one {p : Seminorm ℝ (ι → ℝ)} (hp : p ≠ 0) :
    ∃ v ∈ perp (kernel p), p v = 1 := by
  classical
  obtain ⟨x, hx⟩ : ∃ x, p x ≠ 0 := by
    by_contra! h
    exact hp (Seminorm.ext fun x ↦ by simp [h x])
  obtain ⟨Pr, hPr⟩ := exists_isPerpProj (kernel p)
  refine ⟨(p x)⁻¹ • (Pr *ᵥ x), (perp _).smul_mem _ (hPr x).1, ?_⟩
  rw [map_smul_eq_mul, apply_mulVec_of_isPerpProj hPr x, norm_inv,
    Real.norm_of_nonneg (apply_nonneg p x), inv_mul_cancel₀ hx]

/-- The induced seminorm of the identity is `1` for a nonzero seminorm. -/
@[blueprint "lem:semicontraction-inducedSeminorm-one"
  (title := "Induced seminorm of the identity")
  (latexEnv := "lemma")
  (statement := /-- For a nonzero seminorm $p$ on $\mathbb{R}^n$, $\|I_n\| = 1$
    (\cref{ctds:def:induced-norm:seminorm}). -/)
  (proof := /-- The bound $\|I_n\| \le 1$ is \cref{lem:semicontraction-inducedSeminorm-le}.
    Since $p \neq 0$, some $v \in K^\perp$ has $p(v) = 1$
    (\cref{lem:semicontraction-exists-mem-perp-kernel-apply-eq-one}), and
    \cref{lem:semicontraction-le-inducedSeminorm} at $v$ gives $1 \le \|I_n\|$. -/)]
theorem inducedSeminorm_one {p : Seminorm ℝ (ι → ℝ)} (hp : p ≠ 0) :
    inducedSeminorm p 1 = 1 := by
  refine le_antisymm (inducedSeminorm_le p 1 zero_le_one fun v _ ↦ by simp) ?_
  obtain ⟨v, hv, hv1⟩ := exists_mem_perp_kernel_apply_eq_one hp
  simpa [hv1] using le_inducedSeminorm p 1 hv

omit [DecidableEq ι] in
/-- `h ↦ ‖B + h A‖` is convex. -/
@[blueprint "lem:semicontraction-convexOn-inducedSeminorm-add-smul"
  (title := "Convexity of the induced seminorm along a line")
  (latexEnv := "lemma")
  (statement := /-- For a seminorm $p$ on $\mathbb{R}^n$ and
    $A, B \in \mathbb{R}^{n \times n}$, the function $h \mapsto \|B + h A\|$ is convex on
    $\mathbb{R}$ (\cref{ctds:def:induced-norm:seminorm}). -/)
  (proof := /-- Write $B + (a x + b y) A = a (B + x A) + b (B + y A)$ for $a + b = 1$ and apply
    \cref{ctds:eq:induced-matrix-seminorm:subadditivity} and
    \cref{ctds:eq:induced-matrix-seminorm:homogeneity}. -/)]
theorem convexOn_inducedSeminorm_add_smul (p : Seminorm ℝ (ι → ℝ)) (A B : Matrix ι ι ℝ) :
    ConvexOn ℝ univ (fun h : ℝ ↦ inducedSeminorm p (B + h • A)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have key : B + (a * x + b * y) • A = a • (B + x • A) + b • (B + y • A) := by
    have : a • (B + x • A) + b • (B + y • A) = (a + b) • B + (a * x + b * y) • A := by
      simp only [smul_add, smul_smul, add_smul]
      abel
    rw [this, hab, one_smul]
  rw [key]
  calc _ ≤ inducedSeminorm p (a • (B + x • A)) + inducedSeminorm p (b • (B + y • A)) :=
        inducedSeminorm_add_le p _ _
    _ = a * inducedSeminorm p (B + x • A) + b * inducedSeminorm p (B + y • A) := by
        rw [inducedSeminorm_smul, inducedSeminorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]

/-- The log seminorm is at most every forward difference quotient of `h ↦ ‖I + h A‖`. -/
@[blueprint "lem:semicontraction-logSeminorm-le-div"
  (title := "The log seminorm bounds the difference quotients from below")
  (latexEnv := "lemma")
  (statement := /-- For a nonzero seminorm $p$ on $\mathbb{R}^n$,
    $A \in \mathbb{R}^{n \times n}$ and $h > 0$,
    \[ \mu(A) \le \frac{\|I_n + h A\| - 1}{h}, \]
    where $\mu$ is the log seminorm (\cref{ctds:def:induced-norm:log-seminorm}). -/)
  (proof := /-- The right derivative at $0$ of the convex function $h \mapsto \|I_n + h A\|$
    (\cref{lem:semicontraction-convexOn-inducedSeminorm-add-smul}) is at most each of its
    forward slopes, and $\|I_n\| = 1$ (\cref{lem:semicontraction-inducedSeminorm-one}). -/)]
theorem logSeminorm_le_div
    {p : Seminorm ℝ (ι → ℝ)}
    (hp : p ≠ 0)
    (A : Matrix ι ι ℝ)
    {h : ℝ}
    (hh : 0 < h) :
    logSeminorm p A ≤ (inducedSeminorm p (1 + h • A) - 1) / h := by
  have := (convexOn_inducedSeminorm_add_smul p A 1).rightDeriv_le_slope_of_mem_interior
    (by simp) (mem_univ h) hh
  unfold logSeminorm
  simpa [slope_def_field, inducedSeminorm_one hp] using this

/-- The limit defining the log seminorm exists: the log seminorm is the right derivative of
`h ↦ ‖I + h A‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.5(ii). -/
@[blueprint "ctds:lemma:basic-props-induced-semi:log-seminorm:limit"
  (title := "The limit defining the log seminorm exists")
  (latexEnv := "lemma")
  (statement := /-- For a seminorm $p$ on $\mathbb{R}^n$ and $A \in \mathbb{R}^{n \times n}$,
    the function $h \mapsto \|I_n + h A\|$ has right derivative $\mu(A)$ at $h = 0$
    (\cref{ctds:def:induced-norm:log-seminorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.5 (ii). -/)
  (proof := /-- A convex function on $\mathbb{R}$
    (\cref{lem:semicontraction-convexOn-inducedSeminorm-add-smul}) has a right derivative at
    every point. -/)]
theorem hasDerivWithinAt_logSeminorm (p : Seminorm ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) :
    HasDerivWithinAt (fun h : ℝ ↦ inducedSeminorm p (1 + h • A)) (logSeminorm p A) (Ioi 0) 0 :=
  (convexOn_inducedSeminorm_add_smul p A 1).hasDerivWithinAt_rightDeriv_of_mem_interior (by simp)

/-- The log seminorm of the zero matrix is `0`. -/
@[blueprint "lem:semicontraction-logSeminorm-zero"
  (title := "Log seminorm of the zero matrix")
  (latexEnv := "lemma")
  (statement := /-- For a seminorm $p$ on $\mathbb{R}^n$, $\mu(0) = 0$
    (\cref{ctds:def:induced-norm:log-seminorm}). -/)
  (proof := /-- The function $h \mapsto \|I_n + h\, 0\|$ is constant. -/)]
theorem logSeminorm_zero (p : Seminorm ℝ (ι → ℝ)) :
    logSeminorm p 0 = 0 := by
  simp [logSeminorm]

/-- Positive homogeneity of the log seminorm. -/
@[blueprint "lem:semicontraction-logSeminorm-smul-of-pos"
  (title := "Positive homogeneity of the log seminorm")
  (latexEnv := "lemma")
  (statement := /-- For a seminorm $p$ on $\mathbb{R}^n$, $A \in \mathbb{R}^{n \times n}$ and
    $c > 0$, $\mu(c A) = c\, \mu(A)$ (\cref{ctds:def:induced-norm:log-seminorm}). -/)
  (proof := /-- The function $h \mapsto \|I_n + h c A\|$ is $h \mapsto \|I_n + h A\|$ composed
    with $h \mapsto c h$.  Apply the chain rule to the right derivative of
    \cref{ctds:lemma:basic-props-induced-semi:log-seminorm:limit}. -/)]
theorem logSeminorm_smul_of_pos (p : Seminorm ℝ (ι → ℝ)) (A : Matrix ι ι ℝ) {c : ℝ}
    (hc : 0 < c) :
    logSeminorm p (c • A) = c * logSeminorm p A := by
  have hh : HasDerivWithinAt (fun k : ℝ ↦ c * k) c (Ioi 0) 0 := by
    simpa using (hasDerivWithinAt_id (0 : ℝ) (Ioi 0)).const_mul c
  have := (hasDerivWithinAt_logSeminorm p A).scomp_of_eq 0 hh (fun k hk ↦ mul_pos hc hk)
    (mul_zero c).symm
  have heq : ((fun h : ℝ ↦ inducedSeminorm p (1 + h • A)) ∘ fun k ↦ c * k) =
      fun k ↦ inducedSeminorm p (1 + k • c • A) := by
    funext k
    simp only [Function.comp_apply, smul_smul, mul_comm]
  rw [heq, smul_eq_mul] at this
  exact this.derivWithin (uniqueDiffWithinAt_Ioi 0)

/-! ### Induced seminorms of a norm and equivalent forms -/

/-- For a norm, the induced seminorm is ControlLib's induced norm `N.opNorm`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 11.4(i). -/
@[blueprint "ctds:def:induced-norm:vectorNorm:opNorm"
  (title := "Induced seminorm of a norm")
  (statement := /-- For a norm $N$ on $\mathbb{R}^n$ (\cref{def:vectorNorm}) and
    $A \in \mathbb{R}^{n \times n}$, the induced seminorm of $N$
    (\cref{ctds:def:induced-norm:seminorm}) is the induced norm $\|A\|_N$
    (\cref{def:vectorNorm-opNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Definition~11.4 (i). -/)
  (proof := /-- The kernel of a norm is $\{0\}$, so its perpendicular complement is
    $\mathbb{R}^n$, and both $\|A\|$ and $\|A\|_N$ are the least $b \ge 0$ with
    $N(A v) \le b N(v)$ for all $v$ (\cref{lem:semicontraction-le-inducedSeminorm},
    \cref{lem:semicontraction-inducedSeminorm-le}). -/)]
theorem inducedSeminorm_toSeminorm_eq_opNorm
    (N : VectorNorm ℝ (ι → ℝ))
    (A : Matrix ι ι ℝ) :
    inducedSeminorm N.toSeminorm A = N.opNorm A := by
  have hperp : ∀ v, v ∈ perp (kernel N.toSeminorm) := fun v w hw ↦ by
    rw [(map_eq_zero_iff_eq_zero N).1 hw, dotProduct_zero]
  exact le_antisymm
    (inducedSeminorm_le _ A (N.opNorm_nonneg A) fun v _ ↦ N.le_opNorm A v)
    (N.opNorm_le_bound A (inducedSeminorm_nonneg _ A) fun v ↦
      le_inducedSeminorm N.toSeminorm A (hperp v))

/-- For a norm, the log seminorm is ControlLib's log norm `N.logNorm`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Definition 11.4(ii). -/
@[blueprint "ctds:def:induced-norm:vectorNorm:logNorm"
  (title := "Log seminorm of a norm")
  (statement := /-- For a norm $N$ on $\mathbb{R}^n$ (\cref{def:vectorNorm}) and
    $A \in \mathbb{R}^{n \times n}$, the log seminorm of $N$
    (\cref{ctds:def:induced-norm:log-seminorm}) is the log norm $\mu_N(A)$
    (\cref{def:vectorNorm-logNorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Definition~11.4 (ii). -/)
  (proof := /-- The induced seminorm of $N$ is the induced norm
    (\cref{ctds:def:induced-norm:vectorNorm:opNorm}), so the log seminorm and the log norm are
    the same right derivative. -/)]
theorem logSeminorm_toSeminorm_eq_logNorm
    (N : VectorNorm ℝ (ι → ℝ))
    (A : Matrix ι ι ℝ) :
    logSeminorm N.toSeminorm A = N.logNorm A := by
  rw [N.logNorm_eq_derivWithin A]
  simp only [logSeminorm, inducedSeminorm_toSeminorm_eq_opNorm]

omit [DecidableEq ι] in
/-- A set of reals that contains the set whose supremum defines the induced seminorm, and that is
bounded by the induced seminorm, has the induced seminorm as supremum. -/
@[blueprint "lem:semicontraction-sSup-eq-inducedSeminorm-of-subset"
  (title := "Sets with the induced seminorm as supremum")
  (latexEnv := "lemma")
  (statement := /-- Let $p \neq 0$ be a seminorm on $\mathbb{R}^n$ with kernel $K$
    (\cref{ctds:sec:seminorms:kernel}), let $A \in \mathbb{R}^{n \times n}$ and let
    $T \subseteq \mathbb{R}$ contain $p(A v)$ for every $v \in K^\perp$ with $p(v) = 1$. If every
    element of $T$ is at most $\|A\|$ (\cref{ctds:def:induced-norm:seminorm}), then
    $\sup T = \|A\|$. -/)
  (proof := /-- Since $p \neq 0$, some $v \in K^\perp$ has $p(v) = 1$
    (\cref{lem:semicontraction-exists-mem-perp-kernel-apply-eq-one}), so $T$ is nonempty and
    $\sup T \le \|A\|$. Conversely, every element of the set whose supremum is $\|A\|$ lies in
    $T$, so $\|A\| \le \sup T$. -/)]
theorem sSup_eq_inducedSeminorm_of_subset
    {p : Seminorm ℝ (ι → ℝ)}
    (hp : p ≠ 0)
    (A : Matrix ι ι ℝ) {T : Set ℝ}
    (h1 : ∀ v ∈ perp (kernel p), p v = 1 → p (A *ᵥ v) ∈ T)
    (h2 : ∀ t ∈ T, t ≤ inducedSeminorm p A) :
    sSup T = inducedSeminorm p A := by
  classical
  obtain ⟨v, hv, hv1⟩ := exists_mem_perp_kernel_apply_eq_one hp
  refine le_antisymm (csSup_le ⟨_, h1 v hv hv1⟩ h2) ?_
  unfold inducedSeminorm
  refine csSup_le ⟨_, v, ⟨hv, hv1⟩, rfl⟩ ?_
  rintro _ ⟨w, ⟨hw, hw1⟩, rfl⟩
  exact le_csSup ⟨_, h2⟩ (h1 w hw hw1)

omit [DecidableEq ι] in
/-- For a nonzero seminorm, the constraint `p v = 1` in the definition of the induced seminorm
can be replaced by `p v ≤ 1`.

Reference: Bullo, *Contraction Theory for Dynamical Systems*
(ed. 2), the paragraph after Definition 11.4. -/
@[blueprint "ctds:def:induced-norm:basic:le-one"
  (title := "Induced seminorms: equivalent definition")
  (statement := /-- For a nonzero seminorm $p$ on $\mathbb{R}^n$ with kernel $K$ and
    $A \in \mathbb{R}^{n \times n}$,
    \[ \|A\| = \sup \{ p(A v) : v \in K^\perp,\ p(v) \le 1 \} \]
    (\cref{ctds:def:induced-norm:seminorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), the paragraph after Definition~11.4. -/)
  (proof := /-- The new set contains the old one and is bounded by $\|A\|$
    (\cref{lem:semicontraction-le-inducedSeminorm}). Conclude with
    \cref{lem:semicontraction-sSup-eq-inducedSeminorm-of-subset}. -/)]
theorem inducedSeminorm_eq_sSup_le_one
    {p : Seminorm ℝ (ι → ℝ)}
    (hp : p ≠ 0)
    (A : Matrix ι ι ℝ) :
    inducedSeminorm p A = sSup ((fun v ↦ p (A *ᵥ v)) '' {v | v ∈ perp (kernel p) ∧ p v ≤ 1}) := by
  symm
  refine sSup_eq_inducedSeminorm_of_subset hp A (fun v hv hv1 ↦ ⟨v, ⟨hv, hv1.le⟩, rfl⟩) ?_
  rintro _ ⟨v, ⟨hv, hv1⟩, rfl⟩
  exact (le_inducedSeminorm p A hv).trans
    (mul_le_of_le_one_right (inducedSeminorm_nonneg p A) hv1)

/-- For a nonzero seminorm, `‖c Iₙ‖ = |c|`.

Reference: Bullo, *Contraction Theory for Dynamical Systems*
(ed. 2), the paragraph after Definition 11.4. -/
@[blueprint "ctds:def:induced-norm:basic:smul-one"
  (title := "Induced seminorm of a multiple of the identity")
  (statement := /-- For a nonzero seminorm $p$ on $\mathbb{R}^n$ and $c \in \mathbb{R}$,
    $\|c I_n\| = |c|$ (\cref{ctds:def:induced-norm:seminorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), the paragraph after Definition~11.4. -/)
  (proof := /-- \cref{ctds:eq:induced-matrix-seminorm:homogeneity} and
    \cref{lem:semicontraction-inducedSeminorm-one}. -/)]
theorem inducedSeminorm_smul_one
    {p : Seminorm ℝ (ι → ℝ)}
    (hp : p ≠ 0)
    (c : ℝ) :
    inducedSeminorm p (c • 1) = |c| := by
  rw [inducedSeminorm_smul, inducedSeminorm_one hp, mul_one]

/-- For a nonzero seminorm, `μ(c Iₙ) = c`.

Reference: Bullo, *Contraction Theory for Dynamical Systems*
(ed. 2), the paragraph after Definition 11.4. -/
@[blueprint "ctds:def:induced-norm:basic:log-smul-one"
  (title := "Log seminorm of a multiple of the identity")
  (statement := /-- For a nonzero seminorm $p$ on $\mathbb{R}^n$ and $c \in \mathbb{R}$,
    $\mu(c I_n) = c$ (\cref{ctds:def:induced-norm:log-seminorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), the paragraph after Definition~11.4. -/)
  (proof := /-- By \cref{ctds:def:induced-norm:basic:smul-one},
    $\|I_n + h c I_n\| = |1 + h c|$, whose right derivative at $0$ is $c$
    (\cref{lem:derivWithin-abs-one-add-mul}). -/)]
theorem logSeminorm_smul_one
    {p : Seminorm ℝ (ι → ℝ)}
    (hp : p ≠ 0)
    (c : ℝ) :
    logSeminorm p (c • 1) = c := by
  have hf : ∀ h : ℝ, inducedSeminorm p (1 + h • c • (1 : Matrix ι ι ℝ)) = |1 + h * c| := by
    intro h
    rw [smul_smul, show (1 : Matrix ι ι ℝ) + (h * c) • 1 = (1 + h * c) • 1 by
      rw [add_smul, one_smul], inducedSeminorm_smul_one hp]
  simp only [logSeminorm, hf]
  exact derivWithin_abs_one_add_mul c

/-! ### Properties of the induced seminorm and the log seminorm -/

omit [DecidableEq ι] in
/-- If `A` leaves the kernel invariant, then `p (A v) = p (A Π⊥ v)`. -/
@[blueprint "lem:semicontraction-apply-mulVec-proj-of-invariant"
  (title := "Matrices leaving the kernel invariant see only the projection")
  (latexEnv := "lemma")
  (statement := /-- Let $p$ be a seminorm on $\mathbb{R}^n$ with kernel $K$
    (\cref{ctds:sec:seminorms:kernel}), $\Pi$ the orthogonal projection onto $K^\perp$
    (\cref{def:semicontraction-isPerpProj}) and $A \in \mathbb{R}^{n \times n}$ with
    $A K \subseteq K$.  Then $p(A v) = p(A \Pi v)$ for every $v \in \mathbb{R}^n$. -/)
  (proof := /-- $A v = A \Pi v + A (v - \Pi v)$ with $A (v - \Pi v) \in K$, and kernel invariance
    (\cref{ctds:eq:seminorm:kernel-invariance:add}). -/)]
theorem apply_mulVec_proj_of_invariant {p : Seminorm ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ}
    (hPr : IsPerpProj (kernel p) Pr) {A : Matrix ι ι ℝ}
    (hA : ∀ v ∈ kernel p, A *ᵥ v ∈ kernel p) (v : ι → ℝ) :
    p (A *ᵥ v) = p (A *ᵥ (Pr *ᵥ v)) := by
  have := apply_add_of_mem_kernel p (A *ᵥ (Pr *ᵥ v)) (hA _ (hPr v).2)
  rw [← mulVec_add] at this
  simpa using this

omit [DecidableEq ι] in
/-- If `A K ⊆ K`, then `‖A‖ = max {p (A v) : p v ≤ 1}`, with no constraint `v ⊥ K`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.5(i), (IS3). -/
@[blueprint "ctds:eq:induced-matrix-seminorm:simplified"
  (title := "Induced seminorm of a matrix leaving the kernel invariant")
  (statement := /-- For a nonzero seminorm $p$ on $\mathbb{R}^n$ with kernel $K$ and
    $A \in \mathbb{R}^{n \times n}$ with $A K \subseteq K$,
    \[ \|A\| = \sup \{ p(A v) : v \in \mathbb{R}^n,\ p(v) \le 1 \} \]
    (\cref{ctds:def:induced-norm:seminorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.5 (i). -/)
  (proof := /-- If $A K \subseteq K$, then $p(A v) = p(A \Pi^\perp v)$
    (\cref{lem:semicontraction-apply-mulVec-proj-of-invariant}), and $\Pi^\perp v \in K^\perp$ with
    $p(\Pi^\perp v) = p(v)$, so every value $p(A v)$ is at most $\|A\|$
    (\cref{lem:semicontraction-le-inducedSeminorm}). Conclude with
    \cref{lem:semicontraction-sSup-eq-inducedSeminorm-of-subset}. -/)]
theorem inducedSeminorm_eq_of_invariant
    {p : Seminorm ℝ (ι → ℝ)}
    (hp : p ≠ 0)
    {A : Matrix ι ι ℝ}
    (hA : ∀ v ∈ kernel p, A *ᵥ v ∈ kernel p) :
    inducedSeminorm p A = sSup ((fun v ↦ p (A *ᵥ v)) '' {v | p v ≤ 1}) := by
  classical
  obtain ⟨Pr, hPr⟩ := exists_isPerpProj (kernel p)
  symm
  refine sSup_eq_inducedSeminorm_of_subset hp A (fun v _ hv1 ↦ ⟨v, hv1.le, rfl⟩) ?_
  rintro _ ⟨v, hv, rfl⟩
  dsimp only
  rw [apply_mulVec_proj_of_invariant hPr hA v]
  calc p (A *ᵥ (Pr *ᵥ v)) ≤ inducedSeminorm p A * p (Pr *ᵥ v) :=
        le_inducedSeminorm p A (hPr v).1
    _ = inducedSeminorm p A * p v := by rw [apply_mulVec_of_isPerpProj hPr v]
    _ ≤ inducedSeminorm p A := mul_le_of_le_one_right (inducedSeminorm_nonneg p A) hv

omit [DecidableEq ι] in
/-- For every seminorm `p`, if `A K ⊆ K`, then `p (A v) ≤ ‖A‖ p v` for every `v`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.5(i), (IS5). -/
@[blueprint "ctds:eq:induced-matrix-seminorm:submultiplicativity-vector"
  (title := "Submultiplicativity of the induced seminorm, vector version")
  (statement := /-- For a seminorm $p$ on $\mathbb{R}^n$ with kernel $K$ and
    $A \in \mathbb{R}^{n \times n}$ with $A K \subseteq K$,
    \[ p(A v) \le \|A\|\, p(v) \]
    for every $v \in \mathbb{R}^n$ (\cref{ctds:def:induced-norm:seminorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.5 (i). -/)
  (proof := /-- $p(A v) = p(A \Pi^\perp v) \le \|A\|\, p(\Pi^\perp v) = \|A\|\, p(v)$ by
    \cref{lem:semicontraction-apply-mulVec-proj-of-invariant}, kernel invariance
    (\cref{ctds:eq:seminorm:kernel-invariance:proj}) and
    \cref{lem:semicontraction-le-inducedSeminorm}. -/)]
theorem le_inducedSeminorm_of_invariant
    {p : Seminorm ℝ (ι → ℝ)}
    {A : Matrix ι ι ℝ}
    (hA : ∀ v ∈ kernel p, A *ᵥ v ∈ kernel p)
    (v : ι → ℝ) :
    p (A *ᵥ v) ≤ inducedSeminorm p A * p v := by
  classical
  obtain ⟨Pr, hPr⟩ := exists_isPerpProj (kernel p)
  rw [apply_mulVec_proj_of_invariant hPr hA v, ← apply_mulVec_of_isPerpProj hPr v]
  exact le_inducedSeminorm p A (hPr v).1

omit [DecidableEq ι] in
/-- For every seminorm `p`, if `A K ⊆ K`, then `‖A B‖ ≤ ‖A‖ ‖B‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.5(i), (IS4). -/
@[blueprint "ctds:eq:induced-matrix-seminorm:submultiplicativity"
  (title := "Submultiplicativity of the induced seminorm")
  (statement := /-- For a seminorm $p$ on $\mathbb{R}^n$ with kernel $K$ and
    $A \in \mathbb{R}^{n \times n}$ with $A K \subseteq K$,
    \[ \|A B\| \le \|A\|\, \|B\| \]
    for every $B \in \mathbb{R}^{n \times n}$ (\cref{ctds:def:induced-norm:seminorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.5 (i). -/)
  (proof := /-- For $v \in K^\perp$,
    \cref{ctds:eq:induced-matrix-seminorm:submultiplicativity-vector} at $B v$ and
    \cref{lem:semicontraction-le-inducedSeminorm} give $p(A B v) \le \|A\|\, \|B\|\, p(v)$.
    Conclude with \cref{lem:semicontraction-inducedSeminorm-le}. -/)]
theorem inducedSeminorm_mul_le
    {p : Seminorm ℝ (ι → ℝ)}
    {A : Matrix ι ι ℝ}
    (hA : ∀ v ∈ kernel p, A *ᵥ v ∈ kernel p)
    (B : Matrix ι ι ℝ) :
    inducedSeminorm p (A * B) ≤ inducedSeminorm p A * inducedSeminorm p B := by
  refine inducedSeminorm_le p _
    (mul_nonneg (inducedSeminorm_nonneg p A) (inducedSeminorm_nonneg p B)) fun v hv ↦ ?_
  rw [← mulVec_mulVec, mul_assoc]
  exact (le_inducedSeminorm_of_invariant hA _).trans
    (mul_le_mul_of_nonneg_left (le_inducedSeminorm p B hv) (inducedSeminorm_nonneg p A))

omit [DecidableEq ι] in
/-- For every seminorm `p`, if `Aᵀ K ⊆ K`, then `‖B A‖ ≤ ‖B‖ ‖A‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.5(i), (IS6). -/
@[blueprint "ctds:eq:induced-matrix-seminorm:submultiplicativity-transpose"
  (title := "Submultiplicativity of the induced seminorm, transpose version")
  (statement := /-- For a seminorm $p$ on $\mathbb{R}^n$ with kernel $K$ and
    $A \in \mathbb{R}^{n \times n}$ with $A^\top K \subseteq K$,
    \[ \|B A\| \le \|B\|\, \|A\| \]
    for every $B \in \mathbb{R}^{n \times n}$ (\cref{ctds:def:induced-norm:seminorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.5 (i). -/)
  (proof := /-- If $A^\top K \subseteq K$, then $A K^\perp \subseteq K^\perp$, so for
    $v \in K^\perp$ two applications of \cref{lem:semicontraction-le-inducedSeminorm} give
    $p(B A v) \le \|B\|\, p(A v) \le \|B\|\, \|A\|\, p(v)$. -/)]
theorem inducedSeminorm_mul_le_of_transpose
    {p : Seminorm ℝ (ι → ℝ)}
    {A : Matrix ι ι ℝ}
    (hA : ∀ v ∈ kernel p, Aᵀ *ᵥ v ∈ kernel p)
    (B : Matrix ι ι ℝ) :
    inducedSeminorm p (B * A) ≤ inducedSeminorm p B * inducedSeminorm p A := by
  refine inducedSeminorm_le p _
    (mul_nonneg (inducedSeminorm_nonneg p B) (inducedSeminorm_nonneg p A)) fun v hv ↦ ?_
  have hAv : A *ᵥ v ∈ perp (kernel p) := fun k hk ↦ by
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    exact hv _ (hA k hk)
  rw [← mulVec_mulVec, mul_assoc]
  exact (le_inducedSeminorm p B hAv).trans
    (mul_le_mul_of_nonneg_left (le_inducedSeminorm p A hv) (inducedSeminorm_nonneg p B))

omit [DecidableEq ι] in
/-- For every seminorm `p`, `‖Π⊥ A‖ = ‖A‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.5(i), (IS7). -/
@[blueprint "ctds:eq:induced-matrix-seminorm:projection"
  (title := "Induced seminorm of a projected matrix")
  (statement := /-- For a seminorm $p$ on $\mathbb{R}^n$ with kernel $K$, the orthogonal
    projection $\Pi^\perp$ onto $K^\perp$ (\cref{def:semicontraction-isPerpProj}) and
    $A \in \mathbb{R}^{n \times n}$, $\|\Pi^\perp A\| = \|A\|$
    (\cref{ctds:def:induced-norm:seminorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.5 (i). -/)
  (proof := /-- By kernel invariance (\cref{ctds:eq:seminorm:kernel-invariance:proj}),
    $p(\Pi^\perp A v) = p(A v)$ for every $v$. The induced seminorms of the two matrices are
    therefore suprema of the same set. -/)]
theorem inducedSeminorm_proj
    {p : Seminorm ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ}
    (hPr : IsPerpProj (kernel p) Pr)
    (A : Matrix ι ι ℝ) :
    inducedSeminorm p (Pr * A) = inducedSeminorm p A := by
  have h : ∀ v, p ((Pr * A) *ᵥ v) = p (A *ᵥ v) := fun v ↦ by
    rw [← mulVec_mulVec, apply_mulVec_of_isPerpProj hPr]
  simp only [inducedSeminorm, h]

/-- For every seminorm `p`, `μ(Π⊥ A) = μ(A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.5(ii), (LS5). -/
@[blueprint "ctds:eq:induced-matrix-log-seminorm:projection"
  (title := "Log seminorm of a projected matrix")
  (statement := /-- For a seminorm $p$ on $\mathbb{R}^n$ with kernel $K$, the orthogonal
    projection $\Pi^\perp$ onto $K^\perp$ (\cref{def:semicontraction-isPerpProj}) and
    $A \in \mathbb{R}^{n \times n}$, $\mu(\Pi^\perp A) = \mu(A)$
    (\cref{ctds:def:induced-norm:log-seminorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.5 (ii). -/)
  (proof := /-- By kernel invariance (\cref{ctds:eq:seminorm:kernel-invariance:proj}) and
    idempotence of $\Pi^\perp$ (\cref{lem:semicontraction-isPerpProj-idem}),
    $p((I_n + h \Pi^\perp A) v) = p((I_n + h A) v)$ for every $v$ and $h$. The induced
    seminorms of $I_n + h \Pi^\perp A$ and $I_n + h A$ are therefore suprema of the same
    set. -/)]
theorem logSeminorm_proj
    {p : Seminorm ℝ (ι → ℝ)} {Pr : Matrix ι ι ℝ}
    (hPr : IsPerpProj (kernel p) Pr)
    (A : Matrix ι ι ℝ) :
    logSeminorm p (Pr * A) = logSeminorm p A := by
  have hidem := hPr.mul_self
  have hinv := apply_mulVec_of_isPerpProj hPr
  have hPP : ∀ x, Pr *ᵥ (Pr *ᵥ x) = Pr *ᵥ x := fun x ↦ by rw [mulVec_mulVec, hidem]
  simp only [logSeminorm]
  congr 1
  funext h
  have hv : ∀ v, p ((1 + h • (Pr * A)) *ᵥ v) = p ((1 + h • A) *ᵥ v) := fun v ↦ by
    rw [← hinv ((1 + h • (Pr * A)) *ᵥ v), ← hinv ((1 + h • A) *ᵥ v)]
    simp only [add_mulVec, one_mulVec, smul_mulVec, mulVec_add, mulVec_smul, ← mulVec_mulVec,
      hPP]
  simp only [inducedSeminorm, hv]

/-- Positive homogeneity of the log seminorm: `μ(a A) = |a| μ(sign(a) A)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.5(ii), (LS1). -/
@[blueprint "ctds:eq:induced-matrix-log-seminorm:homogeneity"
  (title := "Homogeneity of the log seminorm")
  (statement := /-- For a seminorm $p$ on $\mathbb{R}^n$, $A \in \mathbb{R}^{n \times n}$ and
    $a \in \mathbb{R}$, $\mu(a A) = |a|\, \mu(\operatorname{sign}(a) A)$
    (\cref{ctds:def:induced-norm:log-seminorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.5 (ii). -/)
  (proof := /-- For $a > 0$ this is \cref{lem:semicontraction-logSeminorm-smul-of-pos}. For
    $a < 0$ write $a A = (-a)(-A)$ and apply the same lemma. For $a = 0$ both sides vanish
    (\cref{lem:semicontraction-logSeminorm-zero}). -/)]
theorem logSeminorm_smul
    (p : Seminorm ℝ (ι → ℝ))
    (A : Matrix ι ι ℝ)
    (a : ℝ) :
    logSeminorm p (a • A) = |a| * logSeminorm p ((SignType.sign a : ℝ) • A) := by
  rcases lt_trichotomy a 0 with ha | rfl | ha
  · have : a • A = (-a) • (-1 : ℝ) • A := by rw [smul_smul, neg_mul_neg, mul_one]
    rw [this, logSeminorm_smul_of_pos p _ (neg_pos.2 ha), sign_neg ha, abs_of_neg ha]
    simp
  · simp [logSeminorm_zero]
  · rw [logSeminorm_smul_of_pos p _ ha, sign_pos ha, abs_of_pos ha]
    simp

/-- Subadditivity of the log seminorm: `μ(A + B) ≤ μ(A) + μ(B)`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.5(ii), (LS2). -/
@[blueprint "ctds:eq:induced-matrix-log-seminorm:subadditivity"
  (title := "Subadditivity of the log seminorm")
  (statement := /-- For a nonzero seminorm $p$ on $\mathbb{R}^n$ and
    $A, B \in \mathbb{R}^{n \times n}$, $\mu(A + B) \le \mu(A) + \mu(B)$
    (\cref{ctds:def:induced-norm:log-seminorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.5 (ii). -/)
  (proof := /-- Write $I_n + h (A + B) = \tfrac12 (I_n + 2h A) + \tfrac12 (I_n + 2h B)$, bound
    the difference quotient of $A + B$ by those of $A$ and $B$ at $2h$
    (\cref{lem:semicontraction-logSeminorm-le-div}), and let $h \to 0^+$
    (\cref{ctds:lemma:basic-props-induced-semi:log-seminorm:limit}). -/)]
theorem logSeminorm_add_le
    {p : Seminorm ℝ (ι → ℝ)}
    (hp : p ≠ 0)
    (A B : Matrix ι ι ℝ) :
    logSeminorm p (A + B) ≤ logSeminorm p A + logSeminorm p B := by
  have hslope : ∀ C : Matrix ι ι ℝ, Tendsto (fun h : ℝ ↦ (inducedSeminorm p (1 + h • C) - 1) / h)
      (𝓝[>] 0) (𝓝 (logSeminorm p C)) := fun C ↦ by
    have := hasDerivWithinAt_iff_tendsto_slope.1 (hasDerivWithinAt_logSeminorm p C)
    simpa [slope_fun_def_field, inducedSeminorm_one hp] using this
  have h2 : Tendsto (fun h : ℝ ↦ 2 * h) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun h : ℝ ↦ 2 * h) (𝓝 0) (𝓝 (2 * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h) using mul_pos two_pos hh
  refine ge_of_tendsto (((hslope A).comp h2).add ((hslope B).comp h2)) ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : 0 < h)
  simp only [Function.comp_apply]
  have hsplit : (1 : Matrix ι ι ℝ) + h • (A + B) =
      (1 / 2 : ℝ) • (1 + (2 * h) • A) + (1 / 2 : ℝ) • (1 + (2 * h) • B) := by
    module
  have hnorm : inducedSeminorm p (1 + h • (A + B)) ≤
      (inducedSeminorm p (1 + (2 * h) • A) + inducedSeminorm p (1 + (2 * h) • B)) / 2 := by
    rw [hsplit]
    refine (inducedSeminorm_add_le p _ _).trans (le_of_eq ?_)
    rw [inducedSeminorm_smul, inducedSeminorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    ring
  calc logSeminorm p (A + B) ≤ (inducedSeminorm p (1 + h • (A + B)) - 1) / h :=
        logSeminorm_le_div hp (A + B) hh
    _ ≤ ((inducedSeminorm p (1 + (2 * h) • A) + inducedSeminorm p (1 + (2 * h) • B)) / 2 - 1)
        / h := by gcongr
    _ = (inducedSeminorm p (1 + (2 * h) • A) - 1) / (2 * h) +
        (inducedSeminorm p (1 + (2 * h) • B) - 1) / (2 * h) := by
        field_simp
        ring

/-- Perturbation property of the log seminorm: `|μ(A) - μ(B)| ≤ ‖A - B‖`.

Reference: Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Lemma 11.5(ii), (LS3). -/
@[blueprint "ctds:eq:induced-matrix-log-seminorm:difference"
  (title := "Perturbation property of the log seminorm")
  (statement := /-- For a nonzero seminorm $p$ on $\mathbb{R}^n$ and
    $A, B \in \mathbb{R}^{n \times n}$, $|\mu(A) - \mu(B)| \le \|A - B\|$
    (\cref{ctds:def:induced-norm:seminorm}, \cref{ctds:def:induced-norm:log-seminorm}).

    Reference: Bullo, \emph{Contraction Theory for Dynamical Systems}
    (ed.~2), Lemma~11.5 (ii). -/)
  (proof := /-- The bound $\mu(C) \le \|I_n + C\| - 1 \le \|C\|$ follows from
    \cref{lem:semicontraction-logSeminorm-le-div} at $h = 1$,
    \cref{ctds:eq:induced-matrix-seminorm:subadditivity} and
    \cref{lem:semicontraction-inducedSeminorm-one}. Combine it at $C = \pm (A - B)$ with
    \cref{ctds:eq:induced-matrix-log-seminorm:subadditivity}. -/)]
theorem abs_logSeminorm_sub_le
    {p : Seminorm ℝ (ι → ℝ)}
    (hp : p ≠ 0)
    (A B : Matrix ι ι ℝ) :
    |logSeminorm p A - logSeminorm p B| ≤ inducedSeminorm p (A - B) := by
  have hle_norm : ∀ C : Matrix ι ι ℝ, logSeminorm p C ≤ inducedSeminorm p C := fun C ↦ by
    have := logSeminorm_le_div hp C one_pos
    rw [one_smul, div_one] at this
    linarith [inducedSeminorm_add_le p 1 C, inducedSeminorm_one hp]
  have hBA : inducedSeminorm p (B - A) = inducedSeminorm p (A - B) := by
    rw [show B - A = (-1 : ℝ) • (A - B) by rw [neg_one_smul, neg_sub], inducedSeminorm_smul,
      abs_neg, abs_one, one_mul]
  have h1 := logSeminorm_add_le hp B (A - B)
  have h2 := logSeminorm_add_le hp A (B - A)
  rw [add_sub_cancel] at h1 h2
  rw [abs_sub_le_iff]
  constructor
  · linarith [hle_norm (A - B)]
  · linarith [hle_norm (B - A)]

end Semicontraction

