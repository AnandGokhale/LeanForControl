# Plan: Lur'e systems

Absolute contractivity of Lur'e systems, following F. Bullo, *Contraction Theory for Dynamical
Systems* (ed. 2), Chapter 9, with the convexity facts of Chapter 8 in
`Analysis/ConvexAnalysis/`.  The book ↔ Lean labels are the `ctds:` blueprint labels.

| File | Content | Book |
|---|---|---|
| `Defs.lean` | slope-restricted and sector-bounded maps, multipliers, Lur'e fields, `ImplicitSystem` (feedbacks, well-posedness, vector field, output-input matrix), contraction matrices, multiplier and design certificates | Sections 9.2–9.5 |
| `Multipliers.lean` | multipliers of scalar, Lipschitz, cocoercive, passive, sector-bounded and gradient maps | Sections 9.2–9.3 |
| `Vertices.lean` | exact vertex criterion in any norm, weighted Euclidean and skew-symmetric cases | Theorem 9.10, Remark 9.11, Corollary 9.12 |
| `MultiplierCertificate.lean` | incremental multiplier certificates imply absolute contractivity, time-varying systems and metrics, systems corollaries | Section 9.4 |
| `LosslessCertificate.lean` | with one multiplier the certificate is also necessary, through the lossless S-Lemma (Section 9.6) | Section 9.4 |
| `PassivityAndBoundedReal.lean` | bounded-real, positive-real and passivity special cases | Section 9.4 |
| `WeightedGradient.lean` | weighted gradient dynamics | Section 9.5 |
| `FeedbackDesign.lean` | contracting feedback design | Section 9.5 |

Supporting files: `MatrixAlgebra/BlockForms.lean`, `Analysis/SLemma.lean`,
`Analysis/ConvexAnalysis/StrongConvex.lean`, and the examples in `Examples/Lure.lean`.

Remaining work only; done items are removed.

## Departures from the book

| Item | Lean statement | What is needed |
|---|---|---|
| Lemma 8.1 (iii) | `ConvexOn.add_inner_gradient_le` covers `ν = 0` only | the strongly convex first-order inequality, `ν > 0` |
| Remark 9.30 (i) | assumes `Q ⪰ 0` | remove the hypothesis or record why the book needs it |
| Proposition 9.27 (i) | stated for each certificate | the book's statement over all certificates, if wanted |
| Notation | the scalar nonlinearity is `φ`, the book writes `ψ` | rename, or note it in the docstrings |

Generalizations of the book, no action needed: Corollary 9.12 holds for `n ≥ 1` (the book
assumes `n ≥ 2`), and Lemma 9.25 and Remark 8.3 hold without `ν > 0`.

Further comparisons with the book, moved here from the docstrings and blueprint statements
(no action needed):

- Definition 9.4: the book states the definition for `q = m` and uses a rectangular `Ψ` in
  Section 9.5.2; `IsIncrMultiplier` allows any `q` (`ctds:def:imm-vector`).
- Section 9.1: the book states the Lur'e vector field on `ℝⁿ` with matrices `A, B, C`;
  `lureField` takes linear maps on a real normed space, so that the vertex criterion holds in any
  norm (`ctds:eq:vector-field:Lure`).
- Lemma 9.21: the book states the case `D = 0`; `lmi_iff_dissipation` allows any `D`
  (`ctds:lemma:Lure-dissipation`).
- Remark 9.20 (iii): `timeVaryingMetric_dt` and `timeVaryingMetric_ct` state the squared form
  `Δxᵀ P Δx` of the book's bound on `‖Δx‖_{2,P^{1/2}}`.
- Theorem 9.10: `lure_osL_le_iff_vertices` gives, for each `b`, the book's equality
  `sup_ψ osL(f) = max_d μ(A + B[d]C)`; statement (ii) of the book (absolute contractivity with
  rate `c`) is the case `b = -c`.  Likewise `lureSkew_osL_le_iff` gives Corollary 9.12 (i).
- Corollary 9.28: with `μ = λ_min(-F)`, `weightedGradient_symmetric_rate` gives the book's rate
  `ν λ_min(-F)`.
- Example 9.17: the book's diagonal multipliers `λ₁M₁ + λ₂M₂ + λ₃M₃` are the case
  `Λ = diag(λ)` of `multiplierGap_no_certificate`, which allows every symmetric `Λ`.
- Lemma 9.2 (i): the book assumes `σ₁ ≤ σ₂`; a slope restriction implies it
  (`SlopeRestricted.le`), so `isScalarIncrMultiplier_slopeMultiplier` does not assume it.
- Lemma 9.33: the book cites the proofs of Dines' theorem and of the S-Lemma; the Lean proofs
  follow Pólik and Terlaky (2007), Section 2.

## Overlaps with the rest of the library

| Overlap | Status |
|---|---|
| `OffBlockNormLe K S r` and `VectorNorm.opNorm` | the spectral norm of the rectangular block `K_{S,Sᶜ}`, written through its bilinear form; `opNorm` covers square matrices only |
| `ContinuousSystem`, `DiscreteSystem` | `ImplicitSystem.vectorField` is the state equation; Theorems 9.10 and 9.15 (i), Remark 9.11 (iii) and Corollary 9.19 have corollaries in `ContinuousSystem.IsInfinitesimallyContractingOn` and `DiscreteSystem.IsContractingOn`, in the namespaces `ContinuousSystem` and `DiscreteSystem`; the discrete-time time-varying case (Remark 9.20 (i)) and the time-varying metrics (Remark 9.20 (iii)) are not yet stated this way |
| `isInfinitesimallyContractingOn_iff_vectorNorm` | time-invariant only; the time-varying sufficient form for any `VectorNorm`, `isInfinitesimallyContractingOn_of_forall_oneSidedLipschitz_le`, is in `Systems/Defs.lean` |
