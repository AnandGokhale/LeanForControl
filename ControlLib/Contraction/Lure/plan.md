# Plan: Lur'e systems

Absolute contractivity of Lur'e systems, following F. Bullo, *Contraction Theory for Dynamical
Systems* (ed. 2), Chapter 9, with the convexity facts of Chapter 8 in
`Analysis/ConvexAnalysis/`.  The book ↔ Lean labels are the `ctds:` blueprint labels.

| File | Content | Book |
|---|---|---|
| `Defs.lean` | slope-restricted and sector-bounded maps, multipliers, Lur'e fields, well-posedness, contraction matrices | Sections 9.2–9.4 |
| `Multipliers.lean` | multipliers of scalar, Lipschitz, cocoercive, passive, sector-bounded and gradient maps | Sections 9.2–9.3 |
| `Vertices.lean` | exact vertex criterion in any norm, weighted Euclidean and skew-symmetric cases | Theorem 9.10, Remark 9.11, Corollary 9.12 |
| `AbsoluteContractivity.lean` | Lur'e LMIs imply absolute contractivity, time-varying systems and metrics | Section 9.4 |
| `Necessity.lean` | necessity of the LMI for one nonlinearity, through the S-Lemma (Section 9.6) | Section 9.4 |
| `SpecialCases.lean` | bounded-real, positive-real and passivity special cases | Section 9.4 |
| `WeightedGradient.lean` | weighted gradient dynamics | Section 9.5 |
| `Design.lean` | contracting feedback design | Section 9.5 |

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

## Overlaps with the rest of the library

| Overlap | Status |
|---|---|
| `OneSidedLipschitz₂` and `osL` on `EuclideanSpace` | bridged by `oneSidedLipschitz₂_iff`; replacing the definition is optional |
| `norm₂`, `normP` and `VectorNorm.lpNorm 2`, `VectorNorm.weightedEuclidean` | `norm₂ v = ‖WithLp.toLp 2 v‖`; a bridge for `normP` is still to be written |
| `ContinuousSystem`, `DiscreteSystem` | `implicitLureField` is the state equation; Theorems 9.10 and 9.15 (i), Remark 9.11 (iii) and Corollary 9.19 have corollaries in `IsInfinitesimallyContractingOn` and `IsContractingOn`; the discrete-time time-varying case and the time-varying metrics are still to be stated this way |
| `isInfinitesimallyContractingOn_iff_vectorNorm` | time-invariant only; a private time-varying form for `weightedEuclidean` lives in `AbsoluteContractivity.lean` and could move to `Systems/Defs.lean` |
