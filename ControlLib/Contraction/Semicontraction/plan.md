# Plan: semicontracting systems

Seminorms, semicontraction and partial contraction, following F. Bullo, *Contraction Theory for
Dynamical Systems* (ed. 2), Chapter 11, with the Laplacian matrices of Appendix A in
`MatrixAlgebra/Laplacian.lean`.  The book ↔ Lean labels are the `ctds:` blueprint labels.

| File | Content | Book |
|---|---|---|
| `Defs.lean` | kernels and perpendicular complements, orthogonal splits, induced and log seminorms, the chapter's seminorms, semicontracting fields, ergodic coefficient, overlap rate, diffusive networks, average Jacobian | Chapter 11 |
| `Seminorms.lean` | invariant subspaces, the consensus projection, seminorms and their kernels, weighted, disagreement and max-min seminorms, seminorms and norms on the perpendicular complement | Sections 11.2–11.3, Example 11.2, Lemma 11.3 |
| `InducedSeminorm.lean` | induced matrix seminorms and log seminorms | Definition 11.4, Lemma 11.5 |
| `LinearBounds.lean` | conditional Coppel inequality, linear systems in seminorms, coordinates, projections, spectral bounds | Lemmas 11.6 and 11.8, Remark 11.7 |
| `PsdSeminorm.lean` | seminorms `‖P^{1/2} ·‖₂` for `P ⪰ 0`, their restricted perpendicular norm in coordinates, nearly optimal weights | Lemma 11.9, equation (11.7) |
| `PartialContraction.lean` | infinitesimal invariance, perpendicular contraction, partial contraction | Section 11.4 |
| `Duality.lean` | projection, distance and dual seminorms, Markov contraction inequality, seminorm duality | Section 11.5 |
| `Averaging.lean` | ergodic coefficient, averaging and Markov contraction, scrambling matrices | Proposition 11.19 |
| `LaplacianFlows.lean` | overlap rate, Laplacian flows, disagreement seminorms, time-varying and affine Laplacian flows | Proposition 11.20, Lemma 11.21, Corollaries 11.22–11.23 |
| `Diffusive.lean` | diffusively-coupled networks, practical synchronization, forward completeness, blended dynamics | Section 11.7 |
| `ModalDisagreement.lean` | modal disagreement seminorm, its kernel, synchronization bound for identical linear systems | equations (11.48)–(11.49) |
| `VirtualSystems.lean` | pseudocontraction, average Jacobian, observer design, all-to-all synchronization | Section 11.8 |

The Laplacian matrices of Appendix A (`MatrixAlgebra/Laplacian.lean`) and the eigenvector
expansions for real symmetric matrices (`MatrixAlgebra/HermitianEigen.lean`) are on `main`
(PR #56).

## Status

All 284 declarations of the 12 modules are proved, with standard axioms only (`propext`,
`Classical.choice`, `Quot.sound`).  The modules need the general-lemmas PR first (26 lemmas
moved to `main` files, section "General lemmas moved to `main` files" below).  On ControlLib
`main` a36dd9d with that PR (2026-12-11): `lake build --wfail` of the
whole library gives no warnings, `runLinter` passes on all 12 modules,
`scripts/check_rules.py` reports no rule finding, `scripts/check_blueprint_labels.py` reports
nothing dangling or duplicated with the Semicontraction section added to `content.tex`, and
`mk_all --check` passes with the 12 modules added to `ControlLib.lean`.

The files follow the book-formalization rules: one fact per declaration (except the single
characterizations listed below), a reference line only on `ctds:` declarations, as the last
line of the docstring and of the blueprint statement, no other mention of the book, and
`private` only for proof steps specific to one proof (7 declarations).

## Declarations

Generated from the code (`gen_decl_table.py`). Regenerate after every change.  Book items are
the `ctds:` rows. The other rows are foundations and carry no book reference.

| Book item | Kind | Lean name | Blueprint label | File | Status |
|---|---|---|---|---|---|
| — | definition | `Semicontraction.simplex` | `def:semicontraction-simplex` | `ControlLib/Contraction/Semicontraction/Defs.lean:45` | — |
| Lemma 11.21(i) | definition | `Semicontraction.essSpecRadius` | `ctds:lemma:disagreement-seminorms:symmetric:ess-spec-radius` | `ControlLib/Contraction/Semicontraction/Defs.lean:64` | — |
| Lemma 11.21(i) | definition | `Semicontraction.essSpecAbscissa` | `ctds:lemma:disagreement-seminorms:symmetric:ess-spec-abscissa` | `ControlLib/Contraction/Semicontraction/Defs.lean:77` | — |
| — | definition | `Semicontraction.ode` | `def:semicontraction-ode` | `ControlLib/Contraction/Semicontraction/Defs.lean:85` | — |
| — | definition | `Semicontraction.IsOrthSplit` | `def:semicontraction-isOrthSplit` | `ControlLib/Contraction/Semicontraction/Defs.lean:96` | — |
| — | definition | `Semicontraction.perp` | `def:semicontraction-perp` | `ControlLib/Contraction/Semicontraction/Defs.lean:105` | — |
| — | definition | `Semicontraction.IsPerpProj` | `def:semicontraction-isPerpProj` | `ControlLib/Contraction/Semicontraction/Defs.lean:117` | — |
| — | theorem | `Semicontraction.eq_zero_of_mem_of_mem_perp` | `lem:semicontraction-eq-zero-of-mem-of-mem-perp` | `ControlLib/Contraction/Semicontraction/Defs.lean:134` | proved |
| Definition 11.1 | definition | `Semicontraction.kernel` | `ctds:sec:seminorms:kernel` | `ControlLib/Contraction/Semicontraction/Defs.lean:148` | — |
| Example 11.2(ii) | definition | `Semicontraction.disagreement` | `ctds:exa:seminorms:ii:disagreement` | `ControlLib/Contraction/Semicontraction/Defs.lean:171` | — |
| equation (11.5) | definition | `Semicontraction.maxmin` | `ctds:eq:maxmin-seminorm` | `ControlLib/Contraction/Semicontraction/Defs.lean:188` | — |
| — | definition | `Semicontraction.IsMedian` | `def:semicontraction-isMedian` | `ControlLib/Contraction/Semicontraction/Defs.lean:200` | — |
| Definition 11.4(i) | definition | `Semicontraction.inducedSeminorm` | `ctds:def:induced-norm:seminorm` | `ControlLib/Contraction/Semicontraction/Defs.lean:216` | — |
| Definition 11.4(ii) | definition | `Semicontraction.logSeminorm` | `ctds:def:induced-norm:log-seminorm` | `ControlLib/Contraction/Semicontraction/Defs.lean:232` | — |
| — | definition | `Semicontraction.psdSeminorm` | `def:semicontraction-psdSeminorm` | `ControlLib/Contraction/Semicontraction/Defs.lean:242` | — |
| — | definition | `Semicontraction.IsPsdWithKernel` | `def:semicontraction-isPsdWithKernel` | `ControlLib/Contraction/Semicontraction/Defs.lean:256` | — |
| Definition 11.10 | definition | `Semicontraction.IsSemicontracting` | `ctds:def:semicontracting` | `ControlLib/Contraction/Semicontraction/Defs.lean:275` | — |
| Example 11.13 | definition | `Semicontraction.diffSeminorm` | `ctds:exa:perpendicular+parallel:seminorm` | `ControlLib/Contraction/Semicontraction/Defs.lean:287` | — |
| Definition 11.16 | definition | `Semicontraction.projSeminorm` | `ctds:def:proj-dist-seminorms:proj` | `ControlLib/Contraction/Semicontraction/Defs.lean:302` | — |
| — | definition | `Semicontraction.lpSubspace` | `def:semicontraction-lpSubspace` | `ControlLib/Contraction/Semicontraction/Defs.lean:311` | — |
| Definition 11.16 | definition | `Semicontraction.distSeminorm` | `ctds:def:proj-dist-seminorms:dist` | `ControlLib/Contraction/Semicontraction/Defs.lean:326` | — |
| equation (11.29) | definition | `Semicontraction.dualSeminorm` | `ctds:eq:dual-seminorm:def` | `ControlLib/Contraction/Semicontraction/Defs.lean:343` | — |
| equation (11.34) | definition | `Semicontraction.ergodicCoeff` | `ctds:eq:tau1-def` | `ControlLib/Contraction/Semicontraction/Defs.lean:357` | — |
| — | definition | `Semicontraction.dTV` | `def:semicontraction-dTV` | `ControlLib/Contraction/Semicontraction/Defs.lean:365` | — |
| equation (11.37) | definition | `Semicontraction.overlapRate` | `ctds:eq:overlap-rate` | `ControlLib/Contraction/Semicontraction/Defs.lean:381` | — |
| equation (11.44) | definition | `Semicontraction.laplacianSetRate` | `ctds:eq:Laplacian-flow-rate` | `ControlLib/Contraction/Semicontraction/Defs.lean:397` | — |
| — | definition | `Semicontraction.node` | `def:semicontraction-node` | `ControlLib/Contraction/Semicontraction/Defs.lean:405` | — |
| equation (11.51) | definition | `Semicontraction.wDisagreement` | `ctds:eq:weighted-disagreement` | `ControlLib/Contraction/Semicontraction/Defs.lean:426` | — |
| equation (11.52) | definition | `Semicontraction.heterogeneity` | `ctds:eq:heterogeneity` | `ControlLib/Contraction/Semicontraction/Defs.lean:441` | — |
| equation (11.50) | definition | `Semicontraction.diffusiveField` | `ctds:eq:diffusive` | `ControlLib/Contraction/Semicontraction/Defs.lean:456` | — |
| — | definition | `Semicontraction.diffusiveJac` | `def:semicontraction-diffusiveJac` | `ControlLib/Contraction/Semicontraction/Defs.lean:467` | — |
| — | definition | `Semicontraction.avgJacobian` | `def:semicontraction-avgJacobian` | `ControlLib/Contraction/Semicontraction/Defs.lean:477` | — |
| equation (11.48) | definition | `Semicontraction.modalDisagreement` | `ctds:eq:modal-disagreement` | `ControlLib/Contraction/Semicontraction/Defs.lean:504` | — |
| — | theorem | `Semicontraction.modalDisagreement_apply` | `lem:semicontraction-modalDisagreement-apply` | `ControlLib/Contraction/Semicontraction/Defs.lean:547` | proved |
| Section 11.2, item 4 after equation (11.2) | theorem | `Semicontraction.invariant_iff_offBlock_eq_zero` | `ctds:sec:vector-subspaces:invariance` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:49` | proved |
| Section 11.2, the consensus example | theorem | `Semicontraction.consensusProj_isPerpProj` | `ctds:sec:vector-subspaces:consensus:perp-proj` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:86` | proved |
| Section 11.2, the consensus example | theorem | `Semicontraction.posSemidef_consensusProj` | `ctds:sec:vector-subspaces:consensus:posSemidef` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:110` | proved |
| — | theorem | `Semicontraction.seminorm_le_mul_norm` | `lem:semicontraction-seminorm-le-mul-norm` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:128` | proved |
| Section 11.3, property 2 after Definition 11.1 | theorem | `Semicontraction.seminorm_convexOn` | `ctds:sec:seminorms:convex` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:157` | proved |
| Section 11.3, property 2 after Definition 11.1 | theorem | `Semicontraction.seminorm_continuous` | `ctds:sec:seminorms:continuous` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:176` | proved |
| Section 11.3, property 4 after Definition 11.1 | theorem | `Semicontraction.seminorm_abs_sub_le_add` | `ctds:fact:seminorm:add` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:200` | proved |
| Section 11.3, property 4 after Definition 11.1 | theorem | `Semicontraction.seminorm_abs_sub_le_sub` | `ctds:fact:seminorm:sub` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:221` | proved |
| equation (11.3) | theorem | `Semicontraction.apply_add_of_mem_kernel` | `ctds:eq:seminorm:kernel-invariance:add` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:241` | proved |
| equation (11.3) | theorem | `Semicontraction.apply_mulVec_of_isPerpProj` | `ctds:eq:seminorm:kernel-invariance:proj` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:269` | proved |
| Example 11.2(i) | theorem | `Semicontraction.weightedSeminorm_kernel` | `ctds:exa:seminorms:i` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:292` | proved |
| Example 11.2(ii) | theorem | `Semicontraction.disagreement_eq_sqrt` | `ctds:exa:seminorms:ii:formula` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:320` | proved |
| Example 11.2 | theorem | `Semicontraction.kernel_disagreement` | `ctds:exa:seminorms:ii:kernel` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:355` | proved |
| — | theorem | `Semicontraction.maxmin_spec` | `lem:semicontraction-maxmin-spec` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:381` | proved |
| — | theorem | `Semicontraction.maxmin_le_iff` | `lem:semicontraction-maxmin-le-iff` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:399` | proved |
| Example 11.2(iii) | theorem | `Semicontraction.maxminSeminorm` | `ctds:exa:seminorms:iii` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:421` | proved |
| Lemma 11.3(i) | theorem | `Semicontraction.eq_zero_of_mem_perp_kernel` | `ctds:lemma:seminorm-norm:restriction` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:480` | proved |
| Lemma 11.3(ii) | theorem | `Semicontraction.seminorm_of_perpNorm` | `ctds:lemma:seminorm-norm:projection` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:506` | proved |
| — | theorem | `Semicontraction.exists_isPerpProj` | `lem:semicontraction-exists-isPerpProj` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:538` | proved |
| — | theorem | `Semicontraction.IsPerpProj.mulVec_eq` | `lem:semicontraction-isPerpProj-mulVec-eq` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:575` | proved |
| — | theorem | `Semicontraction.IsPerpProj.unique` | `lem:semicontraction-isPerpProj-unique` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:594` | proved |
| — | theorem | `Semicontraction.IsPerpProj.transpose_eq` | `lem:semicontraction-isPerpProj-symm` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:613` | proved |
| — | theorem | `Semicontraction.IsPerpProj.mul_self` | `lem:semicontraction-isPerpProj-idem` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:640` | proved |
| — | theorem | `Semicontraction.perp_perp` | `lem:semicontraction-perp-perp` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:656` | proved |
| — | theorem | `Semicontraction.exists_mul_norm_le_of_mem_perp` | `lem:semicontraction-exists-mul-norm-le-of-mem-perp` | `ControlLib/Contraction/Semicontraction/Seminorms.lean:682` | proved |
| — | theorem | `Semicontraction.inducedSeminorm_nonneg` | `lem:semicontraction-inducedSeminorm-nonneg` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:53` | proved |
| — | theorem | `Semicontraction.bddAbove_inducedSeminorm_set` | `lem:semicontraction-bddAbove-inducedSeminorm-set` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:72` | proved |
| — | theorem | `Semicontraction.le_inducedSeminorm` | `lem:semicontraction-le-inducedSeminorm` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:103` | proved |
| — | theorem | `Semicontraction.inducedSeminorm_le` | `lem:semicontraction-inducedSeminorm-le` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:131` | proved |
| Lemma 11.5(i), (IS2) | theorem | `Semicontraction.inducedSeminorm_add_le` | `ctds:eq:induced-matrix-seminorm:subadditivity` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:159` | proved |
| Lemma 11.5(i), (IS1) | theorem | `Semicontraction.inducedSeminorm_smul` | `ctds:eq:induced-matrix-seminorm:homogeneity` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:184` | proved |
| — | theorem | `Semicontraction.exists_mem_perp_kernel_apply_eq_one` | `lem:semicontraction-exists-mem-perp-kernel-apply-eq-one` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:214` | proved |
| — | theorem | `Semicontraction.inducedSeminorm_one` | `lem:semicontraction-inducedSeminorm-one` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:235` | proved |
| — | theorem | `Semicontraction.convexOn_inducedSeminorm_add_smul` | `lem:semicontraction-convexOn-inducedSeminorm-add-smul` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:252` | proved |
| — | theorem | `Semicontraction.logSeminorm_le_div` | `lem:semicontraction-logSeminorm-le-div` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:278` | proved |
| Lemma 11.5(ii) | theorem | `Semicontraction.hasDerivWithinAt_logSeminorm` | `ctds:lemma:basic-props-induced-semi:log-seminorm:limit` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:306` | proved |
| — | theorem | `Semicontraction.logSeminorm_zero` | `lem:semicontraction-logSeminorm-zero` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:317` | proved |
| — | theorem | `Semicontraction.logSeminorm_smul_of_pos` | `lem:semicontraction-logSeminorm-smul-of-pos` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:330` | proved |
| Definition 11.4(i) | theorem | `Semicontraction.inducedSeminorm_toSeminorm_eq_opNorm` | `ctds:def:induced-norm:vectorNorm:opNorm` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:362` | proved |
| Definition 11.4(ii) | theorem | `Semicontraction.logSeminorm_toSeminorm_eq_logNorm` | `ctds:def:induced-norm:vectorNorm:logNorm` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:388` | proved |
| — | theorem | `Semicontraction.sSup_eq_inducedSeminorm_of_subset` | `lem:semicontraction-sSup-eq-inducedSeminorm-of-subset` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:410` | proved |
| the paragraph after Definition 11.4 | theorem | `Semicontraction.inducedSeminorm_eq_sSup_le_one` | `ctds:def:induced-norm:basic:le-one` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:443` | proved |
| the paragraph after Definition 11.4 | theorem | `Semicontraction.inducedSeminorm_smul_one` | `ctds:def:induced-norm:basic:smul-one` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:467` | proved |
| the paragraph after Definition 11.4 | theorem | `Semicontraction.logSeminorm_smul_one` | `ctds:def:induced-norm:basic:log-smul-one` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:488` | proved |
| — | theorem | `Semicontraction.apply_mulVec_proj_of_invariant` | `lem:semicontraction-apply-mulVec-proj-of-invariant` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:513` | proved |
| Lemma 11.5(i), (IS3) | theorem | `Semicontraction.inducedSeminorm_eq_of_invariant` | `ctds:eq:induced-matrix-seminorm:simplified` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:539` | proved |
| Lemma 11.5(i), (IS5) | theorem | `Semicontraction.le_inducedSeminorm_of_invariant` | `ctds:eq:induced-matrix-seminorm:submultiplicativity-vector` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:574` | proved |
| Lemma 11.5(i), (IS4) | theorem | `Semicontraction.inducedSeminorm_mul_le` | `ctds:eq:induced-matrix-seminorm:submultiplicativity` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:602` | proved |
| Lemma 11.5(i), (IS6) | theorem | `Semicontraction.inducedSeminorm_mul_le_of_transpose` | `ctds:eq:induced-matrix-seminorm:submultiplicativity-transpose` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:630` | proved |
| Lemma 11.5(i), (IS7) | theorem | `Semicontraction.inducedSeminorm_proj` | `ctds:eq:induced-matrix-seminorm:projection` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:661` | proved |
| Lemma 11.5(ii), (LS5) | theorem | `Semicontraction.logSeminorm_proj` | `ctds:eq:induced-matrix-log-seminorm:projection` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:687` | proved |
| Lemma 11.5(ii), (LS1) | theorem | `Semicontraction.logSeminorm_smul` | `ctds:eq:induced-matrix-log-seminorm:homogeneity` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:718` | proved |
| Lemma 11.5(ii), (LS2) | theorem | `Semicontraction.logSeminorm_add_le` | `ctds:eq:induced-matrix-log-seminorm:subadditivity` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:746` | proved |
| Lemma 11.5(ii), (LS3) | theorem | `Semicontraction.abs_logSeminorm_sub_le` | `ctds:eq:induced-matrix-log-seminorm:difference` | `ControlLib/Contraction/Semicontraction/InducedSeminorm.lean:799` | proved |
| — | theorem | `Semicontraction.seminorm_add_eq_of_eq_zero` | `lem:semicontraction-seminorm-add-eq-of-eq-zero` | `ControlLib/Contraction/Semicontraction/LinearBounds.lean:58` | proved |
| — | theorem | `Semicontraction.diniDerivRight_seminorm_le` | `lem:semicontraction-diniDerivRight-seminorm-le` | `ControlLib/Contraction/Semicontraction/LinearBounds.lean:88` | proved |
| — | theorem | `Semicontraction.seminorm_le_of_hasDerivWithinAt` | `lem:semicontraction-seminorm-le-of-hasDerivWithinAt` | `ControlLib/Contraction/Semicontraction/LinearBounds.lean:153` | proved |
| — | theorem | `Semicontraction.seminorm_add_smul_mulVec_le` | `lem:semicontraction-seminorm-add-smul-mulVec-le` | `ControlLib/Contraction/Semicontraction/LinearBounds.lean:183` | proved |
| Lemma 11.5(ii) | theorem | `Semicontraction.inducedSeminorm_exp_le` | `ctds:eq:induced-matrix-log-seminorm:Coppel` | `ControlLib/Contraction/Semicontraction/LinearBounds.lean:217` | proved |
| equations (11.10) and (11.11) | theorem | `Semicontraction.linear_dt_bound` | `ctds:eq:linear-bounds:dt-solution` | `ControlLib/Contraction/Semicontraction/LinearBounds.lean:259` | proved |
| equation (11.12) | theorem | `Semicontraction.linear_ct_diniDerivRight_le` | `ctds:eq:linear-bounds:ct-differential` | `ControlLib/Contraction/Semicontraction/LinearBounds.lean:302` | proved |
| equation (11.13) | theorem | `Semicontraction.linear_ct_bound` | `ctds:eq:linear-bounds:ct-solution` | `ControlLib/Contraction/Semicontraction/LinearBounds.lean:342` | proved |
| — | theorem | `Semicontraction.orthSplit_mulVec_mem_perp` | `lem:semicontraction-orthSplit-mulVec-mem-perp` | `ControlLib/Contraction/Semicontraction/LinearBounds.lean:371` | proved |
| — | theorem | `Semicontraction.orthSplit_eq_zero_of_seminorm_eq_zero` | `lem:semicontraction-orthSplit-eq-zero-of-seminorm-eq-zero` | `ControlLib/Contraction/Semicontraction/LinearBounds.lean:397` | proved |
| Lemma 11.6(i) | theorem | `Semicontraction.inducedSeminorm_eq_of_orthSplit` | `ctds:lemma:wellp-seminorms:coordinates:seminorm` | `ControlLib/Contraction/Semicontraction/LinearBounds.lean:431` | proved |
| Lemma 11.6(i) | theorem | `Semicontraction.logSeminorm_eq_of_orthSplit` | `ctds:lemma:wellp-seminorms:coordinates:log-seminorm` | `ControlLib/Contraction/Semicontraction/LinearBounds.lean:498` | proved |
| Lemma 11.6(ii) | theorem | `Semicontraction.inducedSeminorm_eq_opNorm_of_rank` | `ctds:lemma:wellp-seminorms:full-rank:seminorm` | `ControlLib/Contraction/Semicontraction/LinearBounds.lean:533` | proved |
| Lemma 11.6(ii) | theorem | `Semicontraction.logSeminorm_eq_logNorm_of_rank` | `ctds:lemma:wellp-seminorms:full-rank:log-seminorm` | `ControlLib/Contraction/Semicontraction/LinearBounds.lean:600` | proved |
| Lemma 11.6(iii) | theorem | `Semicontraction.inducedSeminorm_projection` | `ctds:lemma:wellp-seminorms:projection` | `ControlLib/Contraction/Semicontraction/LinearBounds.lean:634` | proved |
| Remark 11.7 | theorem | `Semicontraction.linear_dt_bound_of_perp_invariant` | `ctds:rem:conserved-linear:dt` | `ControlLib/Contraction/Semicontraction/LinearBounds.lean:707` | proved |
| Remark 11.7 | theorem | `Semicontraction.linear_ct_bound_of_perp_invariant` | `ctds:rem:conserved-linear:ct` | `ControlLib/Contraction/Semicontraction/LinearBounds.lean:756` | proved |
| Lemma 11.8(i) | theorem | `Semicontraction.charpoly_eq_of_invariant` | `ctds:lemma:spectral-seminorms:decomposition` | `ControlLib/Contraction/Semicontraction/LinearBounds.lean:844` | proved |
| Lemma 11.8(ii) | theorem | `Semicontraction.realSpectralRadius_le_inducedSeminorm` | `ctds:lemma:spectral-seminorms:bounds:radius` | `ControlLib/Contraction/Semicontraction/LinearBounds.lean:892` | proved |
| Lemma 11.8(ii) | theorem | `Semicontraction.spectralAbscissa_le_logSeminorm` | `ctds:lemma:spectral-seminorms:bounds:abscissa` | `ControlLib/Contraction/Semicontraction/LinearBounds.lean:927` | proved |
| — | theorem | `Semicontraction.psdSeminorm_sq` | `lem:semicontraction-psdSeminorm-sq` | `ControlLib/Contraction/Semicontraction/PsdSeminorm.lean:49` | proved |
| — | theorem | `Semicontraction.psdSeminorm_eq_zero_iff` | `lem:semicontraction-psdSeminorm-eq-zero-iff` | `ControlLib/Contraction/Semicontraction/PsdSeminorm.lean:70` | proved |
| — | theorem | `Semicontraction.psdSeminorm_add_smul_sq` | `lem:semicontraction-psdSeminorm-add-smul-sq` | `ControlLib/Contraction/Semicontraction/PsdSeminorm.lean:97` | proved |
| Lemma 11.9(i) | theorem | `Semicontraction.isLeast_inducedSeminorm_psdSeminorm` | `ctds:lemma:wellp-seminorms-ell2:general:seminorm` | `ControlLib/Contraction/Semicontraction/PsdSeminorm.lean:131` | proved |
| Lemma 11.9(i) | theorem | `Semicontraction.isLeast_logSeminorm_psdSeminorm` | `ctds:lemma:wellp-seminorms-ell2:general:log-seminorm` | `ControlLib/Contraction/Semicontraction/PsdSeminorm.lean:201` | proved |
| Lemma 11.9(ii) | theorem | `Semicontraction.isLeast_inducedSeminorm_psdSeminorm_of_invariant` | `ctds:lemma:wellp-seminorms-ell2:invariant:seminorm` | `ControlLib/Contraction/Semicontraction/PsdSeminorm.lean:335` | proved |
| Lemma 11.9(ii) | theorem | `Semicontraction.isLeast_logSeminorm_psdSeminorm_of_invariant` | `ctds:lemma:wellp-seminorms-ell2:invariant:log-seminorm` | `ControlLib/Contraction/Semicontraction/PsdSeminorm.lean:374` | proved |
| — | theorem | `Semicontraction.orthSplit_mulVec_eq_zero_iff` | `lem:semicontraction-orthSplit-mulVec-eq-zero-iff` | `ControlLib/Contraction/Semicontraction/PsdSeminorm.lean:409` | proved |
| — | theorem | `Semicontraction.kernel_psdSeminorm_orthSplit` | `lem:semicontraction-kernel-psdSeminorm-orthSplit` | `ControlLib/Contraction/Semicontraction/PsdSeminorm.lean:451` | proved |
| — | theorem | `Semicontraction.psdSeminorm_orthSplit_comp` | `lem:semicontraction-psdSeminorm-orthSplit-comp` | `ControlLib/Contraction/Semicontraction/PsdSeminorm.lean:476` | proved |
| equation (11.7) | theorem | `Semicontraction.psdSeminorm_mulVec_sq` | `ctds:eq:restricted-perp-norm-coord-P` | `ControlLib/Contraction/Semicontraction/PsdSeminorm.lean:510` | proved |
| equation (11.7) | theorem | `Semicontraction.posDef_transpose_mul_mul_of_orthSplit` | `ctds:eq:restricted-perp-norm-coord-P:posDef` | `ControlLib/Contraction/Semicontraction/PsdSeminorm.lean:533` | proved |
| equation (11.7) | theorem | `Semicontraction.psdSeminorm_comp_eq_weightedEuclidean_of_orthSplit` | `ctds:eq:restricted-perp-norm-coord-P:weightedEuclidean` | `ControlLib/Contraction/Semicontraction/PsdSeminorm.lean:576` | proved |
| Lemma 11.9(iii) | theorem | `Semicontraction.psdSeminorm_nearlyOptimal_inducedSeminorm` | `ctds:lemma:wellp-seminorms-ell2:invariant-optimal:seminorm` | `ControlLib/Contraction/Semicontraction/PsdSeminorm.lean:611` | proved |
| Lemma 11.9(iii) | theorem | `Semicontraction.psdSeminorm_nearlyOptimal_logSeminorm` | `ctds:lemma:wellp-seminorms-ell2:invariant-optimal:log-seminorm` | `ControlLib/Contraction/Semicontraction/PsdSeminorm.lean:679` | proved |
| — | theorem | `Semicontraction.hasDerivAt_line_of_hasJacobianAt` | `lem:semicontraction-hasDerivAt-line-of-hasJacobianAt` | `ControlLib/Contraction/Semicontraction/PartialContraction.lean:46` | proved |
| — | theorem | `Semicontraction.mem_of_perpProj_mulVec_eq_zero` | `lem:semicontraction-mem-of-perpProj-mulVec-eq-zero` | `ControlLib/Contraction/Semicontraction/PartialContraction.lean:66` | proved |
| Lemma 11.11, equation (11.21) | theorem | `Semicontraction.infInvariance_iff` | `ctds:eq:inf-invariance` | `ControlLib/Contraction/Semicontraction/PartialContraction.lean:92` | proved |
| Lemma 11.11 | theorem | `Semicontraction.infInvariance_iff_cascade` | `ctds:lemma:inf-invariance+cascade` | `ControlLib/Contraction/Semicontraction/PartialContraction.lean:140` | proved |
| Theorem 11.12(i) | theorem | `Semicontraction.perpContraction_contracting` | `ctds:thm:perpcontraction:contracting` | `ControlLib/Contraction/Semicontraction/PartialContraction.lean:175` | proved |
| — | theorem | `Semicontraction.seminorm_sub_le_exp_of_perpField` | `lem:semicontraction-seminorm-sub-le-exp-of-perpField` | `ControlLib/Contraction/Semicontraction/PartialContraction.lean:208` | proved |
| Theorem 11.12(ii) | theorem | `Semicontraction.perpContraction_trajectories` | `ctds:thm:perpcontraction:trajectories` | `ControlLib/Contraction/Semicontraction/PartialContraction.lean:327` | proved |
| Theorem 11.14 | theorem | `Semicontraction.partialContraction` | `ctds:thm:partialcontraction` | `ControlLib/Contraction/Semicontraction/PartialContraction.lean:385` | proved |
| — | theorem | `Semicontraction.diffSeminorm_apply` | `lem:semicontraction-diffSeminorm-apply` | `ControlLib/Contraction/Semicontraction/PartialContraction.lean:442` | proved |
| Example 11.13 | theorem | `Semicontraction.perpendicularParallel_logSeminorm_first` | `ctds:exa:perpendicular+parallel:first-log-seminorm` | `ControlLib/Contraction/Semicontraction/PartialContraction.lean:499` | proved |
| Example 11.13 | theorem | `Semicontraction.perpendicularParallel_logSeminorm_second` | `ctds:exa:perpendicular+parallel:second-log-seminorm` | `ControlLib/Contraction/Semicontraction/PartialContraction.lean:525` | proved |
| Example 11.13 | theorem | `Semicontraction.perpendicularParallel_mulVec_one_first` | `ctds:exa:perpendicular+parallel:first-invariant` | `ControlLib/Contraction/Semicontraction/PartialContraction.lean:547` | proved |
| Example 11.13 | theorem | `Semicontraction.perpendicularParallel_mulVec_one_not_mem_second` | `ctds:exa:perpendicular+parallel:second-not-invariant` | `ControlLib/Contraction/Semicontraction/PartialContraction.lean:566` | proved |
| — | theorem | `Semicontraction.mem_lpSubspace_iff` | `lem:semicontraction-mem-lpSubspace-iff` | `ControlLib/Contraction/Semicontraction/Duality.lean:51` | proved |
| — | theorem | `Semicontraction.distSeminorm_eq_infDist` | `lem:semicontraction-distSeminorm-eq-infDist` | `ControlLib/Contraction/Semicontraction/Duality.lean:72` | proved |
| Definition 11.16 | theorem | `Semicontraction.distSeminorm_isLeast` | `ctds:def:proj-dist-seminorms:dist-attained` | `ControlLib/Contraction/Semicontraction/Duality.lean:97` | proved |
| — | theorem | `Semicontraction.projSeminorm_apply` | `lem:semicontraction-projSeminorm-apply` | `ControlLib/Contraction/Semicontraction/Duality.lean:121` | proved |
| Definition 11.16 | theorem | `Semicontraction.kernel_projSeminorm` | `ctds:def:proj-dist-seminorms:kernel-proj` | `ControlLib/Contraction/Semicontraction/Duality.lean:144` | proved |
| Definition 11.16 | theorem | `Semicontraction.kernel_distSeminorm` | `ctds:def:proj-dist-seminorms:kernel-dist` | `ControlLib/Contraction/Semicontraction/Duality.lean:170` | proved |
| equation (11.27) | theorem | `Semicontraction.distSeminorm_le_projSeminorm` | `ctds:def:proj-dist-seminorms:dist-le-proj` | `ControlLib/Contraction/Semicontraction/Duality.lean:198` | proved |
| equation (11.27) | theorem | `Semicontraction.distSeminorm_two_eq_projSeminorm` | `ctds:def:proj-dist-seminorms:dist-eq-proj-two` | `ControlLib/Contraction/Semicontraction/Duality.lean:224` | proved |
| — | theorem | `Semicontraction.mem_perp_consensusSpace_iff` | `lem:semicontraction-mem-perp-consensusSpace-iff` | `ControlLib/Contraction/Semicontraction/Duality.lean:255` | proved |
| equation (11.28) | theorem | `Semicontraction.maxmin_eq_two_mul_distSeminorm` | `ctds:eq:maxmin-TV-normalizations:maxmin` | `ControlLib/Contraction/Semicontraction/Duality.lean:283` | proved |
| equation (11.28) | theorem | `Semicontraction.lpNorm_one_sub_eq_projSeminorm` | `ctds:eq:maxmin-TV-normalizations:TV` | `ControlLib/Contraction/Semicontraction/Duality.lean:334` | proved |
| — | theorem | `Semicontraction.sum_abs_sub_le_of_two_mul_card_le` | `lem:semicontraction-sum-abs-sub-le-of-two-mul-card-le` | `ControlLib/Contraction/Semicontraction/Duality.lean:358` | proved |
| — | theorem | `Semicontraction.IsMedian.sum_abs_sub_le` | `lem:semicontraction-isMedian-sum-abs-sub-le` | `ControlLib/Contraction/Semicontraction/Duality.lean:394` | proved |
| — | theorem | `Semicontraction.exists_isMedian` | `lem:semicontraction-exists-isMedian` | `ControlLib/Contraction/Semicontraction/Duality.lean:420` | proved |
| Table 11.1 | theorem | `Semicontraction.projSeminorm_consensusProj_one` | `ctds:table:consensus-seminorms:proj-one` | `ControlLib/Contraction/Semicontraction/Duality.lean:471` | proved |
| Table 11.1 | theorem | `Semicontraction.projSeminorm_consensusProj_two` | `ctds:table:consensus-seminorms:proj-two` | `ControlLib/Contraction/Semicontraction/Duality.lean:495` | proved |
| Table 11.1 | theorem | `Semicontraction.projSeminorm_consensusProj_top` | `ctds:table:consensus-seminorms:proj-top` | `ControlLib/Contraction/Semicontraction/Duality.lean:518` | proved |
| Table 11.1 | theorem | `Semicontraction.distSeminorm_consensusSpace_one` | `ctds:table:consensus-seminorms:dist-one` | `ControlLib/Contraction/Semicontraction/Duality.lean:543` | proved |
| Table 11.1 | theorem | `Semicontraction.distSeminorm_consensusSpace_two` | `ctds:table:consensus-seminorms:dist-two` | `ControlLib/Contraction/Semicontraction/Duality.lean:577` | proved |
| Table 11.1 | theorem | `Semicontraction.distSeminorm_consensusSpace_top` | `ctds:table:consensus-seminorms:dist-top` | `ControlLib/Contraction/Semicontraction/Duality.lean:603` | proved |
| equation (11.29) | theorem | `Semicontraction.dualSeminorm_isGreatest` | `ctds:eq:dual-seminorm:max` | `ControlLib/Contraction/Semicontraction/Duality.lean:632` | proved |
| the paragraph after equation (11.29) | theorem | `Semicontraction.kernel_dualSeminorm` | `ctds:eq:dual-seminorm:kernel` | `ControlLib/Contraction/Semicontraction/Duality.lean:716` | proved |
| — | theorem | `Semicontraction.dotProduct_perpProj` | `lem:semicontraction-dotProduct-perpProj` | `ControlLib/Contraction/Semicontraction/Duality.lean:759` | proved |
| — | theorem | `Semicontraction.dotProduct_eq_perpProj_dotProduct` | `lem:semicontraction-dotProduct-eq-perpProj-dotProduct` | `ControlLib/Contraction/Semicontraction/Duality.lean:782` | proved |
| Lemma 11.17(i) | theorem | `Semicontraction.dualSeminorm_distSeminorm` | `ctds:lemma:proj-dist-duality:dual:dist` | `ControlLib/Contraction/Semicontraction/Duality.lean:813` | proved |
| Lemma 11.17(i) | theorem | `Semicontraction.dualSeminorm_projSeminorm` | `ctds:lemma:proj-dist-duality:dual:proj` | `ControlLib/Contraction/Semicontraction/Duality.lean:868` | proved |
| Lemma 11.17(ii) | theorem | `Semicontraction.abs_dotProduct_perpProj_le` | `ctds:lemma:proj-dist-duality:Holder:ineq` | `ControlLib/Contraction/Semicontraction/Duality.lean:949` | proved |
| Lemma 11.17(ii) | theorem | `Semicontraction.isGreatest_dotProduct_perpProj` | `ctds:lemma:proj-dist-duality:Holder:max` | `ControlLib/Contraction/Semicontraction/Duality.lean:986` | proved |
| Theorem 11.18 | theorem | `Semicontraction.inducedSeminorm_distSeminorm_eq` | `ctds:thm:seminorm-duality:induced` | `ControlLib/Contraction/Semicontraction/Duality.lean:1030` | proved |
| Theorem 11.18 | theorem | `Semicontraction.logSeminorm_distSeminorm_eq` | `ctds:thm:seminorm-duality:log` | `ControlLib/Contraction/Semicontraction/Duality.lean:1100` | proved |
| — | theorem | `Semicontraction.le_iSup₂_of_finite` | `lem:semicontraction-le-iSup2-of-finite` | `ControlLib/Contraction/Semicontraction/Averaging.lean:41` | proved |
| — | theorem | `Semicontraction.iInf₂_le_of_finite` | `lem:semicontraction-iInf2-le-of-finite` | `ControlLib/Contraction/Semicontraction/Averaging.lean:56` | proved |
| — | theorem | `Semicontraction.exists_iInf₂_eq_of_finite` | `lem:semicontraction-exists-iInf2-eq-of-finite` | `ControlLib/Contraction/Semicontraction/Averaging.lean:73` | proved |
| — | theorem | `Semicontraction.transpose_mulVec_mem_perp_consensusSpace` | `lem:semicontraction-transpose-mulVec-mem-perp-consensusSpace` | `ControlLib/Contraction/Semicontraction/Averaging.lean:92` | proved |
| — | theorem | `Semicontraction.distTop_mulVec_le` | `lem:semicontraction-distTop-mulVec-le` | `ControlLib/Contraction/Semicontraction/Averaging.lean:117` | proved |
| Proposition 11.19(i) | theorem | `Semicontraction.ergodicCoeff_eq_inducedSeminorm_projSeminorm` | `ctds:prop:averaging-Markov:formulas:proj` | `ControlLib/Contraction/Semicontraction/Averaging.lean:175` | proved |
| Proposition 11.19(i) | theorem | `Semicontraction.ergodicCoeff_eq_inducedSeminorm_distSeminorm` | `ctds:prop:averaging-Markov:formulas:dist` | `ControlLib/Contraction/Semicontraction/Averaging.lean:220` | proved |
| Proposition 11.19(i) | theorem | `Semicontraction.ergodicCoeff_eq_iSup_sum_abs_sub` | `ctds:prop:averaging-Markov:formulas:rows` | `ControlLib/Contraction/Semicontraction/Averaging.lean:247` | proved |
| Proposition 11.19(i) | theorem | `Semicontraction.ergodicCoeff_eq_one_sub_iInf_sum_min` | `ctds:prop:averaging-Markov:formulas:overlap` | `ControlLib/Contraction/Semicontraction/Averaging.lean:308` | proved |
| Proposition 11.19(i) | theorem | `Semicontraction.ergodicCoeff_nonneg` | `ctds:prop:averaging-Markov:formulas:nonneg` | `ControlLib/Contraction/Semicontraction/Averaging.lean:357` | proved |
| Proposition 11.19(i) | theorem | `Semicontraction.ergodicCoeff_le_one` | `ctds:prop:averaging-Markov:formulas:le-one` | `ControlLib/Contraction/Semicontraction/Averaging.lean:378` | proved |
| Proposition 11.19(ii) | theorem | `Semicontraction.averaging_contraction` | `ctds:prop:averaging-Markov:averaging` | `ControlLib/Contraction/Semicontraction/Averaging.lean:412` | proved |
| Proposition 11.19(iii) | theorem | `Semicontraction.markov_contraction` | `ctds:prop:averaging-Markov:Markov` | `ControlLib/Contraction/Semicontraction/Averaging.lean:440` | proved |
| Proposition 11.19(iv) | theorem | `Semicontraction.ergodicCoeff_lt_one_iff_scrambling` | `ctds:prop:averaging-Markov:scrambling-iff` | `ControlLib/Contraction/Semicontraction/Averaging.lean:477` | proved |
| — | theorem | `Semicontraction.transpose_mulVec_mem_simplex` | `lem:semicontraction-transpose-mulVec-mem-simplex` | `ControlLib/Contraction/Semicontraction/Averaging.lean:507` | proved |
| — | theorem | `Semicontraction.eq_of_dTV_nonpos` | `lem:semicontraction-eq-of-dTV-nonpos` | `ControlLib/Contraction/Semicontraction/Averaging.lean:527` | proved |
| — | theorem | `Semicontraction.abs_sub_dotProduct_le_two_distTop` | `lem:semicontraction-abs-sub-dotProduct-le-two-distTop` | `ControlLib/Contraction/Semicontraction/Averaging.lean:552` | proved |
| — | theorem | `Semicontraction.transpose_pow_mulVec_mem_simplex` | `lem:semicontraction-transpose-pow-mulVec-mem-simplex` | `ControlLib/Contraction/Semicontraction/Averaging.lean:590` | proved |
| — | theorem | `Semicontraction.dTV_transpose_pow_mulVec_le` | `lem:semicontraction-dTV-transpose-pow-mulVec-le` | `ControlLib/Contraction/Semicontraction/Averaging.lean:618` | proved |
| Proposition 11.19(iv) | theorem | `Semicontraction.existsUnique_stationary_of_ergodicCoeff_lt_one` | `ctds:prop:averaging-Markov:scrambling-convergence:stationary` | `ControlLib/Contraction/Semicontraction/Averaging.lean:657` | proved |
| Proposition 11.19(iv) and equation (11.36) | theorem | `Semicontraction.dTV_transpose_pow_mulVec_le_of_stationary` | `ctds:prop:averaging-Markov:scrambling-convergence:TV` | `ControlLib/Contraction/Semicontraction/Averaging.lean:733` | proved |
| Proposition 11.19(iv) and equation (11.36) | theorem | `Semicontraction.distSeminorm_pow_mulVec_le` | `ctds:prop:averaging-Markov:scrambling-convergence:dist` | `ControlLib/Contraction/Semicontraction/Averaging.lean:769` | proved |
| Proposition 11.19(iv) | theorem | `Semicontraction.tendsto_pow_mulVec_of_ergodicCoeff_lt_one` | `ctds:prop:averaging-Markov:scrambling-convergence:limit` | `ControlLib/Contraction/Semicontraction/Averaging.lean:810` | proved |
| — | theorem | `Semicontraction.seminorm_ne_zero_of_kernel_ne_top` | `lem:semicontraction-seminorm-ne-zero-of-kernel-ne-top` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:57` | proved |
| the sentence after equation (11.37) | theorem | `Semicontraction.overlapRate_pos_iff` | `ctds:eq:overlap-rate:pos-iff` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:82` | proved |
| Proposition 11.20(i) | theorem | `Semicontraction.logSeminorm_dist_neg_laplacian` | `ctds:prop:Laplacian-averaging-Markov:rate:dist` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:156` | proved |
| Proposition 11.20(i) | theorem | `Semicontraction.logSeminorm_proj_neg_transpose_laplacian` | `ctds:prop:Laplacian-averaging-Markov:rate:proj` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:292` | proved |
| — | theorem | `Semicontraction.isTrajectoryOn_sub_of_ode_neg_mulVec` | `lem:semicontraction-isTrajectoryOn-sub-of-ode-neg-mulVec` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:314` | proved |
| Proposition 11.20(ii) | theorem | `Semicontraction.laplacian_dist_estimate` | `ctds:prop:Laplacian-averaging-Markov:estimates:dist` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:354` | proved |
| Proposition 11.20(ii) | theorem | `Semicontraction.laplacian_dTV_estimate` | `ctds:prop:Laplacian-averaging-Markov:estimates:tv` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:401` | proved |
| — | theorem | `Semicontraction.sum_mul_sq_le` | `lem:semicontraction-sum-mul-sq-le` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:477` | proved |
| — | theorem | `Semicontraction.exists_mem_spectrum_ne` | `lem:semicontraction-exists-mem-spectrum-ne` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:498` | proved |
| — | theorem | `Semicontraction.dotProduct_one_eq_zero_of_mulVec_eq_smul` | `lem:semicontraction-eigenvector-perp` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:518` | proved |
| — | theorem | `Semicontraction.essSpecRadius_of_isHermitian` | `lem:semicontraction-essSpecRadius-of-isHermitian` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:537` | proved |
| — | theorem | `Semicontraction.essSpecAbscissa_of_isHermitian` | `lem:semicontraction-essSpecAbscissa-of-isHermitian` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:553` | proved |
| — | theorem | `Semicontraction.mem_perp_kernel_disagreement_iff` | `lem:semicontraction-mem-perp-kernel-disagreement-iff` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:574` | proved |
| — | theorem | `Semicontraction.sqrt_consensusProj` | `lem:semicontraction-sqrt-consensusProj` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:586` | proved |
| — | theorem | `Semicontraction.disagreement_eq_psdSeminorm` | `lem:semicontraction-disagreement-eq-psdSeminorm` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:599` | proved |
| — | theorem | `Semicontraction.disagreement_sq` | `lem:semicontraction-disagreement-sq` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:612` | proved |
| — | theorem | `Semicontraction.inducedSeminorm_disagreement_eq` | `lem:semicontraction-inducedSeminorm-disagreement-eq` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:631` | proved |
| — | theorem | `Semicontraction.consensusProj_mul_of_vecMul` | `lem:semicontraction-consensusProj-mul-of-vecMul` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:670` | proved |
| — | theorem | `Semicontraction.consensusProj_mul_of_vecMul_one` | `lem:semicontraction-consensusProj-mul-of-vecMul-one` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:686` | proved |
| — | theorem | `Semicontraction.mul_consensusProj_of_mulVec_one` | `lem:semicontraction-mul-consensusProj-of-mulVec-one` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:701` | proved |
| — | theorem | `Semicontraction.transpose_mul_consensusProj_of_vecMul` | `lem:semicontraction-transpose-mul-consensusProj-of-vecMul` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:716` | proved |
| — | theorem | `Semicontraction.neg_le_smul_consensusProj_iff` | `lem:semicontraction-neg-le-smul-consensusProj-iff` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:733` | proved |
| — | theorem | `Semicontraction.isLeast_neg_le_smul_consensusProj` | `lem:semicontraction-isLeast-neg-le-smul-consensusProj` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:782` | proved |
| — | theorem | `Semicontraction.isLeast_inducedSeminorm_disagreement` | `lem:semicontraction-isLeast-inducedSeminorm-disagreement` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:806` | proved |
| — | theorem | `Semicontraction.isLeast_logSeminorm_disagreement` | `lem:semicontraction-isLeast-logSeminorm-disagreement` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:834` | proved |
| Lemma 11.21(i) | theorem | `Semicontraction.inducedSeminorm_disagreement_eq_opNorm_of_isSymm` | `ctds:lemma:disagreement-seminorms:symmetric:eq-norm` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:867` | proved |
| Lemma 11.21(i) | theorem | `Semicontraction.isLeast_inducedSeminorm_disagreement_of_rowStochastic` | `ctds:lemma:disagreement-seminorms:symmetric:lmi` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:895` | proved |
| Lemma 11.21(i) | theorem | `Semicontraction.inducedSeminorm_disagreement_eq_essSpecRadius_of_isSymm` | `ctds:lemma:disagreement-seminorms:symmetric:eq-ess-radius` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:923` | proved |
| Lemma 11.21(i) | theorem | `Semicontraction.essSpecRadius_lt_one_of_isSymm` | `ctds:lemma:disagreement-seminorms:symmetric:ess-radius-lt-one` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:976` | proved |
| Lemma 11.21(i) | theorem | `Semicontraction.isLeast_logSeminorm_disagreement_of_isSymm` | `ctds:lemma:disagreement-seminorms:symmetric:log-lmi` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:1012` | proved |
| Lemma 11.21(i) | theorem | `Semicontraction.logSeminorm_disagreement_eq_neg_algebraicConnectivity_of_isSymm` | `ctds:lemma:disagreement-seminorms:symmetric:log-eq-alg-conn` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:1056` | proved |
| Lemma 11.21(i) | theorem | `Semicontraction.logSeminorm_disagreement_eq_essSpecAbscissa_of_isSymm` | `ctds:lemma:disagreement-seminorms:symmetric:log-eq-ess-abscissa` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:1087` | proved |
| Lemma 11.21(i) | theorem | `Semicontraction.essSpecAbscissa_neg_lt_zero_of_isSymm` | `ctds:lemma:disagreement-seminorms:symmetric:ess-abscissa-neg` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:1163` | proved |
| Lemma 11.21(ii) | theorem | `Semicontraction.isLeast_inducedSeminorm_disagreement_of_doublyStochastic` | `ctds:lemma:disagreement-seminorms:doubly-stochastic:lmi` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:1280` | proved |
| Lemma 11.21(ii) | theorem | `Semicontraction.inducedSeminorm_disagreement_eq_sqrt_essSpecRadius` | `ctds:lemma:disagreement-seminorms:doubly-stochastic:eq-ess-radius` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:1310` | proved |
| Lemma 11.21(ii) | theorem | `Semicontraction.sqrt_essSpecRadius_transpose_mul_lt_one` | `ctds:lemma:disagreement-seminorms:doubly-stochastic:ess-radius-lt-one` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:1344` | proved |
| Lemma 11.21(ii) | theorem | `Semicontraction.isLeast_logSeminorm_disagreement_of_doublyStochastic` | `ctds:lemma:disagreement-seminorms:doubly-stochastic:log-lmi` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:1371` | proved |
| Lemma 11.21(ii) | theorem | `Semicontraction.logSeminorm_disagreement_eq_neg_algebraicConnectivity_div_two` | `ctds:lemma:disagreement-seminorms:doubly-stochastic:log-eq-alg-conn` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:1399` | proved |
| Lemma 11.21(ii) | theorem | `Semicontraction.algebraicConnectivity_add_transpose_pos` | `ctds:lemma:disagreement-seminorms:doubly-stochastic:alg-conn-pos` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:1446` | proved |
| equations (11.43) and (11.44) | theorem | `Semicontraction.laplacianSetRate_pos` | `ctds:eq:Laplacian-flow-rate:pos` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:1650` | proved |
| equations (11.43) and (11.44) | theorem | `Semicontraction.logSeminorm_neg_le_neg_laplacianSetRate` | `ctds:eq:Laplacian-flow-rate:bound` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:1684` | proved |
| Corollary 11.22(i) | theorem | `Semicontraction.timeVaryingLaplacianFlow_incremental` | `ctds:cor:timevarying-Laplacian-flow:i` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:1764` | proved |
| Corollary 11.22(ii) | theorem | `Semicontraction.timeVaryingLaplacianFlow_consensus` | `ctds:cor:timevarying-Laplacian-flow:ii:bound` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:1808` | proved |
| Corollary 11.22(ii) | theorem | `Semicontraction.timeVaryingLaplacianFlow_sum_eq` | `ctds:cor:timevarying-Laplacian-flow:ii:average` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:1854` | proved |
| — | theorem | `Semicontraction.isOrthSplit_submatrix` | `lem:semicontraction-isOrthSplit-submatrix` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:1881` | proved |
| the paragraph before Corollary 11.23 | theorem | `Semicontraction.essSpecAbscissa_neg_laplacian_lt_zero` | `ctds:cor:affine-Laplacian-flow:ess-abscissa-neg` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:2020` | proved |
| Corollary 11.23 and the | theorem | `Semicontraction.affineLaplacianFlow_semicontracting` | `ctds:cor:affine-Laplacian-flow:semicontracting` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:2057` | proved |
| Corollary 11.23(i) | theorem | `Semicontraction.affineLaplacianFlow_unbounded` | `ctds:cor:affine-Laplacian-flow:unbounded` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:2093` | proved |
| — | theorem | `Semicontraction.exists_lpNorm_two_le_of_dotProduct_eq_zero` | `lem:semicontraction-exists-lpNorm-two-le-of-dotProduct-eq-zero` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:2147` | proved |
| Corollary 11.23(ii) | theorem | `Semicontraction.affineLaplacianFlow_equilibrium` | `ctds:cor:affine-Laplacian-flow:convergence:equilibrium` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:2226` | proved |
| Corollary 11.23(ii) | theorem | `Semicontraction.affineLaplacianFlow_convergence` | `ctds:cor:affine-Laplacian-flow:convergence` | `ControlLib/Contraction/Semicontraction/LaplacianFlows.lean:2265` | proved |
| equation (11.47) | theorem | `Semicontraction.diffusive_modes` | `ctds:eq:diffusive-modes` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:66` | proved |
| — | theorem | `Semicontraction.kronecker_consensusProj_mulVec_apply` | `lem:semicontraction-kronecker-consensusProj-mulVec-apply` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:101` | proved |
| — | theorem | `Semicontraction.wDisagreement_apply` | `lem:semicontraction-wDisagreement-apply` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:120` | proved |
| — | theorem | `Semicontraction.wDisagreement_sq` | `lem:semicontraction-wDisagreement-sq` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:133` | proved |
| — | theorem | `Semicontraction.node_diffusiveJac_mulVec` | `lem:semicontraction-node-diffusiveJac-mulVec` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:150` | proved |
| — | theorem | `Semicontraction.kronecker_consensusProj_dotProduct` | `lem:semicontraction-kronecker-consensusProj-dotProduct` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:172` | proved |
| — | theorem | `Semicontraction.diffusiveJac_dotProduct_le` | `lem:semicontraction-diffusiveJac-dotProduct-le` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:206` | proved |
| — | theorem | `Semicontraction.sum_node_eq_zero_of_mem_perp` | `lem:semicontraction-sum-node-eq-zero-of-mem-perp` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:250` | proved |
| — | theorem | `Semicontraction.wDisagreement_ne_zero` | `lem:semicontraction-wDisagreement-ne-zero` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:279` | proved |
| Theorem 11.24(i) | theorem | `Semicontraction.diffusive_semicontracting` | `ctds:thm:diffusive:semicontracting` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:338` | proved |
| — | theorem | `Semicontraction.dotProduct_eq_sum_node` | `lem:semicontraction-dotProduct-eq-sum-node` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:420` | proved |
| — | theorem | `Semicontraction.node_kronecker_consensusProj_mulVec` | `lem:semicontraction-node-kronecker-consensusProj-mulVec` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:433` | proved |
| — | theorem | `Semicontraction.diffusiveField_eq` | `lem:semicontraction-diffusiveField-eq` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:450` | proved |
| — | theorem | `Semicontraction.node_diffusiveField` | `lem:semicontraction-node-diffusiveField` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:469` | proved |
| — | theorem | `Semicontraction.diffusiveField_pairing_le` | `lem:semicontraction-diffusiveField-pairing-le` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:501` | proved |
| equation (11.55) | theorem | `Semicontraction.diffusive_diniDerivRight_le` | `ctds:eq:diffusive-inequality` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:654` | proved |
| Theorem 11.24(ii) | theorem | `Semicontraction.diffusive_practicalSync` | `ctds:thm:diffusive:synchronization` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:746` | proved |
| — | theorem | `Semicontraction.hasJacobianAt_diffusiveField` | `lem:semicontraction-hasJacobianAt-diffusiveField` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:815` | proved |
| — | theorem | `Semicontraction.continuous_diffusiveJac` | `lem:semicontraction-continuous-diffusiveJac` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:850` | proved |
| — | theorem | `Semicontraction.mem_kernel_wDisagreement_iff` | `lem:semicontraction-mem-kernel-wDisagreement-iff` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:876` | proved |
| Theorem 11.24(iii) | theorem | `Semicontraction.diffusive_identical_invariant` | `ctds:thm:diffusive:kernel:invariant` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:919` | proved |
| Theorem 11.24(iii) | theorem | `Semicontraction.diffusive_identical_bound` | `ctds:thm:diffusive:kernel:bound` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:956` | proved |
| — | theorem | `Semicontraction.oneSidedLipschitz_diffusiveField_le` | `lem:semicontraction-oneSidedLipschitz-diffusiveField-le` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:1008` | proved |
| — | theorem | `Semicontraction.continuous_diffusiveField` | `lem:semicontraction-continuous-diffusiveField` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:1091` | proved |
| Theorem 11.24 | theorem | `Semicontraction.diffusive_forwardComplete` | `ctds:thm:diffusive:forward-complete` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:1127` | proved |
| — | theorem | `Semicontraction.diffusive_exists_isTrajectoryOn_Ici` | `lem:semicontraction-diffusive-exists-isTrajectoryOn-Ici` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:1161` | proved |
| — | theorem | `Semicontraction.diffusive_diniDerivRight_le_Ici` | `lem:semicontraction-diffusive-diniDerivRight-le-Ici` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:1189` | proved |
| — | theorem | `Semicontraction.diffusive_practicalSync_Ici` | `lem:semicontraction-diffusive-practicalSync-Ici` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:1222` | proved |
| — | theorem | `Semicontraction.diffusive_identical_bound_Ici` | `lem:semicontraction-diffusive-identical-bound-Ici` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:1253` | proved |
| — | theorem | `Semicontraction.diffusive_eqOn_Ici` | `lem:semicontraction-diffusive-eqOn-Ici` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:1289` | proved |
| — | theorem | `Semicontraction.sum_node_diffusiveField` | `lem:semicontraction-sum-node-diffusiveField` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:1316` | proved |
| — | theorem | `Semicontraction.weighted_node_sub_avg_le` | `lem:semicontraction-weighted-node-sub-avg-le` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:1334` | proved |
| — | theorem | `Semicontraction.sum_weighted_node_sub_avg_le` | `lem:semicontraction-sum-weighted-node-sub-avg-le` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:1356` | proved |
| Theorem 11.24(iv) | theorem | `Semicontraction.diffusive_blended` | `ctds:thm:diffusive:blended` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:1406` | proved |
| Remark 11.25(iii) and the paragraph after equation (11.49) | theorem | `Semicontraction.linearThreshold` | `ctds:thm:diffusive:linear-threshold` | `ControlLib/Contraction/Semicontraction/Diffusive.lean:1653` | proved |
| — | theorem | `Semicontraction.orthSplit_transpose_mulVec_eq_zero_iff` | `lem:semicontraction-orthSplit-transpose-mulVec-eq-zero-iff` | `ControlLib/Contraction/Semicontraction/ModalDisagreement.lean:54` | proved |
| the sentence after equation (11.48) | theorem | `Semicontraction.mem_kernel_modalDisagreement_iff` | `ctds:eq:modal-disagreement:kernel` | `ControlLib/Contraction/Semicontraction/ModalDisagreement.lean:95` | proved |
| — | theorem | `Semicontraction.algebraicConnectivity_le_of_orthSplit` | `lem:semicontraction-algebraicConnectivity-le-of-orthSplit` | `ControlLib/Contraction/Semicontraction/ModalDisagreement.lean:149` | proved |
| equation (11.49) | theorem | `Semicontraction.diffusive_linear_sync_bound` | `ctds:eq:linear-sync-bound` | `ControlLib/Contraction/Semicontraction/ModalDisagreement.lean:217` | proved |
| Lemma 11.26 | theorem | `Semicontraction.pseudocontraction` | `ctds:lemma:equilibrium-contraction:bound` | `ControlLib/Contraction/Semicontraction/VirtualSystems.lean:56` | proved |
| the second paragraph after Lemma 11.26 | theorem | `Semicontraction.eq_avgJacobian_mulVec_sub` | `ctds:lemma:equilibrium-contraction:average-jacobian:factorization` | `ControlLib/Contraction/Semicontraction/VirtualSystems.lean:103` | proved |
| the second paragraph after Lemma 11.26 | theorem | `Semicontraction.logNorm_avgJacobian_le` | `ctds:lemma:equilibrium-contraction:average-jacobian:log-norm` | `ControlLib/Contraction/Semicontraction/VirtualSystems.lean:151` | proved |
| Lemma 11.27 | theorem | `Semicontraction.observer_design` | `ctds:lemma:observer-design` | `ControlLib/Contraction/Semicontraction/VirtualSystems.lean:236` | proved |
| Theorem 11.28 | theorem | `Semicontraction.sync_allToAll` | `ctds:thm:sync-all-to-all` | `ControlLib/Contraction/Semicontraction/VirtualSystems.lean:298` | proved |

## Single characterizations kept as one statement

Each of these statements contains a conjunction that defines one object or one set, so it stays
one declaration (for the PR description).  All are `ctds:` statements except
`diffusive_exists_isTrajectoryOn_Ici`.

| Lean name | Reason |
|---|---|
| `Matrix.isLaplacian_iff` | one `↔`: a Laplacian is characterized by its entries |
| `Matrix.isLeast_algebraicConnectivity` | `IsLeast`. The `∧` is inside the set (unit vectors in `𝟙ᗮ`) |
| `Matrix.IsLaplacian.existsUnique_left_null_vector` | `∃! w`, the `∧` defines the normalized left null vector |
| `ergodicCoeff_lt_one_iff_scrambling` | one `↔`. The `∧` inside `∃ k` defines scrambling |
| `existsUnique_stationary_of_ergodicCoeff_lt_one` | `∃! v`, the `∧` defines a stationary distribution |
| `dualSeminorm_isGreatest` | `IsGreatest`. The `∧` is inside the set |
| `inducedSeminorm_eq_sSup_le_one` | the `∧` is inside the set |
| `overlapRate_pos_iff` | one `↔`. The `∧` is inside `∃ k ∉ {i, j}` |
| `isLeast_inducedSeminorm_disagreement_of_rowStochastic`, `…_of_doublyStochastic` | `IsLeast`. The `∧` is inside the set `{b | 0 ≤ b ∧ LMI}` |
| `isLeast_inducedSeminorm_psdSeminorm`, `…_of_invariant` | the same |
| `psdSeminorm_nearlyOptimal_inducedSeminorm`, `…_logSeminorm` | `∃ P`, the weight `IsPsdWithKernel K P` and its upper bound (split 2026-12-11: positivity and kernel form `IsPsdWithKernel`, the lower bound is Lemma 11.8 (ii)) |
| `affineLaplacianFlow_semicontracting` | `∃ P`, the weight `IsPsdWithKernel (span {𝟙ₙ}) P` and its bound (split 2026-12-11 as above) |
| `maxminSeminorm`, `seminorm_of_perpNorm` | `∃ s`, the kernel statement is about the constructed seminorm |
| `diffusive_exists_isTrajectoryOn_Ici` | `∃ X`, the `∧` defines a trajectory through `X₀`, the form of `IsForwardCompleteOn.exists_isTrajectoryOn` on `main` |

## Departures from the book

The Lean statements drop hypotheses that the proofs do not use.  The docstrings state the Lean
results only. The comparison with the book is here.

| Book item | Lean declarations | Lean statement holds without, or differs by |
|---|---|---|
| Lemma 11.5 (IS1)–(IS7), (LS5) | `inducedSeminorm_smul`, `inducedSeminorm_add_le`, `inducedSeminorm_mul_le`, `le_inducedSeminorm_of_invariant`, `inducedSeminorm_mul_le_of_transpose`, `inducedSeminorm_proj`, `logSeminorm_proj` | `p ≠ 0` |
| Lemma 11.5 (LS3) | `abs_logSeminorm_sub_le` | two-sided bound `|μ(A) − μ(B)| ≤ ‖A − B‖` (the book states one side) |
| equations (11.10)–(11.11), Lemma 11.6 (i) | `linear_dt_bound`, `inducedSeminorm_eq_of_orthSplit`, `logSeminorm_eq_of_orthSplit` | `p ≠ 0` |
| Lemma 11.6 (iii) | `inducedSeminorm_projection` | `K ≠ ℝⁿ` |
| Lemma 11.8 (ii) | `realSpectralRadius_le_inducedSeminorm`, `spectralAbscissa_le_logSeminorm` | `p ≠ 0` and the invariance of `ker p` |
| Lemma 11.9 (i)–(ii), seminorm parts | `isLeast_inducedSeminorm_psdSeminorm`, `…_of_invariant` | `K ≠ ℝⁿ` |
| Lemma 11.9 (iii) | `psdSeminorm_nearlyOptimal_inducedSeminorm`, `…_logSeminorm` | the invariance `A K ⊆ K`. The Lean statements give the upper bound only. The lower bound holds for every weight with kernel `K` and is Lemma 11.8 (ii) (`realSpectralRadius_le_inducedSeminorm`, `spectralAbscissa_le_logSeminorm`) |
| Theorem 11.12 (i) | `perpContraction_contracting` | the vector field (any matrix-valued `J`) and `p ≠ 0` |
| Theorem 11.12 (ii), Theorem 11.14 | `perpContraction_trajectories`, `partialContraction` | continuity of the Jacobian |
| Definition 11.16 | `kernel_distSeminorm` | the projection `Π` |
| Lemma 11.17 (i)–(ii), Theorem 11.18 | `dualSeminorm_distSeminorm`, `dualSeminorm_projSeminorm`, `abs_dotProduct_perpProj_le`, `isGreatest_dotProduct_perpProj`, `inducedSeminorm_distSeminorm_eq`, `logSeminorm_distSeminorm_eq` | `K ≠ ℝⁿ` |
| Proposition 11.19 (iv), estimates | `dTV_transpose_pow_mulVec_le_of_stationary`, `distSeminorm_pow_mulVec_le` | `τ₁(A) < 1` |
| Lemma 11.21 (i), LMI part | `isLeast_inducedSeminorm_disagreement_of_rowStochastic` | symmetry (row-stochastic suffices) |
| Corollary 11.22 | `timeVaryingLaplacianFlow_incremental`, `…_consensus`, `…_sum_eq` | continuity of `L(·)` and `u`. The average part needs only `𝟙ᵀL(t) = 0` |
| Corollary 11.23 (i) | `affineLaplacianFlow_unbounded` | the Laplacian structure of `L`. It needs only `vᵀL = 0`, `vᵀu ≠ 0` |
| Corollary 11.23, equilibrium | `affineLaplacianFlow_equilibrium` | `n ≥ 2`, any initial state |
| Theorem 11.24 (i)–(iv) | `diffusive_semicontracting`, `diffusive_practicalSync`, `diffusive_identical_invariant`, `diffusive_identical_bound`, `diffusive_blended` | nonnegative symmetric weights, `c > 0`, continuity of the fields and of the Jacobians |
| Theorem 11.24, forward completeness | `diffusive_forwardComplete`, `diffusive_exists_isTrajectoryOn_Ici` | `n ≥ 2`, `d ≥ 1`, nonnegative symmetric weights, `c > 0`, continuity of the Jacobians.  It keeps the book's continuity of the fields `(t, x) ↦ F_i(t, x)` |
| Theorem 11.24 (ii)–(iii), the bounds for all `t ≥ 0` | `diffusive_diniDerivRight_le_Ici`, `diffusive_practicalSync_Ici`, `diffusive_identical_bound_Ici` | the hypotheses that their statements on `[0, T]` drop.  They hold along a trajectory on `[0, ∞)`, which exists from every state by `diffusive_exists_isTrajectoryOn_Ici` |
| Theorem 11.24 (ii), equation (11.55) | `diffusive_diniDerivRight_le` | nonnegative symmetric weights, `c > 0`, the bound `h ≤ h_max`, continuity of the Jacobians.  It keeps the book's continuity of the fields `(t, x) ↦ F_i(t, x)`, and holds on `[0, T)` for a trajectory on `[0, T]` |
| Equation (11.12) | `linear_ct_diniDerivRight_le` | the same hypotheses as (11.13). It holds on `[0, T)` for a trajectory on `[0, T]` |
| Table 11.1 | `projSeminorm_consensusProj_one`, `_two`, `_top`, `distSeminorm_consensusSpace_one`, `_two`, `_top` | `n ≥ 2` (the `p = ∞` distance entry needs `n ≥ 1`). The median is the predicate `IsMedian` |
| equation (11.7) | `psdSeminorm_mulVec_sq` | the orthonormal split and the kernel of `P` (the identity holds for every `Vq`) |
| equation (11.48) | `modalDisagreement`, `mem_kernel_modalDisagreement_iff` | the eigenvector property of the modes and the invertibility of `Q` in the definition. The kernel needs only an orthonormal split `[Vp Vq]` with `image Vp = span {𝟙}` (so `v₁ = ±𝟙/√n`) and `Q` invertible |
| equation (11.49) | `diffusive_linear_sync_bound` | nonnegative weights, connectivity, the ordering of the eigenvalues and `d ≥ 1`. It holds on `[0, T]` for a trajectory on `[0, T]` |
| Lemma 11.26 | `pseudocontraction`, `logNorm_avgJacobian_le` | continuity of `A`. The log-norm bound needs only a continuous `J`, no vector field |
| Lemma 11.27, Theorem 11.28 | `observer_design`, `sync_allToAll` | continuity of the Jacobians |

Some of these generalizations are candidates for a later edition of the book. The Lean statements
will follow it if needed.

## General lemmas moved to `main` files (PR #60)

The general lemmas of the Chapter 11 modules are moved, unchanged in statement, into the `main`
files of their notions (2026-12-11, PR #60).  The Chapter 11 modules import those files and
need that PR first.  It was built with and without the Chapter 11 modules (`lake build --wfail`, `mk_all --check`, `check_rules.py`,
`check_blueprint_labels.py`, `runLinter`, standard axioms only).

| Old name (file) | New name | New label | Target file |
|---|---|---|---|
| `Semicontraction.hasJacobianAt_mulVec_add` (LaplacianFlows) | `hasJacobianAt_mulVec_add` | `lem:hasJacobianAt-mulVec-add` | `Analysis/Jacobian.lean` |
| `HasJacobianAt.sum` (Diffusive) | unchanged | `lem:hasJacobianAt-sum` | `Analysis/Jacobian.lean` |
| `HasJacobianAt.const_smul` (Diffusive) | unchanged | `lem:hasJacobianAt-const-smul` | `Analysis/Jacobian.lean` |
| `Semicontraction.derivWithin_abs_one_add_mul` (InducedSeminorm) | `derivWithin_abs_one_add_mul` | `lem:derivWithin-abs-one-add-mul` | `Analysis/Norm.lean` (section on right derivatives) |
| `Semicontraction.kronecker_mulVec_apply` (Diffusive) | `Matrix.kronecker_mulVec_apply` | `lem:kronecker-mulVec-apply` | new `MatrixAlgebra/Kronecker.lean` |
| `Semicontraction.kronecker_one_left_mulVec_apply` (Diffusive) | `Matrix.kronecker_one_left_mulVec_apply` | `lem:kronecker-one-left-mulVec-apply` | new `MatrixAlgebra/Kronecker.lean` |
| `Semicontraction.kronecker_one_right_mulVec_apply` (Diffusive) | `Matrix.kronecker_one_right_mulVec_apply` | `lem:kronecker-one-right-mulVec-apply` | new `MatrixAlgebra/Kronecker.lean` |
| `Semicontraction.eigenvalues_ne_of_dotProduct_ne_zero` (LaplacianFlows) | `Matrix.IsHermitian.eigenvalues_ne_of_dotProduct_ne_zero` | `lem:isHermitian-eigenvalues-ne-of-dotProduct-ne-zero` | `MatrixAlgebra/HermitianEigen.lean` |
| `Semicontraction.ofReal_mem_spectrum_complexify_iff` (LaplacianFlows) | `Matrix.ofReal_mem_spectrum_complexify_iff` | `lem:ofReal-mem-spectrum-complexify-iff` | `MatrixAlgebra/Spectrum.lean` |
| `Semicontraction.spectrum_complexify_of_isHermitian` (LaplacianFlows) | `Matrix.spectrum_complexify_of_isHermitian` | `lem:spectrum-complexify-of-isHermitian` | `MatrixAlgebra/Spectrum.lean` |
| `Semicontraction.realSpectralRadius_eq_one_of_mem_rowStochastic` (LaplacianFlows) | `Matrix.realSpectralRadius_eq_one_of_mem_rowStochastic` | `lem:realSpectralRadius-eq-one-of-mem-rowStochastic` | `MatrixAlgebra/PerronFrobenius.lean` |
| `Semicontraction.abs_lt_one_of_mem_rowStochastic_of_isPrimitive` (LaplacianFlows) | `Matrix.abs_lt_one_of_mem_rowStochastic_of_isPrimitive` | `lem:abs-lt-one-of-mem-rowStochastic-of-isPrimitive` | `MatrixAlgebra/PerronFrobenius.lean` |
| `Semicontraction.isIrreducible_transpose_mul` (LaplacianFlows) | `Matrix.isIrreducible_transpose_mul` | `lem:isIrreducible-transpose-mul` | `MatrixAlgebra/PerronFrobenius.lean` |
| `Semicontraction.mul_pseudoinverse_eq_one_of_rank_eq_card_rows` (LinearBounds) | `Matrix.mul_pseudoinverse_eq_one_of_rank_eq_card_rows` | `lem:mul-pseudoinverse-eq-one-of-rank-eq-card-rows` | `MatrixAlgebra/Pseudoinverse.lean` |
| `Semicontraction.continuous_exp_mul_add_integral` (LinearBounds) | `continuous_exp_mul_add_integral` | `lem:continuous-exp-mul-add-integral` | `ODEs/ComparisonLemma.lean` |
| `Semicontraction.le_exp_mul_add_integral_of_diniDerivRight_le` (LinearBounds) | `le_exp_mul_add_integral_of_diniDerivRight_le` | `lem:le-exp-mul-add-integral-of-diniDerivRight-le` | `ODEs/ComparisonLemma.lean` |
| `ContinuousSystem.IsTrajectoryOn.map_sub_eq_integral` (LaplacianFlows) | unchanged | `lem:continuousSystem-isTrajectoryOn-map-sub-eq-integral` | `Systems/Continuous.lean` |
| `ContinuousSystem.IsTrajectoryOn.map_eq_of_map_vectorField_eq_zero` (LaplacianFlows) | unchanged | `lem:continuousSystem-isTrajectoryOn-map-eq-of-map-vectorField-eq-zero` | `Systems/Continuous.lean` |
| `ContinuousSystem.IsTrajectoryOn.hasDerivWithinAt_mulVec_add` (LinearBounds) | unchanged | `lem:continuousSystem-isTrajectoryOn-hasDerivWithinAt-mulVec-add` | `Systems/Continuous.lean` |
| `Semicontraction.lpNorm_top_le` (Duality) | `VectorNorm.lpNorm_top_le` | `lem:vectorNorm-lpNorm-top-le` | `Contraction/Norms/Defs.lean` |
| `Semicontraction.lpNorm_two_sq_eq_dotProduct_self` (Diffusive) | `VectorNorm.lpNorm_two_sq_eq_dotProduct_self` | `lem:vectorNorm-lpNorm-two-sq-eq-dotProduct-self` | `Contraction/Norms/Defs.lean` |
| `Semicontraction.abs_dotProduct_le_lpNorm_mul` (Duality) | `VectorNorm.abs_dotProduct_le_lpNorm_mul` | `lem:vectorNorm-abs-dotProduct-le-lpNorm-mul` | `Contraction/Norms/WeightedNorm.lean` (see below) |
| `Semicontraction.exists_dotProduct_eq_lpNorm` (Duality) | `VectorNorm.exists_dotProduct_eq_lpNorm` | `lem:vectorNorm-exists-dotProduct-eq-lpNorm` | `Contraction/Norms/WeightedNorm.lean` (see below) |
| `Semicontraction.dotProduct_sub_le_of_logNorm_weighted_le` (Diffusive) | `VectorNorm.dotProduct_sub_le_of_logNorm_weighted_le` | `lem:vectorNorm-dotProduct-sub-le-of-logNorm-weighted-le` | `Contraction/Norms/OneSidedLipschitz.lean` |
| `ContinuousSystem.IsTrajectoryOn.eqOn_Ici_of_vectorNorm_oneSidedLipschitz_le` (Diffusive) | unchanged | `lem:continuousSystem-isTrajectoryOn-eqOn-Ici-of-vectorNorm-oneSidedLipschitz-le` | `Contraction/Systems/ContractionBound.lean` |
| `ContinuousSystem.isForwardCompleteOn_univ_of_vectorNorm_oneSidedLipschitz_le` (Diffusive) | unchanged | `lem:continuousSystem-isForwardCompleteOn-univ-of-vectorNorm-oneSidedLipschitz-le` | `Contraction/Systems/ContractionBound.lean` |

The Hölder pair goes to `WeightedNorm.lean`, not `Defs.lean`: the docstring of `Defs.lean` keeps
the definitions there and the results in the other files, and the ℓᵖ comparisons sit in the
section "Comparing the ℓᵖ norms" of `WeightedNorm.lean`.

Not moved:

- `dotProduct_eq_sum_node` (Diffusive) stays: it is about `node`, defined in `Semicontraction/Defs.lean`.
- `ode f` (`Defs.lean`) stays: it is `ContinuousSystem.autonomous f (fun _ _ ↦ ())`, a candidate
  for `Systems/Continuous.lean` only.  `node X i` is `Function.curry X i`, kept as the book's
  notation for the state of node `i`.
- The private one-way copies of `ofReal_mem_spectrum_complexify_iff` in
  `MatrixAlgebra/PerronFrobenius.lean` and `NormDesign/NormalForms.lean` are left as they are on
  `main`.  Replacing them with the public lemma is a follow-up.

Still open: the four exponential lemmas of `MatrixAlgebra/Laplacian.lean`
(`exp_apply_eq_exp_add_smul_one`, `pow_apply_div_le_exp_apply`, `hasDerivAt_exp_smul_mulVec`,
`vecMul_exp_neg_eq`) went out with the Laplacian PR (AnandGokhale/ControlLib#56), whose
description asks whether they should move to `MatrixAlgebra/Exponential.lean`.  Within the new
files, several lemmas sit downstream of their notion (the `consensusProj` identities in
`LaplacianFlows.lean` belong in `Laplacian.lean`, and the `IsPerpProj` and `IsOrthSplit` facts in
`Seminorms.lean`).  PR #56 is merged, so these moves can follow in a later PR.

## Forward completeness in Theorem 11.24 (done 2026-12-11)

The five steps of the plan are done in `Diffusive.lean`.

| Step | Lean | Note |
|---|---|---|
| 1. Forward completeness in coordinates | `ContinuousSystem.isForwardCompleteOn_univ_of_vectorNorm_oneSidedLipschitz_le` | reads the system on `ℝⁿ` carrying `N` and applies `isForwardCompleteOn_univ_of_oneSidedLipschitz_le` of `main`.  Moved to `Contraction/Systems/ContractionBound.lean` (table above) |
| 2. One-sided Lipschitz bound of the network field | `oneSidedLipschitz_diffusiveField_le` | `osL ≤ β + Σᵢⱼ abs(ℓᵢⱼ)` in `‖(I_n ⊗ Q) ·‖₂` from `μ_{2,Q}(Jᵢ) ≤ β`.  The coupling term is bounded with `2 abs(wᵢᵀ wⱼ) ≤ ‖wᵢ‖² + ‖wⱼ‖²` instead of `L ⪰ 0`, so it holds for any weights |
| 3. Continuity of the network field | `continuous_diffusiveField` | from the continuity of each `(t, x) ↦ F_i(t, x)` |
| 4. The book item | `diffusive_forwardComplete` (`ctds:thm:diffusive:forward-complete`) | steps 1–3 with the constant bound `λ₂(L) − c + Σᵢⱼ abs(ℓᵢⱼ)` |
| 5. Statements for all `t ≥ 0` | `diffusive_exists_isTrajectoryOn_Ici`, `diffusive_diniDerivRight_le_Ici`, `diffusive_practicalSync_Ici`, `diffusive_identical_bound_Ici` | foundations, from step 4 and the statements on `[0, T]` |
| Uniqueness on `[t₀, ∞)` | `ContinuousSystem.IsTrajectoryOn.eqOn_Ici_of_vectorNorm_oneSidedLipschitz_le`, `diffusive_eqOn_Ici` | the twin of step 1 with `IsTrajectoryOn.eqOn_Ici_of_oneSidedLipschitz_le` of `main`, applied with step 2.  Foundations: Theorem 11.24 does not state uniqueness.  `diffusive_eqOn_Ici` needs neither the continuity of the fields nor `n ≥ 2` nor `d ≥ 1` |

## Overlaps with the rest of the library

| Overlap | Status |
|---|---|
| `perp K` and `Submodule.orthogonalBilin` for the dot product, and `perp_perp` and `Submodule.orthogonal_orthogonal` | separate definition on `ι → ℝ`. A bridge is optional |
| `consensusSpace ι` and `ℝ ∙ 1` | definitional. A `simp` lemma is optional |
| `seminorm_abs_sub_le_add`, `…_sub` and `abs_sub_map_le_sub`, and `eq_zero_of_mem_perp_kernel` and `eq_zero_of_mem_of_mem_perp` | kept as book items |
| `IsLaplacian`, `laplacianOf` and `SimpleGraph.lapMatrix` | bridged by `laplacianOf_adjMatrix` |
| `MatrixAlgebra/PerronFrobenius.lean` | used for Lemma 11.21 (simple, strictly dominant eigenvalue) |

- `dualSeminorm` (equation (11.29), `Defs.lean`) is the dual of a seminorm, taken over the
  perpendicular complement of its kernel. `main` now has the dual norm `VectorNorm.dual`
  (`Contraction/Norms/Dual.lean`). For a norm the two agree. A lemma relating them is not yet
  stated.
