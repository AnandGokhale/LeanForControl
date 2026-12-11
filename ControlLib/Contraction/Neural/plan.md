# Plan: recurrent neural networks

Contractivity of Hopfield, firing-rate, sparse reconstruction and echo state networks, following
F. Bullo, *Contraction Theory for Dynamical Systems* (ed. 2), Chapter 10, with the activation
functions in `Analysis/SpecialFunctions/Activation.lean`.  The book ↔ Lean labels are the `ctds:`
blueprint labels.

| File | Content | Book |
|---|---|---|
| `Analysis/SpecialFunctions/Activation.lean` | slope-restricted maps (moved from `Lure/Defs.lean`), their secant, Lipschitz and derivative characterizations, the catalogue (ReLU, unit saturation, `tanh`, sigmoid, leaky and shifted ReLU, soft thresholding), elementwise maps, activation functions as proximal operators | Section 10.1, Definition 10.1, Example 10.2, Figure 10.1, Exercise E10.1, Exercise E9.1 (i) |
| `Contraction/Norms/Dual.lean` | the dual norm of a norm on `ι → ℝ` | used in Theorem 10.13 (iv), Exercise E10.4 |
| `NeuralNetworks/Models.lean` | the network models, with no contraction notion: the four Hopfield and firing-rate models, further models of the exercises (Persidskii, nonlinear dissipation, synaptic activations, multi-agent decision), the quadratic firing-rate cost, sparse reconstruction networks (variants, feasible sets, activations, correlation, cost, vector field, equicorrelation set), echo state networks, reservoir solutions, echoes, echo state property, fading memory, echo map operator, deep reservoirs | equations (10.1)–(10.4), (10.19)–(10.26), Exercises |
| `NeuralNetworks/Basic.lean` | contraction-free facts on the models: forward Euler steps of the continuous-time models, secant slopes, derivative, Lipschitz constant, smoothness and analyticity of elementwise maps, continuity of the fields, equilibria at the origin, rewritings of the decision and Persidskii models, the sparse field coordinatewise, the linearization of the `tanh` echo state network | used throughout |
| `Defs.lean` | contraction notions: vertex matrices, mixed-slope matrix, nonnegative majorant, worst-case set, the eight certificates, shifted square-root weight, direct parametrization, local rate and radius of a sparse reconstruction network | equations (10.5), (10.11)–(10.18), (10.21), Theorem 10.20, Exercises |
| `Vertices.lean` | exact vertex criteria, monotonic norms, firing-rate networks as proximal gradient dynamics | Corollary 10.4, Remark 10.5, Exercises E10.1 (iii), E10.2 |
| `NonEuclidean.lean` | weighted `ℓ₁`/`ℓ∞` bounds, optimal weights, Metzler-majorant contractivity | Theorem 10.6, Remark 10.7, Corollary 10.8, Remark 10.9, Exercises E10.3–E10.7 |
| `Certificates.lean` | mixed slopes, the eight certificates and their relations | Remark 10.11, Theorems 10.12, 10.13, Exercises E10.8–E10.14 |
| `Sparse.lean` | sparse reconstruction networks | Theorem 10.14, Remark 10.15, Exercises E10.16, E10.17 |
| `Reservoirs.lean` | contracting reservoirs, echo state networks, design conditions, direct parametrization, deep reservoirs, generalized synchronization | Theorem 10.17, Corollary 10.18, Remark 10.19, Theorem 10.20, Exercises E10.18–E10.20 |

Examples 10.3 and 10.10 are in `Examples/Neural.lean`.

Directory layout: the network models and their contraction-free facts are in the directory
`ControlLib/NeuralNetworks/` (modules `ControlLib.NeuralNetworks.Models` and
`ControlLib.NeuralNetworks.Basic`, namespace `Neural`); the contraction analysis is in
`ControlLib/Contraction/Neural/`, whose `Defs.lean` imports the models.  The file paths in the
table are relative to `ControlLib/`; the bare names are in `Contraction/Neural/`.

Steps 1 (definitions and statements) and 2 (proofs) are done, except for the seven statements
listed under "Remaining sorries".

Book labels added after Step 1: Definition 10.1 (`def:activation-classes`) and Example 10.2
(`exa:activation-functions`) are labelled in the book, so their items are the `ctds:` nodes
`ctds:fact:activation-classes:{Lipschitz,slope}` and
`ctds:fact:activation-functions:{slope:tanh,slope:relu,slope:relu-eq-saturation,slope:saturation,
sigmoid,sigmoid:zero-one,leaky:Lipschitz,leaky:not-monotone}` (formerly `lem:` nodes);
Definition 10.16 (`def:echo-state-property`) gives `ctds:def:echo-state-property` and
`ctds:def:echo-state-property:echo`; Remark 10.15 is `rem:neural-sparse-rank`.  The two new
items at the start of the chapter shifted every later theorem-like number by two.

## Declarations

This table is generated from the code and lists every blueprint declaration of the chapter (525,
7 of them with `sorry`) with its file and line; the Perron–Frobenius rows are the four lemmas
added to `MatrixAlgebra/PerronFrobenius.lean` for this chapter.

| Book item | Kind | Lean name | Blueprint label | File | Status |
|---|---|---|---|---|---|
| Section 9.2 | definition | `SlopeRestricted` | `ctds:eq:Corless-slope-restricted:increment` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:71` | — |
| — | theorem | `SlopeRestricted.le` | `lem:slopeRestricted-le` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:84` | proved |
| — | theorem | `slopeRestricted_const_mul` | `lem:slopeRestricted-const-mul` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:99` | proved |
| — | theorem | `slopeRestricted_iff_of_lt` | `lem:slopeRestricted-iff-of-lt` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:121` | proved |
| — | theorem | `slopeRestricted_iff_secant` | `lem:slopeRestricted-iff-secant` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:158` | proved |
| — | theorem | `SlopeRestricted.exists_increment_eq_mul` | `lem:slopeRestricted-exists-increment-eq-mul` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:194` | proved |
| — | theorem | `SlopeRestricted.mono` | `lem:slopeRestricted-mono` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:211` | proved |
| — | theorem | `SlopeRestricted.comp_add_const` | `lem:slopeRestricted-comp-add-const` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:225` | proved |
| — | theorem | `SlopeRestricted.lipschitzWith` | `lem:slopeRestricted-lipschitzWith` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:241` | proved |
| Definition 10.1 (i) | theorem | `slopeRestricted_neg_one_one_iff` | `ctds:fact:activation-classes:Lipschitz` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:279` | proved |
| Definition 10.1 (ii) | theorem | `slopeRestricted_zero_one_iff` | `ctds:fact:activation-classes:slope` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:306` | proved |
| Exercise E9.1 (i) | theorem | `slopeRestricted_iff_deriv` | `ctds:ex:slope-restricted-IMM:slope-bound` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:340` | proved |
| Exercise E9.1 (i) | theorem | `slopeRestricted_iff_ae_deriv` | `ctds:ex:slope-restricted-IMM:slope-bound:ae` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:383` | proved |
| — | definition | `relu` | `def:relu` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:421` | — |
| Example 10.2 (i) | theorem | `relu_eq_saturation` | `ctds:fact:activation-functions:slope:relu-eq-saturation` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:436` | proved |
| — | definition | `unitSaturation` | `def:unitSaturation` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:447` | — |
| — | definition | `leakyReLU` | `def:leakyReLU` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:457` | — |
| — | definition | `shiftedReLU` | `def:shiftedReLU` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:464` | — |
| — | theorem | `slopeRestricted_leakyReLU` | `lem:slopeRestricted-leakyReLU` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:475` | proved |
| — | theorem | `relu_eq_leakyReLU_zero` | `lem:relu-eq-leakyReLU-zero` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:494` | proved |
| Example 10.2 (i) | theorem | `slopeRestricted_relu` | `ctds:fact:activation-functions:slope:relu` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:510` | proved |
| — | theorem | `slopeRestricted_zero_one_leakyReLU` | `lem:slopeRestricted-zero-one-leakyReLU` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:529` | proved |
| Example 10.2 (iii) | theorem | `lipschitzWith_leakyReLU_neg` | `ctds:fact:activation-functions:leaky:Lipschitz` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:555` | proved |
| Example 10.2 (iii) | theorem | `not_monotone_leakyReLU_neg` | `ctds:fact:activation-functions:leaky:not-monotone` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:573` | proved |
| — | theorem | `slopeRestricted_shiftedReLU` | `lem:slopeRestricted-shiftedReLU` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:590` | proved |
| Example 10.2 (i) | theorem | `slopeRestricted_saturation` | `ctds:fact:activation-functions:slope:saturation` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:614` | proved |
| — | theorem | `slopeRestricted_unitSaturation` | `lem:slopeRestricted-unitSaturation` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:639` | proved |
| Example 10.2 (i) | theorem | `slopeRestricted_tanh` | `ctds:fact:activation-functions:slope:tanh` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:665` | proved |
| — | theorem | `Real.one_sub_tanh_sq_pos` | `lem:real-one-sub-tanh-sq-pos` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:675` | proved |
| — | theorem | `Real.one_sub_tanh_sq_le_one` | `lem:real-one-sub-tanh-sq-le-one` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:688` | proved |
| — | theorem | `Real.sigmoid_mul_one_sub_le` | `lem:real-sigmoid-mul-one-sub-le` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:698` | proved |
| Example 10.2 (ii) | theorem | `slopeRestricted_sigmoid` | `ctds:fact:activation-functions:sigmoid` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:715` | proved |
| Example 10.2 (ii) | theorem | `slopeRestricted_zero_one_sigmoid` | `ctds:fact:activation-functions:sigmoid:zero-one` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:735` | proved |
| — | theorem | `slopeRestricted_softThreshold` | `lem:slopeRestricted-softThreshold` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:747` | proved |
| — | theorem | `softThreshold_neg` | `lem:softThreshold-neg` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:778` | proved |
| — | definition | `elementwiseMap` | `def:elementwiseMap` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:790` | — |
| — | theorem | `SlopeRestricted.elementwiseMap_le_of_isMonotone` | `lem:elementwiseMap-lipschitz-of-isMonotone` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:816` | proved |
| — | theorem | `SlopeRestricted.oneSidedLipschitz_elementwiseMap_le_of_isMonotone` | `lem:elementwiseMap-oneSidedLipschitz-le-of-isMonotone` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:847` | proved |
| — | theorem | `SlopeRestricted.oneSidedLipschitz_elementwiseMap_weightedL1_le` | `lem:elementwiseMap-oneSidedLipschitz-weightedL1-le` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:907` | proved |
| — | theorem | `SlopeRestricted.oneSidedLipschitz_elementwiseMap_weightedLinfty_le` | `lem:elementwiseMap-oneSidedLipschitz-weightedLinfty-le` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:927` | proved |
| — | theorem | `SlopeRestricted.oneSidedLipschitz_elementwiseMap_weightedEuclidean_le` | `lem:elementwiseMap-oneSidedLipschitz-weightedEuclidean-le` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:949` | proved |
| — | theorem | `SlopeRestricted.ae_hasFDerivAt_elementwiseMap` | `lem:ae-hasFDerivAt-elementwiseMap-diagonal` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:978` | proved |
| — | theorem | `SlopeRestricted.sq_sub_div_two_le_integral` | `lem:slopeRestricted-sq-sub-div-two-le-integral` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:1014` | proved |
| Exercise E10.1 (i) | theorem | `slopeRestricted_zero_one_iff_exists_prox` | `ctds:ex:proximal-activations:scalar` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:1088` | proved |
| Exercise E10.1 (i) | theorem | `prox_one_zero_eq_zero_iff` | `ctds:ex:proximal-activations:scalar:zero` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:1160` | proved |
| — | theorem | `prox_eq_of_forall_lt` | `lem:prox-eq-of-forall-lt` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:1177` | proved |
| — | theorem | `Real.sub_lt_mul_log_sub_mul_log` | `lem:real-sub-lt-mul-log-sub-mul-log` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:1201` | proved |
| Exercise E10.1 (ii) | definition | `leakyReLUPotential` | `ctds:ex:proximal-activations:catalog:leaky-potential` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:1223` | — |
| Exercise E10.1 (ii) | definition | `tanhPotential` | `ctds:ex:proximal-activations:catalog:tanh-potential` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:1239` | — |
| Exercise E10.1 (ii) | definition | `sigmoidPotential` | `ctds:ex:proximal-activations:catalog:sigmoid-potential` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:1257` | — |
| Exercise E10.1 (ii) | theorem | `prox_convexIndicator_Ici_eq_relu` | `ctds:ex:proximal-activations:catalog:relu` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:1277` | proved |
| Exercise E10.1 (ii) | theorem | `prox_leakyReLUPotential` | `ctds:ex:proximal-activations:catalog:leaky` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:1305` | proved |
| Exercise E10.1 (ii) | theorem | `prox_tanhPotential` | `ctds:ex:proximal-activations:catalog:tanh` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:1356` | proved |
| Exercise E10.1 (ii) | theorem | `prox_sigmoidPotential` | `ctds:ex:proximal-activations:catalog:sigmoid` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:1401` | proved |
| Exercise E10.1 (ii) | theorem | `tanhPotential_of_abs_eq_one` | `ctds:ex:proximal-activations:catalog:tanh-endpoint` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:1437` | proved |
| Exercise E10.1 (ii) | theorem | `sigmoidPotential_zero` | `ctds:ex:proximal-activations:catalog:sigmoid-endpoint-zero` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:1453` | proved |
| Exercise E10.1 (ii) | theorem | `sigmoidPotential_one` | `ctds:ex:proximal-activations:catalog:sigmoid-endpoint-one` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:1467` | proved |
| Exercise E10.1 (iii) | theorem | `prox_sum_eq_elementwiseMap` | `ctds:ex:proximal-activations:elementwise` | `ControlLib/Analysis/SpecialFunctions/Activation.lean:1490` | proved |
| — | definition | `VectorNorm.dotFunctional` | `def:vectorNorm-dotFunctional` | `ControlLib/Contraction/Norms/Dual.lean:31` | — |
| — | theorem | `VectorNorm.dotFunctional_injective` | `lem:vectorNorm-dotFunctional-injective` | `ControlLib/Contraction/Norms/Dual.lean:46` | proved |
| — | definition | `VectorNorm.dual` | `def:vectorNorm-dual` | `ControlLib/Contraction/Norms/Dual.lean:60` | — |
| equation (10.3) | definition | `Neural.hopfieldMap` | `ctds:eq:Hopfield-dt` | `ControlLib/NeuralNetworks/Models.lean:51` | — |
| equation (10.4) | definition | `Neural.firingRateMap` | `ctds:eq:firing-rate-dt` | `ControlLib/NeuralNetworks/Models.lean:65` | — |
| equation (10.1) | definition | `Neural.hopfieldField` | `ctds:eq:Hopfield` | `ControlLib/NeuralNetworks/Models.lean:83` | — |
| equation (10.2) | definition | `Neural.firingRateField` | `ctds:eq:firing-rate` | `ControlLib/NeuralNetworks/Models.lean:99` | — |
| Exercise E10.6 (i) | definition | `Neural.persidskiiField` | `ctds:ex:neural-other-models:Persidskii:model` | `ControlLib/NeuralNetworks/Models.lean:111` | — |
| Exercise E10.6 (ii) | definition | `Neural.dissipationField` | `ctds:ex:neural-other-models:dissipation:model` | `ControlLib/NeuralNetworks/Models.lean:124` | — |
| Exercise E10.6 (iii) | definition | `Neural.synapticField` | `ctds:ex:neural-other-models:synapses:model` | `ControlLib/NeuralNetworks/Models.lean:139` | — |
| Exercise E10.7 | definition | `Neural.decisionFiringRateField` | `ctds:ex:multi-agent-decision:firing-rate-model` | `ControlLib/NeuralNetworks/Models.lean:153` | — |
| equation (10.28) | definition | `Neural.decisionHopfieldField` | `ctds:ex:multi-agent-decision:Hopfield-model` | `ControlLib/NeuralNetworks/Models.lean:166` | — |
| Exercise E10.2 | definition | `Neural.firingRateCost` | `ctds:ex:firing-rate-proximal-gradient:cost` | `ControlLib/NeuralNetworks/Models.lean:179` | — |
| Section 10.5.1 | definition | `Neural.SparseVariant` | `ctds:eq:neural-sparse-cost:variant` | `ControlLib/NeuralNetworks/Models.lean:196` | — |
| — | definition | `Neural.SparseVariant.domain` | `def:neural-sparseVariant-domain` | `ControlLib/NeuralNetworks/Models.lean:210` | — |
| — | definition | `Neural.SparseVariant.activation` | `def:neural-sparseVariant-activation` | `ControlLib/NeuralNetworks/Models.lean:222` | — |
| Theorem 10.14 | definition | `Neural.SparseVariant.correlation` | `ctds:thm:neural-sparse:correlation` | `ControlLib/NeuralNetworks/Models.lean:237` | — |
| equation (10.19) | definition | `Neural.sparseCost` | `ctds:eq:neural-sparse-cost` | `ControlLib/NeuralNetworks/Models.lean:257` | — |
| equation (10.20) | definition | `Neural.sparseField` | `ctds:eq:neural-sparse-flow` | `ControlLib/NeuralNetworks/Models.lean:272` | — |
| Theorem 10.14 | definition | `Neural.equicorrelationSet` | `ctds:thm:neural-sparse:equicorrelation` | `ControlLib/NeuralNetworks/Models.lean:287` | — |
| equation (10.24) | definition | `Neural.echoStateMap` | `ctds:eq:neural-reservoir` | `ControlLib/NeuralNetworks/Models.lean:305` | — |
| — | definition | `Neural.echoStateReservoir` | `def:neural-echoStateReservoir` | `ControlLib/NeuralNetworks/Models.lean:317` | — |
| equation (10.25) | definition | `Neural.IsReservoirSolution` | `ctds:eq:reservoir-iteration` | `ControlLib/NeuralNetworks/Models.lean:338` | — |
| Definition 10.16 | definition | `Neural.IsEcho` | `ctds:def:echo-state-property:echo` | `ControlLib/NeuralNetworks/Models.lean:351` | — |
| Definition 10.16 | definition | `Neural.HasEchoStateProperty` | `ctds:def:echo-state-property` | `ControlLib/NeuralNetworks/Models.lean:368` | — |
| equation (10.26) | definition | `Neural.HasFadingMemory` | `ctds:eq:reservoir-fading-memory` | `ControlLib/NeuralNetworks/Models.lean:389` | — |
| Exercise E10.20 | definition | `Neural.echoMapOperator` | `ctds:ex:generalized-synchronization:operator` | `ControlLib/NeuralNetworks/Models.lean:411` | — |
| — | definition | `Neural.layerInput` | `def:neural-layerInput` | `ControlLib/NeuralNetworks/Models.lean:427` | — |
| Exercise E10.19 | definition | `Neural.deepReservoirMap` | `ctds:ex:deep-reservoirs:map` | `ControlLib/NeuralNetworks/Models.lean:447` | — |
| — | theorem | `Neural.add_hopfieldField` | `lem:neural-add-hopfieldField` | `ControlLib/NeuralNetworks/Basic.lean:46` | proved |
| — | theorem | `Neural.add_firingRateField` | `lem:neural-add-firingRateField` | `ControlLib/NeuralNetworks/Basic.lean:66` | proved |
| — | theorem | `Neural.exists_diagonal_secant` | `lem:neural-exists-diagonal-secant` | `ControlLib/NeuralNetworks/Basic.lean:88` | proved |
| — | theorem | `Neural.hasFDerivAt_elementwiseMap` | `lem:neural-hasFDerivAt-elementwiseMap` | `ControlLib/NeuralNetworks/Basic.lean:112` | proved |
| — | theorem | `Neural.lipschitzWith_elementwiseMap` | `lem:neural-lipschitzWith-elementwiseMap` | `ControlLib/NeuralNetworks/Basic.lean:130` | proved |
| — | theorem | `Neural.analyticOnNhd_elementwiseMap` | `lem:neural-analyticOnNhd-elementwiseMap` | `ControlLib/NeuralNetworks/Basic.lean:143` | proved |
| — | theorem | `Neural.contDiff_elementwiseMap` | `lem:neural-contDiff-elementwiseMap` | `ControlLib/NeuralNetworks/Basic.lean:156` | proved |
| — | theorem | `Neural.hasFDerivAt_elementwiseMap_tanh_zero` | `lem:neural-hasFDerivAt-elementwiseMap-tanh-zero` | `ControlLib/NeuralNetworks/Basic.lean:170` | proved |
| — | theorem | `Neural.softThreshold_eq_max_add_min` | `lem:neural-sparse-softThreshold-eq-max-add-min` | `ControlLib/NeuralNetworks/Basic.lean:188` | proved |
| — | theorem | `Neural.continuous_hopfieldField` | `lem:neural-continuous-hopfieldField` | `ControlLib/NeuralNetworks/Basic.lean:205` | proved |
| — | theorem | `Neural.continuous_firingRateField` | `lem:neural-continuous-firingRateField` | `ControlLib/NeuralNetworks/Basic.lean:217` | proved |
| — | theorem | `Neural.persidskiiField_eq` | `lem:neural-persidskiiField-eq` | `ControlLib/NeuralNetworks/Basic.lean:229` | proved |
| — | theorem | `Neural.decisionFiringRateField_zero` | `lem:neural-decisionFiringRateField-zero` | `ControlLib/NeuralNetworks/Basic.lean:240` | proved |
| — | theorem | `Neural.decisionHopfieldField_zero` | `lem:neural-decisionHopfieldField-zero` | `ControlLib/NeuralNetworks/Basic.lean:253` | proved |
| — | theorem | `Neural.decisionFiringRateField_eq_clm` | `lem:neural-decisionFiringRateField-eq-clm` | `ControlLib/NeuralNetworks/Basic.lean:267` | proved |
| — | theorem | `Neural.decisionHopfieldField_eq_clm` | `lem:neural-decisionHopfieldField-eq-clm` | `ControlLib/NeuralNetworks/Basic.lean:281` | proved |
| — | theorem | `Neural.sparseField_apply` | `lem:neural-sparse-sparseField-apply` | `ControlLib/NeuralNetworks/Basic.lean:301` | proved |
| — | theorem | `Neural.input_sub` | `lem:neural-sparse-input-sub` | `ControlLib/NeuralNetworks/Basic.lean:314` | proved |
| — | theorem | `Neural.sparseField_sub_apply` | `lem:neural-sparse-sparseField-sub-apply` | `ControlLib/NeuralNetworks/Basic.lean:325` | proved |
| — | theorem | `Neural.SparseVariant.continuous_activation` | `lem:neural-sparse-activation-continuous` | `ControlLib/NeuralNetworks/Basic.lean:340` | proved |
| — | theorem | `Neural.continuous_sparseField` | `lem:neural-sparse-sparseField-continuous` | `ControlLib/NeuralNetworks/Basic.lean:358` | proved |
| Remark 10.19 (i) | theorem | `Neural.echoStateMap_tanh_zero` | `ctds:rem:reservoir-design:necessity:fixed-point` | `ControlLib/NeuralNetworks/Basic.lean:387` | proved |
| Remark 10.19 (i) | theorem | `Neural.hasFDerivAt_echoStateMap_tanh_zero` | `ctds:rem:reservoir-design:necessity:linearization` | `ControlLib/NeuralNetworks/Basic.lean:407` | proved |
| Theorem 10.17 (iv) | theorem | `Neural.isEcho_shift` | `ctds:thm:contracting-reservoirs:shift` | `ControlLib/NeuralNetworks/Basic.lean:445` | proved |
| equation (10.5) | definition | `Neural.hopfieldVertex` | `ctds:eq:neural-vertex-matrices:Hopfield` | `ControlLib/Contraction/Neural/Defs.lean:47` | — |
| equation (10.5) | definition | `Neural.firingRateVertex` | `ctds:eq:neural-vertex-matrices:firing-rate` | `ControlLib/Contraction/Neural/Defs.lean:60` | — |
| Exercise E10.4 | definition | `Neural.mixedSlopeMatrix` | `ctds:ex:neural-non-Euclidean-dual:hat` | `ControlLib/Contraction/Neural/Defs.lean:75` | — |
| Exercise E10.3 | definition | `Neural.nonnegMajorant` | `ctds:ex:lognorm-diagonal-uncertainty-monotonic:majorant` | `ControlLib/Contraction/Neural/Defs.lean:89` | — |
| Exercise E10.13 (iii) | definition | `Neural.worstCaseSet` | `ctds:ex:neural-worst-vertex:nearest:set` | `ControlLib/Contraction/Neural/Defs.lean:104` | — |
| equation (10.11) | definition | `Neural.IsFiringRateLipschitzCTCertificate` | `ctds:eq:neural-certificates:firing-rate-Lipschitz-ct` | `ControlLib/Contraction/Neural/Defs.lean:126` | — |
| equation (10.12) | definition | `Neural.IsFiringRateLipschitzDTCertificate` | `ctds:eq:neural-certificates:firing-rate-Lipschitz-dt` | `ControlLib/Contraction/Neural/Defs.lean:142` | — |
| equation (10.13) | definition | `Neural.IsFiringRateSlopeCTCertificate` | `ctds:eq:neural-certificates:firing-rate-slope-ct` | `ControlLib/Contraction/Neural/Defs.lean:157` | — |
| equation (10.14) | definition | `Neural.IsFiringRateSlopeDTCertificate` | `ctds:eq:neural-certificates:firing-rate-slope-dt` | `ControlLib/Contraction/Neural/Defs.lean:174` | — |
| equation (10.15) | definition | `Neural.IsHopfieldLipschitzCTCertificate` | `ctds:eq:neural-certificates:Hopfield-Lipschitz-ct` | `ControlLib/Contraction/Neural/Defs.lean:190` | — |
| equation (10.16) | definition | `Neural.IsHopfieldLipschitzDTCertificate` | `ctds:eq:neural-certificates:Hopfield-Lipschitz-dt` | `ControlLib/Contraction/Neural/Defs.lean:206` | — |
| equation (10.17) | definition | `Neural.IsHopfieldSlopeCTCertificate` | `ctds:eq:neural-certificates:Hopfield-slope-ct` | `ControlLib/Contraction/Neural/Defs.lean:221` | — |
| equation (10.18) | definition | `Neural.IsHopfieldSlopeDTCertificate` | `ctds:eq:neural-certificates:Hopfield-slope-dt` | `ControlLib/Contraction/Neural/Defs.lean:238` | — |
| Exercise E10.8 | definition | `Neural.shiftedSqrtWeight` | `ctds:ex:symmetric-firing-rate-Euclidean:Q` | `ControlLib/Contraction/Neural/Defs.lean:254` | — |
| Theorem 10.20 | definition | `Neural.directParametrization` | `ctds:thm:neural-direct-parametrization:map` | `ControlLib/Contraction/Neural/Defs.lean:268` | — |
| equation (10.21a) | definition | `Neural.sparseRate` | `ctds:eq:neural-sparse-rate` | `ControlLib/Contraction/Neural/Defs.lean:287` | — |
| equation (10.21b) | definition | `Neural.sparseRadius` | `ctds:eq:neural-sparse-radius` | `ControlLib/Contraction/Neural/Defs.lean:303` | — |
| — | theorem | `Neural.exists_vertex_forall_le_of_convexOn` | `lem:neural-exists-vertex-forall-le-of-convexOn` | `ControlLib/Contraction/Neural/Vertices.lean:52` | proved |
| — | theorem | `Neural.convexOn_logNorm_hopfieldVertex` | `lem:neural-convexOn-logNorm-hopfieldVertex` | `ControlLib/Contraction/Neural/Vertices.lean:77` | proved |
| — | theorem | `Neural.convexOn_logNorm_firingRateVertex` | `lem:neural-convexOn-logNorm-firingRateVertex` | `ControlLib/Contraction/Neural/Vertices.lean:104` | proved |
| — | theorem | `Neural.convexOn_opNorm_mul_diagonal` | `lem:neural-convexOn-opNorm-mul-diagonal` | `ControlLib/Contraction/Neural/Vertices.lean:129` | proved |
| — | theorem | `Neural.convexOn_opNorm_diagonal_mul` | `lem:neural-convexOn-opNorm-diagonal-mul` | `ControlLib/Contraction/Neural/Vertices.lean:146` | proved |
| — | theorem | `Neural.hopfieldField_sub` | `lem:neural-hopfieldField-sub` | `ControlLib/Contraction/Neural/Vertices.lean:167` | proved |
| — | theorem | `Neural.firingRateField_sub` | `lem:neural-firingRateField-sub` | `ControlLib/Contraction/Neural/Vertices.lean:188` | proved |
| — | theorem | `Neural.hopfieldMap_sub` | `lem:neural-hopfieldMap-sub` | `ControlLib/Contraction/Neural/Vertices.lean:213` | proved |
| — | theorem | `Neural.firingRateMap_sub` | `lem:neural-firingRateMap-sub` | `ControlLib/Contraction/Neural/Vertices.lean:234` | proved |
| Corollary 10.4, equation (10.6) | theorem | `Neural.iSup_oneSidedLipschitz_hopfieldField` | `ctds:cor:neural-vertices:Hopfield` | `ControlLib/Contraction/Neural/Vertices.lean:269` | proved |
| Corollary 10.4, equation (10.7) | theorem | `Neural.iSup_oneSidedLipschitz_firingRateField` | `ctds:cor:neural-vertices:firing-rate` | `ControlLib/Contraction/Neural/Vertices.lean:327` | proved |
| Corollary 10.4 | theorem | `Neural.iSup_lipschitzConstant_hopfieldMap` | `ctds:cor:neural-vertices:Hopfield-dt` | `ControlLib/Contraction/Neural/Vertices.lean:388` | proved |
| Corollary 10.4 | theorem | `Neural.iSup_lipschitzConstant_firingRateMap` | `ctds:cor:neural-vertices:firing-rate-dt` | `ControlLib/Contraction/Neural/Vertices.lean:436` | proved |
| — | theorem | `Neural.rate_le_dissipation_of_hopfield` | `lem:neural-hopfield-rate-le-dissipation` | `ControlLib/Contraction/Neural/Vertices.lean:484` | proved |
| Remark 10.5, equation (10.8) | theorem | `Neural.iSup_lipschitzConstant_hopfieldMap_of_isMonotone` | `ctds:rem:neural-discrete-monotonic:Hopfield` | `ControlLib/Contraction/Neural/Vertices.lean:535` | proved |
| Remark 10.5, equation (10.8) | theorem | `Neural.iSup_lipschitzConstant_firingRateMap_of_isMonotone` | `ctds:rem:neural-discrete-monotonic:firing-rate` | `ControlLib/Contraction/Neural/Vertices.lean:584` | proved |
| — | theorem | `Neural.exists_opNorm_weightedLinfty_le` | `lem:neural-exists-opNorm-weightedLinfty-le` | `ControlLib/Contraction/Neural/Vertices.lean:629` | proved |
| — | theorem | `Neural.exists_opNorm_weightedL1_le` | `lem:neural-exists-opNorm-weightedL1-le` | `ControlLib/Contraction/Neural/Vertices.lean:671` | proved |
| Remark 10.5 | theorem | `Neural.iInf_opNorm_weightedLinfty` | `ctds:rem:neural-discrete-monotonic:weights-linfty` | `ControlLib/Contraction/Neural/Vertices.lean:714` | proved |
| Remark 10.5 | theorem | `Neural.iInf_opNorm_weightedL1` | `ctds:rem:neural-discrete-monotonic:weights-l1` | `ControlLib/Contraction/Neural/Vertices.lean:746` | proved |
| Exercise E10.1 (iii) | theorem | `Neural.isIncrMultiplier_elementwiseMap_prox` | `ctds:ex:proximal-activations:elementwise:multiplier` | `ControlLib/Contraction/Neural/Vertices.lean:786` | proved |
| — | theorem | `Neural.hasGradientAt_firingRateCost` | `lem:hasGradientAt-firingRateCost` | `ControlLib/Contraction/Neural/Vertices.lean:809` | proved |
| — | theorem | `Neural.convexOn_firingRateCost` | `lem:convexOn-firingRateCost` | `ControlLib/Contraction/Neural/Vertices.lean:855` | proved |
| — | theorem | `Neural.strictConvexOn_firingRateCost` | `lem:strictConvexOn-firingRateCost` | `ControlLib/Contraction/Neural/Vertices.lean:888` | proved |
| — | theorem | `Neural.exists_isMinOn_firingRateCost_add` | `lem:exists-isMinOn-firingRateCost-add` | `ControlLib/Contraction/Neural/Vertices.lean:929` | proved |
| Exercise E10.2 (i) | theorem | `Neural.firingRateField_eq_proximalGradientField` | `ctds:ex:firing-rate-proximal-gradient:flow` | `ControlLib/Contraction/Neural/Vertices.lean:1035` | proved |
| Exercise E10.2 (ii) | theorem | `Neural.firingRateField_eq_zero_iff_isMinOn` | `ctds:ex:firing-rate-proximal-gradient:equilibria` | `ControlLib/Contraction/Neural/Vertices.lean:1063` | proved |
| Exercise E10.2 (ii) | theorem | `Neural.existsUnique_firingRateField_eq_zero` | `ctds:ex:firing-rate-proximal-gradient:equilibria:unique` | `ControlLib/Contraction/Neural/Vertices.lean:1102` | proved |
| Exercise E10.2 (iii) | theorem | `Neural.firingRateField_relu_eq_zero_iff` | `ctds:ex:firing-rate-proximal-gradient:examples:relu` | `ControlLib/Contraction/Neural/Vertices.lean:1142` | proved |
| Exercise E10.2 (iii) | theorem | `Neural.firingRateField_softThreshold_eq_zero_iff` | `ctds:ex:firing-rate-proximal-gradient:examples:soft` | `ControlLib/Contraction/Neural/Vertices.lean:1202` | proved |
| Exercise E10.2 (iii) | theorem | `Neural.firingRateCost_leastSquares` | `ctds:ex:firing-rate-proximal-gradient:examples:least-squares` | `ControlLib/Contraction/Neural/Vertices.lean:1241` | proved |
| — | theorem | `Neural.oneSidedLipschitz_le_of_secant` | `lem:neural-oneSidedLipschitz-le-of-secant` | `ControlLib/Contraction/Neural/NonEuclidean.lean:50` | proved |
| — | theorem | `Neural.metzlerMajorant_hopfieldVertex_apply` | `lem:neural-metzlerMajorant-hopfieldVertex-apply` | `ControlLib/Contraction/Neural/NonEuclidean.lean:76` | proved |
| — | theorem | `Neural.metzlerMajorant_firingRateVertex_apply` | `lem:neural-metzlerMajorant-firingRateVertex-apply` | `ControlLib/Contraction/Neural/NonEuclidean.lean:92` | proved |
| — | theorem | `Neural.hopfieldVertex_const` | `lem:neural-hopfieldVertex-const` | `ControlLib/Contraction/Neural/NonEuclidean.lean:107` | proved |
| — | theorem | `Neural.firingRateVertex_const` | `lem:neural-firingRateVertex-const` | `ControlLib/Contraction/Neural/NonEuclidean.lean:118` | proved |
| — | theorem | `Neural.sum_mul_metzlerMajorant_hopfieldVertex` | `lem:neural-sum-mul-metzlerMajorant-hopfieldVertex` | `ControlLib/Contraction/Neural/NonEuclidean.lean:131` | proved |
| — | theorem | `Neural.sum_metzlerMajorant_firingRateVertex_mul` | `lem:neural-sum-metzlerMajorant-firingRateVertex-mul` | `ControlLib/Contraction/Neural/NonEuclidean.lean:149` | proved |
| — | theorem | `Neural.mul_le_max_mul` | `lem:neural-mul-le-max-mul` | `ControlLib/Contraction/Neural/NonEuclidean.lean:166` | proved |
| — | theorem | `Neural.metzlerMajorant_neg_diagonal_add` | `lem:neural-metzlerMajorant-neg-diagonal-add` | `ControlLib/Contraction/Neural/NonEuclidean.lean:180` | proved |
| — | theorem | `Neural.logNorm_weightedL1_hopfieldVertex_le` | `lem:neural-logNorm-weightedL1-hopfieldVertex-le` | `ControlLib/Contraction/Neural/NonEuclidean.lean:198` | proved |
| — | theorem | `Neural.logNorm_weightedLinfty_firingRateVertex_le` | `lem:neural-logNorm-weightedLinfty-firingRateVertex-le` | `ControlLib/Contraction/Neural/NonEuclidean.lean:231` | proved |
| — | theorem | `Neural.iInf₂_coe_eq` | `lem:neural-iInf-coe-eq` | `ControlLib/Contraction/Neural/NonEuclidean.lean:263` | proved |
| — | theorem | `Neural.exists_logNorm_weightedL1_le` | `lem:neural-exists-logNorm-weightedL1-le` | `ControlLib/Contraction/Neural/NonEuclidean.lean:281` | proved |
| — | theorem | `Neural.exists_logNorm_weightedLinfty_le` | `lem:neural-exists-logNorm-weightedLinfty-le` | `ControlLib/Contraction/Neural/NonEuclidean.lean:301` | proved |
| — | theorem | `Neural.spectralAbscissa_metzlerMajorant_le_logNorm_weightedL1` | `lem:neural-spectralAbscissa-metzlerMajorant-le-logNorm-weightedL1` | `ControlLib/Contraction/Neural/NonEuclidean.lean:320` | proved |
| — | theorem | `Neural.spectralAbscissa_metzlerMajorant_le_logNorm_weightedLinfty` | `lem:neural-spectralAbscissa-metzlerMajorant-le-logNorm-weightedLinfty` | `ControlLib/Contraction/Neural/NonEuclidean.lean:336` | proved |
| — | theorem | `Neural.isMonotone_weightedL1` | `lem:neural-isMonotone-weightedL1` | `ControlLib/Contraction/Neural/NonEuclidean.lean:350` | proved |
| — | theorem | `Neural.isMonotone_weightedLinfty` | `lem:neural-isMonotone-weightedLinfty` | `ControlLib/Contraction/Neural/NonEuclidean.lean:360` | proved |
| — | theorem | `Neural.logNorm_neg_diagonal` | `lem:neural-logNorm-neg-diagonal` | `ControlLib/Contraction/Neural/NonEuclidean.lean:370` | proved |
| — | theorem | `Neural.metzlerMajorant_smul` | `lem:neural-metzlerMajorant-smul` | `ControlLib/Contraction/Neural/NonEuclidean.lean:385` | proved |
| — | theorem | `Neural.logNorm_neg_diagonal_const_add_smul` | `lem:neural-logNorm-neg-diagonal-const-add-smul` | `ControlLib/Contraction/Neural/NonEuclidean.lean:399` | proved |
| — | theorem | `Neural.oneSidedLipschitz_of_isEmpty` | `lem:neural-oneSidedLipschitz-of-isEmpty` | `ControlLib/Contraction/Neural/NonEuclidean.lean:416` | proved |
| — | theorem | `Neural.metzlerMajorant_apply_nonneg_of_diag_nonneg` | `lem:neural-metzlerMajorant-apply-nonneg-of-diag-nonneg` | `ControlLib/Contraction/Neural/NonEuclidean.lean:430` | proved |
| — | theorem | `Neural.metzlerMajorant_apply_nonneg_of_diag_nonneg'` | `lem:neural-metzlerMajorant-apply-nonneg-of-diag-nonneg-col` | `ControlLib/Contraction/Neural/NonEuclidean.lean:444` | proved |
| — | theorem | `Neural.logNorm_weightedLinfty_hopfieldVertex_le` | `lem:neural-logNorm-weightedLinfty-hopfieldVertex-le` | `ControlLib/Contraction/Neural/NonEuclidean.lean:461` | proved |
| — | theorem | `Neural.logNorm_weightedL1_firingRateVertex_le` | `lem:neural-logNorm-weightedL1-firingRateVertex-le` | `ControlLib/Contraction/Neural/NonEuclidean.lean:508` | proved |
| — | theorem | `Neural.weightedLinfty_one_eq` | `lem:neural-weightedLinfty-one-eq` | `ControlLib/Contraction/Neural/NonEuclidean.lean:551` | proved |
| — | theorem | `Neural.neg_one_add_mixedSlopeMatrix_zero_one` | `lem:neural-neg-one-add-mixedSlopeMatrix-zero-one` | `ControlLib/Contraction/Neural/NonEuclidean.lean:566` | proved |
| — | theorem | `Neural.secant_mem_Ici` | `lem:neural-secant-mem-Ici` | `ControlLib/Contraction/Neural/NonEuclidean.lean:580` | proved |
| — | theorem | `Neural.dissipationField_sub_eq` | `lem:neural-dissipationField-sub-eq` | `ControlLib/Contraction/Neural/NonEuclidean.lean:597` | proved |
| — | theorem | `Neural.metzlerMajorant_dissipation_le` | `lem:neural-metzlerMajorant-dissipation-le` | `ControlLib/Contraction/Neural/NonEuclidean.lean:617` | proved |
| — | theorem | `Neural.exists_synapticField_sub_eq` | `lem:neural-exists-synapticField-sub-eq` | `ControlLib/Contraction/Neural/NonEuclidean.lean:638` | proved |
| — | theorem | `Neural.metzlerMajorant_synaptic_le` | `lem:neural-metzlerMajorant-synaptic-le` | `ControlLib/Contraction/Neural/NonEuclidean.lean:665` | proved |
| — | theorem | `Neural.isNonnegative_nonnegMajorant_sub_metzlerMajorant_diagonal_mul` | `lem:neural-isNonnegative-nonnegMajorant-sub-metzlerMajorant-diagonal-mul` | `ControlLib/Contraction/Neural/NonEuclidean.lean:685` | proved |
| — | theorem | `Neural.isNonnegative_nonnegMajorant_sub_metzlerMajorant_mul_diagonal` | `lem:neural-isNonnegative-nonnegMajorant-sub-metzlerMajorant-mul-diagonal` | `ControlLib/Contraction/Neural/NonEuclidean.lean:706` | proved |
| — | theorem | `Neural.opNorm_diagonal_le_one` | `lem:neural-opNorm-diagonal-le-one` | `ControlLib/Contraction/Neural/NonEuclidean.lean:726` | proved |
| — | theorem | `Neural.isMetzler_nonnegMajorant` | `lem:neural-isMetzler-nonnegMajorant` | `ControlLib/Contraction/Neural/NonEuclidean.lean:741` | proved |
| — | theorem | `Neural.decision_secant_mem_Icc` | `lem:neural-decision-secant-mem-Icc` | `ControlLib/Contraction/Neural/NonEuclidean.lean:753` | proved |
| — | theorem | `Neural.iInf_mulVec_one_le` | `lem:neural-iInf-mulVec-one-le` | `ControlLib/Contraction/Neural/NonEuclidean.lean:767` | proved |
| — | theorem | `Neural.mulVec_one_nonneg` | `lem:neural-mulVec-one-nonneg` | `ControlLib/Contraction/Neural/NonEuclidean.lean:777` | proved |
| — | theorem | `Neural.isMetzler_of_isNonnegative` | `lem:neural-isMetzler-of-isNonnegative` | `ControlLib/Contraction/Neural/NonEuclidean.lean:789` | proved |
| — | theorem | `Neural.oneSidedLipschitz_decisionFiringRateField_le_of_isNonnegative` | `lem:neural-oneSidedLipschitz-decisionFiringRateField-le-of-isNonnegative` | `ControlLib/Contraction/Neural/NonEuclidean.lean:802` | proved |
| — | theorem | `Neural.vecMul_sub_eq_zero_apply` | `lem:neural-vecMul-sub-eq-zero-apply` | `ControlLib/Contraction/Neural/NonEuclidean.lean:836` | proved |
| — | theorem | `Neural.oneSidedLipschitz_decisionHopfieldField_le_of_isNonnegative` | `lem:neural-oneSidedLipschitz-decisionHopfieldField-le-of-isNonnegative` | `ControlLib/Contraction/Neural/NonEuclidean.lean:854` | proved |
| — | theorem | `Neural.mulVec_one_pos` | `lem:neural-mulVec-one-pos` | `ControlLib/Contraction/Neural/NonEuclidean.lean:887` | proved |
| — | theorem | `Neural.iInf_mulVec_one_pos` | `lem:neural-iInf-mulVec-one-pos` | `ControlLib/Contraction/Neural/NonEuclidean.lean:901` | proved |
| — | theorem | `Neural.stable_flow_of_oneSidedLipschitz_le_zero` | `lem:neural-stable-flow-of-oneSidedLipschitz-le-zero` | `ControlLib/Contraction/Neural/NonEuclidean.lean:917` | proved |
| — | theorem | `Neural.logNorm_le_of_oneSidedLipschitz_le_of_hasFDerivAt` | `lem:neural-logNorm-le-of-oneSidedLipschitz-le-of-hasFDerivAt` | `ControlLib/Contraction/Neural/NonEuclidean.lean:942` | proved |
| — | theorem | `Neural.not_logNorm_nilpotent_le_zero` | `lem:neural-not-logNorm-nilpotent-le-zero` | `ControlLib/Contraction/Neural/NonEuclidean.lean:971` | proved |
| Theorem 10.6 (i), equation (10.9) | theorem | `Neural.oneSidedLipschitz_hopfieldField_weightedL1_le` | `ctds:thm:neural-non-Euclidean:bounds:Hopfield` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1039` | proved |
| Theorem 10.6 (i), equation (10.10) | theorem | `Neural.oneSidedLipschitz_firingRateField_weightedLinfty_le` | `ctds:thm:neural-non-Euclidean:bounds:firing-rate` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1076` | proved |
| Theorem 10.6 (i) | theorem | `Neural.oneSidedLipschitz_hopfieldField_linear` | `ctds:thm:neural-non-Euclidean:bounds:linear-Hopfield` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1110` | proved |
| Theorem 10.6 (i) | theorem | `Neural.oneSidedLipschitz_firingRateField_linear` | `ctds:thm:neural-non-Euclidean:bounds:linear-firing-rate` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1142` | proved |
| Theorem 10.6 (ii) | theorem | `Neural.iInf_logNorm_weightedL1_zero_slope` | `ctds:thm:neural-non-Euclidean:zero-slope:Hopfield` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1177` | proved |
| — | theorem | `Neural.max_logNorm_weightedL1_zero_slope_eq` | `lem:neural-zero-slope-Hopfield-attained-of-eigenvector` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1213` | proved |
| Theorem 10.6 (ii) | theorem | `Neural.exists_max_logNorm_weightedL1_zero_slope_eq_of_isIrreducible` | `ctds:thm:neural-non-Euclidean:zero-slope:Hopfield-attained` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1249` | proved |
| Theorem 10.6 (ii) | theorem | `Neural.iInf_logNorm_weightedLinfty_zero_slope` | `ctds:thm:neural-non-Euclidean:zero-slope:firing-rate` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1285` | proved |
| — | theorem | `Neural.max_logNorm_weightedLinfty_zero_slope_eq` | `lem:neural-zero-slope-firing-rate-attained-of-eigenvector` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1321` | proved |
| Theorem 10.6 (ii) | theorem | `Neural.exists_max_logNorm_weightedLinfty_zero_slope_eq_of_isIrreducible` | `ctds:thm:neural-non-Euclidean:zero-slope:firing-rate-attained` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1357` | proved |
| Theorem 10.6 (iii) | theorem | `Neural.iInf_logNorm_weightedL1_scalar` | `ctds:thm:neural-non-Euclidean:scalar:Hopfield` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1389` | proved |
| — | theorem | `Neural.max_logNorm_weightedL1_scalar_eq` | `lem:neural-scalar-Hopfield-attained-of-eigenvector` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1432` | proved |
| Theorem 10.6 (iii) | theorem | `Neural.exists_max_logNorm_weightedL1_scalar_eq_of_isIrreducible` | `ctds:thm:neural-non-Euclidean:scalar:Hopfield-attained` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1459` | proved |
| Theorem 10.6 (iii) | theorem | `Neural.iInf_logNorm_weightedLinfty_scalar` | `ctds:thm:neural-non-Euclidean:scalar:firing-rate` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1488` | proved |
| — | theorem | `Neural.max_logNorm_weightedLinfty_scalar_eq` | `lem:neural-scalar-firing-rate-attained-of-eigenvector` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1532` | proved |
| Theorem 10.6 (iii) | theorem | `Neural.exists_max_logNorm_weightedLinfty_scalar_eq_of_isIrreducible` | `ctds:thm:neural-non-Euclidean:scalar:firing-rate-attained` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1559` | proved |
| — | theorem | `Neural.mul_le_normPairing_of_forall_le` | `lem:neural-mul-le-normPairing-of-forall-le` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1581` | proved |
| — | theorem | `Neural.div_le_oneSidedLipschitz_weightedLinfty` | `lem:neural-div-le-oneSidedLipschitz-weightedLinfty` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1607` | proved |
| — | theorem | `Neural.le_oneSidedLipschitz_weightedL1_of_eq` | `lem:neural-le-oneSidedLipschitz-weightedL1-of-eq` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1667` | proved |
| — | theorem | `Neural.coe_le_of_mem_closure` | `lem:neural-coe-le-of-mem-closure` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1734` | proved |
| — | theorem | `Neural.column_le_oneSidedLipschitz_hopfieldField` | `lem:neural-column-le-oneSidedLipschitz-hopfieldField` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1753` | proved |
| — | theorem | `Neural.row_le_oneSidedLipschitz_firingRateField` | `lem:neural-row-le-oneSidedLipschitz-firingRateField` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1800` | proved |
| Remark 10.7 | theorem | `Neural.oneSidedLipschitz_hopfieldField_weightedL1_eq` | `ctds:rem:neural-sharpness:Hopfield` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1892` | proved |
| Remark 10.7 | theorem | `Neural.oneSidedLipschitz_firingRateField_weightedLinfty_eq` | `ctds:rem:neural-sharpness:firing-rate` | `ControlLib/Contraction/Neural/NonEuclidean.lean:1948` | proved |
| — | theorem | `Neural.oneSidedLipschitz_hopfieldField_le_of_metzlerMajorant` | `lem:neural-Metzler-Hopfield-of-eigenvector` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2001` | proved |
| Corollary 10.8 (i) | theorem | `Neural.exists_oneSidedLipschitz_hopfieldField_le_of_isIrreducible` | `ctds:cor:neural-Metzler:irreducible:Hopfield` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2040` | proved |
| — | theorem | `Neural.oneSidedLipschitz_firingRateField_le_of_metzlerMajorant` | `lem:neural-Metzler-firing-rate-of-eigenvector` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2068` | proved |
| Corollary 10.8 (i) | theorem | `Neural.exists_oneSidedLipschitz_firingRateField_le_of_isIrreducible` | `ctds:cor:neural-Metzler:irreducible:firing-rate` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2108` | proved |
| Corollary 10.8 (ii) | theorem | `Neural.exists_weight_oneSidedLipschitz_hopfieldField_le` | `ctds:cor:neural-Metzler:reducible:Hopfield` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2138` | proved |
| Corollary 10.8 (ii) | theorem | `Neural.exists_weight_oneSidedLipschitz_firingRateField_le` | `ctds:cor:neural-Metzler:reducible:firing-rate` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2177` | proved |
| Corollary 10.8 (iii) | theorem | `Neural.existsUnique_hopfieldField_eq_zero_of_metzlerMajorant` | `ctds:cor:neural-Metzler:equilibrium:Hopfield-unique` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2212` | proved |
| Corollary 10.8 (iii) | theorem | `Neural.globallyExponentiallyStable_hopfieldField_of_metzlerMajorant` | `ctds:cor:neural-Metzler:equilibrium:Hopfield-GES` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2241` | proved |
| Corollary 10.8 (iii) | theorem | `Neural.existsUnique_firingRateField_eq_zero_of_metzlerMajorant` | `ctds:cor:neural-Metzler:equilibrium:firing-rate-unique` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2274` | proved |
| Corollary 10.8 (iii) | theorem | `Neural.globallyExponentiallyStable_firingRateField_of_metzlerMajorant` | `ctds:cor:neural-Metzler:equilibrium:firing-rate-GES` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2304` | proved |
| Remark 10.9 | theorem | `Neural.nilpotent_endpoint_rate` | `ctds:rem:neural-Metzler-endpoint:rate` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2334` | proved |
| Remark 10.9 | theorem | `Neural.not_oneSidedLipschitz_hopfieldField_nilpotent_le` | `ctds:rem:neural-Metzler-endpoint:no-norm-Hopfield` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2360` | proved |
| Remark 10.9 | theorem | `Neural.not_oneSidedLipschitz_firingRateField_nilpotent_le` | `ctds:rem:neural-Metzler-endpoint:no-norm-firing-rate` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2401` | proved |
| Exercise E10.3 | theorem | `VectorNorm.IsMonotone.weighted_diagonal` | `ctds:ex:lognorm-diagonal-uncertainty-monotonic:weighted` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2439` | proved |
| Exercise E10.3 (i) | theorem | `Neural.logNorm_diagonal_mul_le_nonnegMajorant` | `ctds:ex:lognorm-diagonal-uncertainty-monotonic:Metzler-plus-bound:left` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2464` | proved |
| Exercise E10.3 (i) | theorem | `Neural.logNorm_mul_diagonal_le_nonnegMajorant` | `ctds:ex:lognorm-diagonal-uncertainty-monotonic:Metzler-plus-bound:right` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2488` | proved |
| Exercise E10.3 (ii) | theorem | `Neural.iInf_iSup_logNorm_diagonal_mul_le` | `ctds:ex:lognorm-diagonal-uncertainty-monotonic:ellp-equality` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2511` | proved |
| Exercise E10.3 (iii) | theorem | `Neural.logNorm_diagonal_mul_le_opNorm` | `ctds:ex:lognorm-diagonal-uncertainty-monotonic:norm-bound:left` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2547` | proved |
| Exercise E10.3 (iii) | theorem | `Neural.logNorm_mul_diagonal_le_opNorm` | `ctds:ex:lognorm-diagonal-uncertainty-monotonic:norm-bound:right` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2569` | proved |
| Exercise E10.4 (i) | theorem | `Neural.oneSidedLipschitz_hopfieldField_weightedLinfty_le` | `ctds:ex:neural-non-Euclidean-dual:bounds:Hopfield` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2599` | proved |
| Exercise E10.4 (i) | theorem | `Neural.oneSidedLipschitz_firingRateField_weightedL1_le` | `ctds:ex:neural-non-Euclidean-dual:bounds:firing-rate` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2633` | proved |
| Exercise E10.4 (ii) | theorem | `Neural.oneSidedLipschitz_hopfieldField_lpNorm_top_le` | `ctds:ex:neural-non-Euclidean-dual:unweighted:Hopfield` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2663` | proved |
| Exercise E10.4 (ii) | theorem | `Neural.oneSidedLipschitz_firingRateField_lpNorm_one_le` | `ctds:ex:neural-non-Euclidean-dual:unweighted:firing-rate` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2696` | proved |
| Exercise E10.5 | theorem | `Neural.oneSidedLipschitz_hopfieldField_le_of_unbounded_slope` | `ctds:ex:neural-unbounded-slope:Hopfield` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2736` | proved |
| Exercise E10.5 | theorem | `Neural.oneSidedLipschitz_firingRateField_le_of_unbounded_slope` | `ctds:ex:neural-unbounded-slope:firing-rate` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2785` | proved |
| Exercise E10.6 (i) | theorem | `Neural.oneSidedLipschitz_persidskiiField_le` | `ctds:ex:neural-other-models:Persidskii` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2833` | proved |
| Exercise E10.6 (ii) | theorem | `Neural.oneSidedLipschitz_dissipationField_weightedL1_le` | `ctds:ex:neural-other-models:dissipation:l1` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2882` | proved |
| Exercise E10.6 (ii) | theorem | `Neural.oneSidedLipschitz_dissipationField_weightedLinfty_le` | `ctds:ex:neural-other-models:dissipation:linfty` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2927` | proved |
| Exercise E10.6 (iii) | theorem | `Neural.oneSidedLipschitz_synapticField_weightedL1_le` | `ctds:ex:neural-other-models:synapses:l1` | `ControlLib/Contraction/Neural/NonEuclidean.lean:2972` | proved |
| Exercise E10.6 (iii) | theorem | `Neural.oneSidedLipschitz_synapticField_weightedLinfty_le` | `ctds:ex:neural-other-models:synapses:linfty` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3029` | proved |
| Exercise E10.7 (i) | theorem | `Neural.oneSidedLipschitz_decisionFiringRateField_le` | `ctds:ex:multi-agent-decision:strong-contraction:firing-rate` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3087` | proved |
| Exercise E10.7 (i) | theorem | `Neural.oneSidedLipschitz_decisionHopfieldField_le` | `ctds:ex:multi-agent-decision:strong-contraction:Hopfield` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3116` | proved |
| Exercise E10.7 (i) | theorem | `Neural.decision_rate_pos` | `ctds:ex:multi-agent-decision:strong-contraction:rate-pos` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3140` | proved |
| Exercise E10.7 (i) | theorem | `Neural.globallyExponentiallyStable_decisionFiringRateField` | `ctds:ex:multi-agent-decision:strong-contraction:GES-firing-rate` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3161` | proved |
| Exercise E10.7 (i) | theorem | `Neural.globallyExponentiallyStable_decisionHopfieldField` | `ctds:ex:multi-agent-decision:strong-contraction:GES-Hopfield` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3191` | proved |
| Exercise E10.7 (ii) | theorem | `Neural.oneSidedLipschitz_decisionFiringRateField_one_le` | `ctds:ex:multi-agent-decision:weak-contraction:firing-rate` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3224` | proved |
| Exercise E10.7 (ii) | theorem | `Neural.stable_decisionFiringRateField_one` | `ctds:ex:multi-agent-decision:weak-contraction:stable-firing-rate` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3243` | proved |
| Exercise E10.7 (ii) | theorem | `Neural.oneSidedLipschitz_decisionHopfieldField_one_le` | `ctds:ex:multi-agent-decision:weak-contraction:Hopfield` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3270` | proved |
| Exercise E10.7 (ii) | theorem | `Neural.stable_decisionHopfieldField_one` | `ctds:ex:multi-agent-decision:weak-contraction:stable-Hopfield` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3290` | proved |
| — | theorem | `Neural.isPolyhedral_weighted` | `lem:neural-isPolyhedral-weighted` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3308` | proved |
| — | theorem | `Neural.isPolyhedral_weightedL1` | `lem:neural-isPolyhedral-weightedL1` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3320` | proved |
| — | theorem | `Neural.isForwardCompleteOn_flow_of_lipschitzWith` | `lem:neural-isForwardCompleteOn-flow-of-lipschitzWith` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3334` | proved |
| — | theorem | `Neural.exists_tendsto_equilibrium_flow` | `lem:neural-exists-tendsto-equilibrium-flow` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3355` | proved |
| — | theorem | `Neural.stable_of_stable_flow` | `lem:neural-stable-of-stable-flow` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3403` | proved |
| — | theorem | `Neural.unstable_flow_of_spectralAbscissa_pos` | `lem:neural-unstable-flow-of-spectralAbscissa-pos` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3448` | proved |
| — | theorem | `Neural.isForwardCompleteOn_flow_decisionFiringRateField_one` | `lem:neural-isForwardCompleteOn-flow-decisionFiringRateField-one` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3506` | proved |
| — | theorem | `Neural.isForwardCompleteOn_flow_decisionHopfieldField_one` | `lem:neural-isForwardCompleteOn-flow-decisionHopfieldField-one` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3526` | proved |
| Exercise E10.7 (iii) | theorem | `Neural.tendsto_equilibrium_decisionFiringRateField_one` | `ctds:ex:multi-agent-decision:convergence:firing-rate` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3557` | proved |
| Exercise E10.7 (iii) | theorem | `Neural.tendsto_equilibrium_decisionHopfieldField_one` | `ctds:ex:multi-agent-decision:convergence:Hopfield` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3596` | proved |
| Exercise E10.7 (iv) | theorem | `Neural.decisionFiringRateField_one_eq_zero_iff` | `ctds:ex:multi-agent-decision:uniqueness:firing-rate` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3636` | proved |
| Exercise E10.7 (iv) | theorem | `Neural.globallyAsymptoticallyStable_decisionFiringRateField_one` | `ctds:ex:multi-agent-decision:uniqueness:GAS-firing-rate` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3684` | proved |
| Exercise E10.7 (iv) | theorem | `Neural.decisionHopfieldField_one_eq_zero_iff` | `ctds:ex:multi-agent-decision:uniqueness:Hopfield` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3714` | proved |
| Exercise E10.7 (iv) | theorem | `Neural.globallyAsymptoticallyStable_decisionHopfieldField_one` | `ctds:ex:multi-agent-decision:uniqueness:GAS-Hopfield` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3774` | proved |
| Exercise E10.7 (v) | theorem | `Neural.hasFDerivAt_decisionFiringRateField_zero` | `ctds:ex:multi-agent-decision:instability:jacobian-firing-rate` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3808` | proved |
| Exercise E10.7 (v) | theorem | `Neural.hasFDerivAt_decisionHopfieldField_zero` | `ctds:ex:multi-agent-decision:instability:jacobian-Hopfield` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3854` | proved |
| Exercise E10.7 (v) | theorem | `Neural.le_spectralAbscissa_decision` | `ctds:ex:multi-agent-decision:instability:abscissa` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3891` | proved |
| Exercise E10.7 (v) | theorem | `Neural.unstable_decisionFiringRateField` | `ctds:ex:multi-agent-decision:instability:unstable-firing-rate` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3938` | proved |
| Exercise E10.7 (v) | theorem | `Neural.not_oneSidedLipschitz_decisionFiringRateField_le` | `ctds:ex:multi-agent-decision:instability:not-nonexpansive-firing-rate` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3968` | proved |
| Exercise E10.7 (v) | theorem | `Neural.unstable_decisionHopfieldField` | `ctds:ex:multi-agent-decision:instability:unstable-Hopfield` | `ControlLib/Contraction/Neural/NonEuclidean.lean:3998` | proved |
| Exercise E10.7 (v) | theorem | `Neural.not_oneSidedLipschitz_decisionHopfieldField_le` | `ctds:ex:multi-agent-decision:instability:not-nonexpansive-Hopfield` | `ControlLib/Contraction/Neural/NonEuclidean.lean:4028` | proved |
| Remark 10.11 | theorem | `Neural.logNorm_two_neg_one` | `ctds:rem:neural-mixed-slopes:uniform-min` | `ControlLib/Contraction/Neural/Certificates.lean:44` | proved |
| Remark 10.11 | theorem | `Neural.logNorm_two_neg_one_add_skew` | `ctds:rem:neural-mixed-slopes:uniform-max` | `ControlLib/Contraction/Neural/Certificates.lean:64` | proved |
| Remark 10.11 | theorem | `Neural.logNorm_two_neg_one_add_diagonal_mul_skew` | `ctds:rem:neural-mixed-slopes:mixed` | `ControlLib/Contraction/Neural/Certificates.lean:85` | proved |
| Remark 10.11 | theorem | `Neural.zero_le_iSup_oneSidedLipschitz_firingRateField_skew` | `ctds:rem:neural-mixed-slopes:no-absolute` | `ControlLib/Contraction/Neural/Certificates.lean:112` | proved |
| — | theorem | `Neural.form_nonpos_of_posSemidef_neg_fromBlocks` | `lem:neural-form-nonpos-of-posSemidef-neg-fromBlocks` | `ControlLib/Contraction/Neural/Certificates.lean:136` | proved |
| — | theorem | `Neural.dotProduct_diagonal_mulVec_elementwise_le` | `lem:neural-dotProduct-diagonal-mulVec-elementwise-le` | `ControlLib/Contraction/Neural/Certificates.lean:154` | proved |
| — | theorem | `Neural.zero_le_dotProduct_diagonal_mulVec_elementwise` | `lem:neural-zero-le-dotProduct-diagonal-mulVec-elementwise` | `ControlLib/Contraction/Neural/Certificates.lean:176` | proved |
| — | theorem | `Neural.posSemidef_fromBlocks_gram` | `lem:neural-posSemidef-fromBlocks-gram` | `ControlLib/Contraction/Neural/Certificates.lean:201` | proved |
| — | theorem | `Neural.posSemidef_of_neg_fromBlocks_inl` | `lem:neural-posSemidef-of-neg-fromBlocks-inl` | `ControlLib/Contraction/Neural/Certificates.lean:218` | proved |
| — | theorem | `Neural.posSemidef_of_neg_fromBlocks_inr` | `lem:neural-posSemidef-of-neg-fromBlocks-inr` | `ControlLib/Contraction/Neural/Certificates.lean:233` | proved |
| — | theorem | `Neural.inv_diagonal_of_ne_zero` | `lem:neural-inv-diagonal-of-ne-zero` | `ControlLib/Contraction/Neural/Certificates.lean:247` | proved |
| — | theorem | `Neural.eq_zero_of_posSemidef_neg_transpose_mul_mul` | `lem:neural-eq-zero-of-posSemidef-neg-transpose-mul-mul` | `ControlLib/Contraction/Neural/Certificates.lean:261` | proved |
| — | theorem | `Neural.posSemidef_fromBlocks_diag` | `lem:neural-posSemidef-fromBlocks-diag` | `ControlLib/Contraction/Neural/Certificates.lean:282` | proved |
| — | theorem | `Neural.lipschitzConstant_weightedEuclidean_le_ofReal` | `lem:neural-lipschitzConstant-weightedEuclidean-le-ofReal` | `ControlLib/Contraction/Neural/Certificates.lean:309` | proved |
| — | theorem | `Neural.abs_dotProduct_le_mul_dual` | `lem:neural-abs-dotProduct-le-mul-dual` | `ControlLib/Contraction/Neural/Certificates.lean:329` | proved |
| — | theorem | `Neural.dual_le_of_dotProduct_le` | `lem:neural-dual-le-of-dotProduct-le` | `ControlLib/Contraction/Neural/Certificates.lean:346` | proved |
| — | theorem | `Neural.exists_dual_le_one_dotProduct_eq` | `lem:neural-exists-dual-le-one-dotProduct-eq` | `ControlLib/Contraction/Neural/Certificates.lean:368` | proved |
| — | theorem | `Neural.opNorm_dual_transpose` | `lem:neural-opNorm-dual-transpose` | `ControlLib/Contraction/Neural/Certificates.lean:397` | proved |
| — | theorem | `Neural.logNorm_dual_transpose` | `lem:neural-logNorm-dual-transpose` | `ControlLib/Contraction/Neural/Certificates.lean:426` | proved |
| Theorem 10.12, equation (10.11) | theorem | `Neural.oneSidedLipschitz_firingRateField_le_of_firingRateLipschitzCTCertificate` | `ctds:thm:neural-certificates:firing-rate-Lipschitz-ct` | `ControlLib/Contraction/Neural/Certificates.lean:458` | proved |
| Theorem 10.12, equation (10.12) | theorem | `Neural.lipschitzConstant_firingRateMap_le_of_firingRateLipschitzDTCertificate` | `ctds:thm:neural-certificates:firing-rate-Lipschitz-dt` | `ControlLib/Contraction/Neural/Certificates.lean:509` | proved |
| — | theorem | `Neural.oneSidedLipschitz_firingRateField_le_of_isFiringRateSlopeCTCertificate` | `lem:neural-oneSidedLipschitz-firingRateField-le-of-isFiringRateSlopeCTCertificate` | `ControlLib/Contraction/Neural/Certificates.lean:546` | proved |
| Theorem 10.12, equation (10.13) | theorem | `Neural.oneSidedLipschitz_firingRateField_le_of_firingRateSlopeCTCertificate` | `ctds:thm:neural-certificates:firing-rate-slope-ct` | `ControlLib/Contraction/Neural/Certificates.lean:597` | proved |
| Theorem 10.12, equation (10.14) | theorem | `Neural.lipschitzConstant_firingRateMap_le_of_firingRateSlopeDTCertificate` | `ctds:thm:neural-certificates:firing-rate-slope-dt` | `ControlLib/Contraction/Neural/Certificates.lean:630` | proved |
| Theorem 10.12, equation (10.15) | theorem | `Neural.oneSidedLipschitz_hopfieldField_le_of_hopfieldLipschitzCTCertificate` | `ctds:thm:neural-certificates:Hopfield-Lipschitz-ct` | `ControlLib/Contraction/Neural/Certificates.lean:674` | proved |
| Theorem 10.12, equation (10.16) | theorem | `Neural.lipschitzConstant_hopfieldMap_le_of_hopfieldLipschitzDTCertificate` | `ctds:thm:neural-certificates:Hopfield-Lipschitz-dt` | `ControlLib/Contraction/Neural/Certificates.lean:724` | proved |
| Theorem 10.12, equation (10.17) | theorem | `Neural.oneSidedLipschitz_hopfieldField_le_of_hopfieldSlopeCTCertificate` | `ctds:thm:neural-certificates:Hopfield-slope-ct` | `ControlLib/Contraction/Neural/Certificates.lean:769` | proved |
| Theorem 10.12, equation (10.18) | theorem | `Neural.lipschitzConstant_hopfieldMap_le_of_hopfieldSlopeDTCertificate` | `ctds:thm:neural-certificates:Hopfield-slope-dt` | `ControlLib/Contraction/Neural/Certificates.lean:819` | proved |
| Theorem 10.13 (i) | theorem | `Neural.isFiringRateSlopeCTCertificate_of_firingRateLipschitzCTCertificate` | `ctds:thm:neural-certificates-relations:classes:firing-rate-ct` | `ControlLib/Contraction/Neural/Certificates.lean:862` | proved |
| Theorem 10.13 (i) | theorem | `Neural.isFiringRateSlopeDTCertificate_of_firingRateLipschitzDTCertificate` | `ctds:thm:neural-certificates-relations:classes:firing-rate-dt` | `ControlLib/Contraction/Neural/Certificates.lean:895` | proved |
| Theorem 10.13 (i) | theorem | `Neural.isHopfieldSlopeCTCertificate_of_hopfieldLipschitzCTCertificate` | `ctds:thm:neural-certificates-relations:classes:Hopfield-ct` | `ControlLib/Contraction/Neural/Certificates.lean:927` | proved |
| Theorem 10.13 (i) | theorem | `Neural.isHopfieldSlopeDTCertificate_of_hopfieldLipschitzDTCertificate` | `ctds:thm:neural-certificates-relations:classes:Hopfield-dt` | `ControlLib/Contraction/Neural/Certificates.lean:960` | proved |
| Theorem 10.13 (ii) | theorem | `Neural.isFiringRateLipschitzCTCertificate_of_firingRateLipschitzDTCertificate` | `ctds:thm:neural-certificates-relations:time:firing-rate-Lipschitz` | `ControlLib/Contraction/Neural/Certificates.lean:991` | proved |
| Theorem 10.13 (ii) | theorem | `Neural.isFiringRateSlopeCTCertificate_of_firingRateSlopeDTCertificate` | `ctds:thm:neural-certificates-relations:time:firing-rate-slope` | `ControlLib/Contraction/Neural/Certificates.lean:1025` | proved |
| Theorem 10.13 (ii) | theorem | `Neural.isHopfieldLipschitzCTCertificate_of_hopfieldLipschitzDTCertificate` | `ctds:thm:neural-certificates-relations:time:Hopfield-Lipschitz` | `ControlLib/Contraction/Neural/Certificates.lean:1061` | proved |
| Theorem 10.13 (ii) | theorem | `Neural.isHopfieldSlopeCTCertificate_of_hopfieldSlopeDTCertificate` | `ctds:thm:neural-certificates-relations:time:Hopfield-slope` | `ControlLib/Contraction/Neural/Certificates.lean:1094` | proved |
| Theorem 10.13 (iii) | theorem | `Neural.isFiringRateLipschitzCTCertificate_iff_hopfieldLipschitzCTCertificate_transpose` | `ctds:thm:neural-certificates-relations:duality:Lipschitz` | `ControlLib/Contraction/Neural/Certificates.lean:1131` | proved |
| Theorem 10.13 (iii) | theorem | `Neural.isFiringRateSlopeCTCertificate_iff_hopfieldSlopeCTCertificate_transpose` | `ctds:thm:neural-certificates-relations:duality:slope` | `ControlLib/Contraction/Neural/Certificates.lean:1188` | proved |
| Theorem 10.13 (iv) | theorem | `Neural.absolute_firingRateField_iff_hopfieldField_transpose` | `ctds:thm:neural-certificates-relations:absolute:ct` | `ControlLib/Contraction/Neural/Certificates.lean:1246` | proved |
| Theorem 10.13 (iv) | theorem | `Neural.absolute_firingRateMap_iff_hopfieldMap_transpose` | `ctds:thm:neural-certificates-relations:absolute:dt` | `ControlLib/Contraction/Neural/Certificates.lean:1293` | proved |
| Theorem 10.13 (iv) | theorem | `Neural.dual_weightedEuclidean` | `ctds:thm:neural-certificates-relations:absolute:dual-euclidean` | `ControlLib/Contraction/Neural/Certificates.lean:1334` | proved |
| — | theorem | `Neural.le_logNorm_of_mem_spectrum` | `lem:neural-le-logNorm-of-mem-spectrum` | `ControlLib/Contraction/Neural/Certificates.lean:1369` | proved |
| — | theorem | `Neural.sub_one_mem_spectrum_lambdaMax` | `lem:neural-sub-one-mem-spectrum-lambdaMax` | `ControlLib/Contraction/Neural/Certificates.lean:1391` | proved |
| Exercise E10.8 | theorem | `Neural.shiftedSqrtWeight_sq_add` | `ctds:ex:symmetric-firing-rate-Euclidean:identity` | `ControlLib/Contraction/Neural/Certificates.lean:1416` | proved |
| Exercise E10.8 | theorem | `Neural.posDef_shiftedSqrtWeight` | `ctds:ex:symmetric-firing-rate-Euclidean:posDef` | `ControlLib/Contraction/Neural/Certificates.lean:1445` | proved |
| Exercise E10.8 (i) | theorem | `Neural.isFiringRateSlopeCTCertificate_of_lambdaMax_neg` | `ctds:ex:symmetric-firing-rate-Euclidean:negative` | `ControlLib/Contraction/Neural/Certificates.lean:1468` | proved |
| Exercise E10.8 (i) | theorem | `Neural.oneSidedLipschitz_firingRateField_le_of_lambdaMax_neg` | `ctds:ex:symmetric-firing-rate-Euclidean:negative:rate` | `ControlLib/Contraction/Neural/Certificates.lean:1493` | proved |
| Exercise E10.8 (ii) | theorem | `Neural.isFiringRateSlopeCTCertificate_shiftedSqrtWeight` | `ctds:ex:symmetric-firing-rate-Euclidean:certificate` | `ControlLib/Contraction/Neural/Certificates.lean:1522` | proved |
| Exercise E10.8 (ii) | theorem | `Neural.oneSidedLipschitz_firingRateField_le_shiftedSqrtWeight` | `ctds:ex:symmetric-firing-rate-Euclidean:certificate:rate` | `ControlLib/Contraction/Neural/Certificates.lean:1564` | proved |
| Exercise E10.8 (ii) | theorem | `Neural.oneSidedLipschitz_firingRateField_le_shiftedSqrtWeight_of_lambdaMax_eq_zero` | `ctds:ex:symmetric-firing-rate-Euclidean:certificate:zero` | `ControlLib/Contraction/Neural/Certificates.lean:1592` | proved |
| Exercise E10.8 (iii) | theorem | `Neural.oneSidedLipschitz_firingRateField_le_zero_of_lambdaMax_eq_one` | `ctds:ex:symmetric-firing-rate-Euclidean:critical` | `ControlLib/Contraction/Neural/Certificates.lean:1617` | proved |
| Exercise E10.8 (iii) | theorem | `Neural.oneSidedLipschitz_firingRateField_id_eq_zero_of_lambdaMax_eq_one` | `ctds:ex:symmetric-firing-rate-Euclidean:critical:equality` | `ControlLib/Contraction/Neural/Certificates.lean:1640` | proved |
| Exercise E10.8 | theorem | `Neural.le_oneSidedLipschitz_firingRateField_id` | `ctds:ex:symmetric-firing-rate-Euclidean:expansive` | `ControlLib/Contraction/Neural/Certificates.lean:1676` | proved |
| Exercise E10.9, equation (10.29) | theorem | `Neural.lipschitzConstant_leaky_firingRateMap_le` | `ctds:ex:discrete-firing-rate-Farina` | `ControlLib/Contraction/Neural/Certificates.lean:1713` | proved |
| Exercise E10.9 | theorem | `Neural.leaky_factor_lt_one` | `ctds:ex:discrete-firing-rate-Farina:factor-lt-one` | `ControlLib/Contraction/Neural/Certificates.lean:1763` | proved |
| Exercise E10.11 (i) | theorem | `Neural.exists_firingRateLipschitzDTCertificate_iff` | `ctds:ex:neural-Schur-diagonal:Lipschitz:firing-rate` | `ControlLib/Contraction/Neural/Certificates.lean:1787` | proved |
| Exercise E10.11 (i) | theorem | `Neural.exists_hopfieldLipschitzDTCertificate_iff` | `ctds:ex:neural-Schur-diagonal:Lipschitz:Hopfield` | `ControlLib/Contraction/Neural/Certificates.lean:1823` | proved |
| Exercise E10.11 (i) | theorem | `Neural.exists_factor_iff_isSchurDiagonallyStable` | `ctds:ex:neural-Schur-diagonal:Lipschitz:schur` | `ControlLib/Contraction/Neural/Certificates.lean:1865` | proved |
| Exercise E10.11 (ii) | theorem | `Neural.isFiringRateSlopeDTCertificate_iff_isHopfieldSlopeDTCertificate_transpose` | `ctds:ex:neural-Schur-diagonal:duality` | `ControlLib/Contraction/Neural/Certificates.lean:1919` | proved |
| Exercise E10.11 (ii) | theorem | `Neural.schur_diagonal_iff_transpose` | `ctds:ex:neural-Schur-diagonal:duality:lambda` | `ControlLib/Contraction/Neural/Certificates.lean:1983` | proved |
| Exercise E10.11 (iii) | theorem | `Neural.schur_diagonal_iff_fromBlocks` | `ctds:ex:neural-Schur-diagonal:LMI` | `ControlLib/Contraction/Neural/Certificates.lean:2042` | proved |
| Exercise E10.11 (iii) | theorem | `Neural.isFiringRateSlopeDTCertificate_iff_linear` | `ctds:ex:neural-Schur-diagonal:LMI:linear` | `ControlLib/Contraction/Neural/Certificates.lean:2081` | proved |
| Exercise E10.11 (iv) | theorem | `Neural.not_hopfieldLipschitzDTCertificate_zero` | `ctds:ex:neural-Schur-diagonal:zero-factor:Hopfield-Lipschitz` | `ControlLib/Contraction/Neural/Certificates.lean:2103` | proved |
| Exercise E10.11 (iv) | theorem | `Neural.not_hopfieldSlopeDTCertificate_zero` | `ctds:ex:neural-Schur-diagonal:zero-factor:Hopfield-slope` | `ControlLib/Contraction/Neural/Certificates.lean:2127` | proved |
| Exercise E10.11 (iv) | theorem | `Neural.exists_firingRateLipschitzDTCertificate_zero` | `ctds:ex:neural-Schur-diagonal:zero-factor:firing-rate-Lipschitz` | `ControlLib/Contraction/Neural/Certificates.lean:2162` | proved |
| Exercise E10.11 (iv) | theorem | `Neural.exists_firingRateSlopeDTCertificate_zero` | `ctds:ex:neural-Schur-diagonal:zero-factor:firing-rate-slope` | `ControlLib/Contraction/Neural/Certificates.lean:2183` | proved |
| Exercise E10.12 (i) | theorem | `Neural.lyapunov_of_isFiringRateSlopeCTCertificate` | `ctds:ex:neural-Hurwitz-diagonal:necessity` | `ControlLib/Contraction/Neural/Certificates.lean:2213` | proved |
| Exercise E10.12 (i) | theorem | `Neural.isHurwitzDiagonallyStable_of_isFiringRateSlopeCTCertificate` | `ctds:ex:neural-Hurwitz-diagonal:necessity:hds` | `ControlLib/Contraction/Neural/Certificates.lean:2239` | proved |
| Exercise E10.12 (ii) | theorem | `Neural.re_add_norm_le_of_isFiringRateSlopeCTCertificate` | `ctds:ex:neural-Hurwitz-diagonal:spectral` | `ControlLib/Contraction/Neural/Certificates.lean:2263` | proved |
| Exercise E10.12 (ii) | theorem | `Neural.isFiringRateSlopeCTCertificate_of_normal` | `ctds:ex:neural-Hurwitz-diagonal:spectral:converse` | `ControlLib/Contraction/Neural/Certificates.lean:2362` | sorry |
| Exercise E10.12 (iii) | theorem | `Neural.isHurwitzDiagonallyStable_skew_four` | `ctds:ex:neural-Hurwitz-diagonal:insufficiency:hds` | `ControlLib/Contraction/Neural/Certificates.lean:2381` | proved |
| Exercise E10.12 (iii) | theorem | `Neural.not_oneSidedLipschitz_firingRateField_relu_skew_le` | `ctds:ex:neural-Hurwitz-diagonal:insufficiency` | `ControlLib/Contraction/Neural/Certificates.lean:2406` | sorry |
| Exercise E10.12 (iv) | theorem | `Neural.isHurwitzDiagonallyStable_cyclic` | `ctds:ex:neural-Hurwitz-diagonal:conservatism:hds` | `ControlLib/Contraction/Neural/Certificates.lean:2423` | proved |
| Exercise E10.12 (iv) | theorem | `Neural.oneSidedLipschitz_firingRateField_cyclic_le` | `ctds:ex:neural-Hurwitz-diagonal:conservatism:contracting` | `ControlLib/Contraction/Neural/Certificates.lean:2445` | proved |
| Exercise E10.12 (iv) | theorem | `Neural.not_isFiringRateSlopeCTCertificate_cyclic` | `ctds:ex:neural-Hurwitz-diagonal:conservatism:no-certificate` | `ControlLib/Contraction/Neural/Certificates.lean:2505` | proved |
| Exercise E10.13 (i) | theorem | `Neural.logNorm_diagonal_subgradient` | `ctds:ex:neural-worst-vertex:subgradient` | `ControlLib/Contraction/Neural/Certificates.lean:2557` | proved |
| Exercise E10.13 (ii) | theorem | `Neural.logNorm_greedy_lt` | `ctds:ex:neural-worst-vertex:search` | `ControlLib/Contraction/Neural/Certificates.lean:2604` | proved |
| Exercise E10.13 (ii) | theorem | `Neural.logNorm_vertex_le_iSup` | `ctds:ex:neural-worst-vertex:search:lower-bound` | `ControlLib/Contraction/Neural/Certificates.lean:2653` | proved |
| — | theorem | `Neural.dotProduct_diagonal_mulVec_le` | `lem:neural-dotProduct-diagonal-mulVec-le` | `ControlLib/Contraction/Neural/Certificates.lean:2670` | proved |
| Exercise E10.13 (iii) | theorem | `Neural.worstCaseSet_nonempty` | `ctds:ex:neural-worst-vertex:nearest:nonempty` | `ControlLib/Contraction/Neural/Certificates.lean:2688` | proved |
| Exercise E10.13 (iii) | theorem | `Neural.isClosed_worstCaseSet` | `ctds:ex:neural-worst-vertex:nearest:closed` | `ControlLib/Contraction/Neural/Certificates.lean:2725` | proved |
| Exercise E10.13 (iii) | theorem | `Neural.convex_worstCaseSet` | `ctds:ex:neural-worst-vertex:nearest:convex` | `ControlLib/Contraction/Neural/Certificates.lean:2750` | proved |
| — | theorem | `Neural.existsUnique_norm_sub_le_of_isComplete_convex` | `lem:existsUnique-norm-sub-le-of-isComplete-convex` | `ControlLib/Contraction/Neural/Certificates.lean:2781` | proved |
| Exercise E10.13 (iii) | theorem | `Neural.existsUnique_nearest_worstCaseSet` | `ctds:ex:neural-worst-vertex:nearest:unique` | `ControlLib/Contraction/Neural/Certificates.lean:2817` | proved |
| Exercise E10.14 (i) | theorem | `Neural.isFiringRateSlopeCTCertificate_submatrix` | `ctds:ex:neural-interconnections:subnetworks:slope` | `ControlLib/Contraction/Neural/Certificates.lean:2871` | proved |
| Exercise E10.14 (i) | theorem | `Neural.isFiringRateLipschitzCTCertificate_submatrix` | `ctds:ex:neural-interconnections:subnetworks:Lipschitz` | `ControlLib/Contraction/Neural/Certificates.lean:2897` | proved |
| Exercise E10.14 (ii) | theorem | `Neural.not_isFiringRateSlopeCTCertificate_of_submatrix` | `ctds:ex:neural-interconnections:coupling` | `ControlLib/Contraction/Neural/Certificates.lean:2935` | proved |
| — | theorem | `Neural.SparseVariant.sq_sub_activation_le` | `lem:neural-sparse-activation-firmly-nonexpansive` | `ControlLib/Contraction/Neural/Sparse.lean:48` | proved |
| — | theorem | `Neural.transpose_mulVec_dotProduct` | `lem:neural-sparse-transpose-mulVec-dotProduct` | `ControlLib/Contraction/Neural/Sparse.lean:65` | proved |
| — | theorem | `Neural.dotProduct_self_nonneg` | `lem:neural-sparse-dotProduct-self-nonneg` | `ControlLib/Contraction/Neural/Sparse.lean:76` | proved |
| — | theorem | `Neural.sparseField_sub_dotProduct_le` | `lem:neural-sparse-sparseField-sub-dotProduct-le` | `ControlLib/Contraction/Neural/Sparse.lean:88` | proved |
| Theorem 10.14 (i) | theorem | `Neural.oneSidedLipschitz_sparseField_le_zero` | `ctds:thm:neural-sparse:global:nonexpansive` | `ControlLib/Contraction/Neural/Sparse.lean:126` | proved |
| — | theorem | `Neural.nonneg_of_forall_mul_add_nonneg` | `lem:neural-sparse-nonneg-of-forall-mul-add-nonneg` | `ControlLib/Contraction/Neural/Sparse.lean:142` | proved |
| — | theorem | `Neural.eq_softThreshold_iff` | `lem:neural-sparse-eq-softThreshold-iff` | `ControlLib/Contraction/Neural/Sparse.lean:164` | proved |
| — | theorem | `Neural.eq_shiftedReLU_iff` | `lem:neural-sparse-eq-shiftedReLU-iff` | `ControlLib/Contraction/Neural/Sparse.lean:211` | proved |
| — | theorem | `Neural.sparseCost_eq` | `lem:neural-sparse-sparseCost-eq` | `ControlLib/Contraction/Neural/Sparse.lean:244` | proved |
| — | theorem | `Neural.sparseField_eq_zero_iff_forall` | `lem:neural-sparse-sparseField-eq-zero-iff-forall` | `ControlLib/Contraction/Neural/Sparse.lean:265` | proved |
| Theorem 10.14 (i) | theorem | `Neural.sparseField_eq_zero_iff` | `ctds:thm:neural-sparse:global:equilibria` | `ControlLib/Contraction/Neural/Sparse.lean:315` | proved |
| — | theorem | `Neural.posDef_one_add_transpose_mul_self` | `lem:neural-sparse-posDef-one-add-transpose-mul-self` | `ControlLib/Contraction/Neural/Sparse.lean:381` | proved |
| — | theorem | `Neural.dotProduct_mulVec_self_le_lambdaMax` | `lem:neural-sparse-dotProduct-mulVec-self-le-lambdaMax` | `ControlLib/Contraction/Neural/Sparse.lean:394` | proved |
| — | theorem | `Neural.exists_isMinOn_sparseCost` | `lem:neural-sparse-exists-isMinOn` | `ControlLib/Contraction/Neural/Sparse.lean:415` | proved |
| Theorem 10.14 (i) | theorem | `Neural.tendsto_minimizer_sparseField` | `ctds:thm:neural-sparse:global:convergence` | `ControlLib/Contraction/Neural/Sparse.lean:479` | proved |
| — | theorem | `Neural.mulVec_eq_of_isMinOn` | `lem:neural-sparse-mulVec-eq-of-isMinOn` | `ControlLib/Contraction/Neural/Sparse.lean:585` | proved |
| Theorem 10.14 | theorem | `Neural.correlation_eq_of_isMinOn` | `ctds:thm:neural-sparse:correlation:unique` | `ControlLib/Contraction/Neural/Sparse.lean:636` | proved |
| — | theorem | `Neural.mulVec_inv_mulVec` | `lem:neural-sparse-mulVec-inv-mulVec` | `ControlLib/Contraction/Neural/Sparse.lean:650` | proved |
| — | theorem | `Neural.dotProduct_self_eq_inv` | `lem:neural-sparse-dotProduct-self-eq-inv` | `ControlLib/Contraction/Neural/Sparse.lean:661` | proved |
| — | theorem | `Neural.submatrix_dotProduct_mulVec` | `lem:neural-sparse-submatrix-dotProduct-mulVec` | `ControlLib/Contraction/Neural/Sparse.lean:688` | proved |
| — | theorem | `Neural.exists_extension_of_subtype` | `lem:neural-sparse-exists-extension-of-subtype` | `ControlLib/Contraction/Neural/Sparse.lean:710` | proved |
| equation (10.21a) | theorem | `Neural.sparseRate_mem_Icc` | `ctds:eq:neural-sparse-rate:range` | `ControlLib/Contraction/Neural/Sparse.lean:728` | proved |
| — | theorem | `Neural.kkt_of_isMinOn` | `lem:neural-sparse-kkt-of-isMinOn` | `ControlLib/Contraction/Neural/Sparse.lean:762` | proved |
| — | theorem | `Neural.update_mem_domain` | `lem:neural-sparse-update-mem-domain` | `ControlLib/Contraction/Neural/Sparse.lean:779` | proved |
| — | theorem | `Neural.correlation_le_of_isMinOn` | `lem:neural-sparse-correlation-le-of-isMinOn` | `ControlLib/Contraction/Neural/Sparse.lean:796` | proved |
| equation (10.21b) | theorem | `Neural.sparseRadius_pos` | `ctds:eq:neural-sparse-radius:pos` | `ControlLib/Contraction/Neural/Sparse.lean:829` | proved |
| — | theorem | `Neural.mulVec_eq_zero_of_linearIndependent` | `lem:neural-sparse-mulVec-eq-zero-of-linearIndependent` | `ControlLib/Contraction/Neural/Sparse.lean:872` | proved |
| — | theorem | `Neural.sparseRate_pos_of_linearIndependent` | `lem:neural-sparse-sparseRate-pos-of-linearIndependent` | `ControlLib/Contraction/Neural/Sparse.lean:902` | proved |
| Theorem 10.14 (ii) | theorem | `Neural.sparseRate_pos` | `ctds:thm:neural-sparse:rate:pos` | `ControlLib/Contraction/Neural/Sparse.lean:948` | proved |
| — | theorem | `Neural.correlation_eq_of_ne_zero` | `lem:neural-sparse-correlation-eq-of-ne-zero` | `ControlLib/Contraction/Neural/Sparse.lean:961` | proved |
| Theorem 10.14 (ii) | theorem | `Neural.eq_of_isMinOn_sparseCost` | `ctds:thm:neural-sparse:rate:unique` | `ControlLib/Contraction/Neural/Sparse.lean:1001` | proved |
| — | theorem | `Neural.softThreshold_eq_zero_of_abs_le` | `lem:neural-sparse-softThreshold-eq-zero` | `ControlLib/Contraction/Neural/Sparse.lean:1043` | proved |
| — | theorem | `Neural.shiftedReLU_eq_zero_of_le` | `lem:neural-sparse-shiftedReLU-eq-zero` | `ControlLib/Contraction/Neural/Sparse.lean:1054` | proved |
| — | theorem | `Neural.sum_sq_le_lambdaMax_mul` | `lem:neural-sparse-sum-sq-le-lambdaMax-mul` | `ControlLib/Contraction/Neural/Sparse.lean:1068` | proved |
| — | theorem | `Neural.sparseField_sub_dotProduct_le_of_eq` | `lem:neural-sparse-sparseField-sub-dotProduct-le-of-eq` | `ControlLib/Contraction/Neural/Sparse.lean:1142` | proved |
| — | theorem | `Neural.abs_dotProduct_le` | `lem:neural-sparse-abs-dotProduct-le` | `ControlLib/Contraction/Neural/Sparse.lean:1173` | proved |
| — | theorem | `Neural.activation_input_eq_zero` | `lem:neural-sparse-activation-input-eq-zero` | `ControlLib/Contraction/Neural/Sparse.lean:1200` | proved |
| — | theorem | `Neural.sparseField_sub_dotProduct_le_ball` | `lem:neural-sparse-sparseField-sub-dotProduct-le-ball` | `ControlLib/Contraction/Neural/Sparse.lean:1258` | proved |
| Theorem 10.14 (ii) | theorem | `Neural.oneSidedLipschitz_sparseField_ball_le` | `ctds:thm:neural-sparse:rate:contracting` | `ControlLib/Contraction/Neural/Sparse.lean:1298` | proved |
| — | theorem | `Neural.sparseField_dotProduct_le` | `lem:neural-sparse-sparseField-dotProduct-le` | `ControlLib/Contraction/Neural/Sparse.lean:1324` | proved |
| — | theorem | `Neural.hasDerivWithinAt_of_isTrajectoryOn` | `lem:neural-sparse-hasDerivWithinAt-of-isTrajectoryOn` | `ControlLib/Contraction/Neural/Sparse.lean:1394` | proved |
| — | theorem | `Neural.diniDerivRight_dist_le` | `lem:neural-sparse-diniDerivRight-dist-le` | `ControlLib/Contraction/Neural/Sparse.lean:1414` | proved |
| Theorem 10.14 (iii), equation (10.22) | theorem | `Neural.diniDerivRight_dist_sparseField_le_finite` | `ctds:thm:neural-sparse:linexp:dini:finite` | `ControlLib/Contraction/Neural/Sparse.lean:1465` | proved |
| Theorem 10.14 (iii), equation (10.22) | theorem | `Neural.diniDerivRight_dist_sparseField_le_infinite` | `ctds:thm:neural-sparse:linexp:dini:infinite` | `ControlLib/Contraction/Neural/Sparse.lean:1498` | proved |
| — | theorem | `Neural.le_speed` | `lem:neural-sparse-le-speed` | `ControlLib/Contraction/Neural/Sparse.lean:1524` | proved |
| Theorem 10.14 (iii), equation (10.22) | theorem | `Neural.le_speed_sparseField_finite` | `ctds:thm:neural-sparse:linexp:speed:finite` | `ControlLib/Contraction/Neural/Sparse.lean:1563` | proved |
| Theorem 10.14 (iii), equation (10.22) | theorem | `Neural.le_speed_sparseField_infinite` | `ctds:thm:neural-sparse:linexp:speed:infinite` | `ControlLib/Contraction/Neural/Sparse.lean:1589` | proved |
| — | theorem | `Neural.continuousOn_dist_of_isTrajectoryOn` | `lem:neural-sparse-continuousOn-dist-of-isTrajectoryOn` | `ControlLib/Contraction/Neural/Sparse.lean:1610` | proved |
| Theorem 10.14 (iii), equation (10.23) | theorem | `Neural.dist_sparseField_le_led` | `ctds:thm:neural-sparse:linexp:led` | `ControlLib/Contraction/Neural/Sparse.lean:1636` | proved |
| Theorem 10.14 (iii), equation (10.23) | theorem | `Neural.dist_sparseField_le_exp` | `ctds:thm:neural-sparse:linexp:exp` | `ControlLib/Contraction/Neural/Sparse.lean:1670` | proved |
| — | theorem | `Neural.linearExponentialDecay_le_of_le` | `lem:neural-sparse-linearExponentialDecay-le` | `ControlLib/Contraction/Neural/Sparse.lean:1697` | proved |
| Theorem 10.14 (iii) | theorem | `Neural.dist_sparseField_le_radius` | `ctds:thm:neural-sparse:linexp:entry` | `ControlLib/Contraction/Neural/Sparse.lean:1733` | proved |
| — | theorem | `Neural.inv_one_add_transpose_mul_self` | `lem:neural-sparse-inv-one-add-transpose-mul-self` | `ControlLib/Contraction/Neural/Sparse.lean:1761` | proved |
| Remark 10.15 | theorem | `Neural.sparseRate_eq_lambdaMin` | `ctds:rem:neural-sparse-rank:formula` | `ControlLib/Contraction/Neural/Sparse.lean:1787` | proved |
| — | theorem | `Neural.card_filter_ne_zero_le` | `lem:neural-sparse-card-support-le` | `ControlLib/Contraction/Neural/Sparse.lean:1832` | proved |
| Remark 10.15 | theorem | `Neural.linearIndependent_of_restrictedIsometry` | `ctds:rem:neural-sparse-rank:rank` | `ControlLib/Contraction/Neural/Sparse.lean:1859` | proved |
| — | theorem | `Neural.dotProduct_mulVec_one_add_le` | `lem:neural-sparse-dotProduct-mulVec-one-add-le` | `ControlLib/Contraction/Neural/Sparse.lean:1901` | proved |
| Remark 10.15 | theorem | `Neural.sparseRate_ge_of_restrictedIsometry` | `ctds:rem:neural-sparse-rank:bound` | `ControlLib/Contraction/Neural/Sparse.lean:1949` | proved |
| Exercise E10.16 (i) | theorem | `Neural.exists_nhds_oneSidedLipschitz_sparseField_le` | `ctds:ex:neural-sparse-Euclidean:rate` | `ControlLib/Contraction/Neural/Sparse.lean:2017` | sorry |
| — | theorem | `Neural.sparseField_example_two_apply` | `lem:neural-sparse-example-two-apply` | `ControlLib/Contraction/Neural/Sparse.lean:2056` | proved |
| — | theorem | `Neural.eq_of_isMinOn_sparseCost_example` | `lem:neural-sparse-example-eq-of-isMinOn` | `ControlLib/Contraction/Neural/Sparse.lean:2081` | proved |
| Exercise E10.16 (ii) | theorem | `Neural.le_of_oneSidedLipschitz_sparseField_example` | `ctds:ex:neural-sparse-Euclidean:sharp` | `ControlLib/Contraction/Neural/Sparse.lean:2138` | proved |
| — | theorem | `Neural.abs_apply_le_weightedEuclidean` | `lem:neural-sparse-abs-apply-le-weightedEuclidean` | `ControlLib/Contraction/Neural/Sparse.lean:2188` | proved |
| — | theorem | `Neural.dist_le_of_isTrajectoryOn` | `lem:neural-sparse-dist-le` | `ControlLib/Contraction/Neural/Sparse.lean:2211` | proved |
| — | theorem | `Neural.sqrt_example_le` | `lem:neural-sparse-example-sqrt-le` | `ControlLib/Contraction/Neural/Sparse.lean:2241` | proved |
| — | theorem | `Neural.sparseField_example_eq_of_abs_lt` | `lem:neural-sparse-example-affine` | `ControlLib/Contraction/Neural/Sparse.lean:2305` | proved |
| Exercise E10.16 (ii) | theorem | `Neural.exists_estimate_sparseField_example` | `ctds:ex:neural-sparse-Euclidean:sharp:estimate` | `ControlLib/Contraction/Neural/Sparse.lean:2348` | proved |
| Exercise E10.16 (ii) | theorem | `Neural.not_exists_estimate_sparseField_example` | `ctds:ex:neural-sparse-Euclidean:sharp:no-estimate` | `ControlLib/Contraction/Neural/Sparse.lean:2457` | proved |
| Exercise E10.17 (i) | theorem | `Neural.exists_exp_led_sparseField` | `ctds:ex:neural-sparse-unique:local` | `ControlLib/Contraction/Neural/Sparse.lean:2598` | sorry |
| — | theorem | `Neural.sparseCost_example_eq` | `lem:neural-sparse-example-sparseCost-eq` | `ControlLib/Contraction/Neural/Sparse.lean:2625` | proved |
| Exercise E10.17 (ii) | theorem | `Neural.isMinOn_sparseCost_example_iff` | `ctds:ex:neural-sparse-unique:no-contraction:unique` | `ControlLib/Contraction/Neural/Sparse.lean:2643` | proved |
| — | theorem | `Neural.sparseField_example_eq` | `lem:neural-sparse-example-sparseField-eq` | `ControlLib/Contraction/Neural/Sparse.lean:2683` | proved |
| Exercise E10.17 (ii) | theorem | `Neural.not_oneSidedLipschitz_sparseField_example_lt` | `ctds:ex:neural-sparse-unique:no-contraction` | `ControlLib/Contraction/Neural/Sparse.lean:2713` | proved |
| — | theorem | `Neural.norm_sub_le_pow_of_contracting` | `lem:neural-reservoir-solutions-approach` | `ControlLib/Contraction/Neural/Reservoirs.lean:49` | proved |
| — | theorem | `Neural.eq_of_isReservoirSolution_of_contracting` | `lem:neural-reservoir-solutions-unique` | `ControlLib/Contraction/Neural/Reservoirs.lean:79` | proved |
| — | theorem | `Neural.exists_isEcho_of_contracting` | `lem:neural-reservoir-exists-echo` | `ControlLib/Contraction/Neural/Reservoirs.lean:120` | proved |
| Theorem 10.17 (i) | theorem | `Neural.hasEchoStateProperty_of_contracting` | `ctds:thm:contracting-reservoirs:echo` | `ControlLib/Contraction/Neural/Reservoirs.lean:179` | proved |
| Theorem 10.17 (ii) | theorem | `Neural.norm_sub_echo_le` | `ctds:thm:contracting-reservoirs:forgetting` | `ControlLib/Contraction/Neural/Reservoirs.lean:206` | proved |
| — | theorem | `Neural.le_tsum_of_le_mul_add` | `lem:neural-le-tsum-of-recursive-bound` | `ControlLib/Contraction/Neural/Reservoirs.lean:226` | proved |
| Theorem 10.17 (iii) | theorem | `Neural.hasFadingMemory_of_contracting` | `ctds:thm:contracting-reservoirs:memory` | `ControlLib/Contraction/Neural/Reservoirs.lean:275` | proved |
| Theorem 10.17 (iii) | theorem | `Neural.tsum_fading_weights` | `ctds:thm:contracting-reservoirs:memory:sum` | `ControlLib/Contraction/Neural/Reservoirs.lean:319` | proved |
| Theorem 10.17 (iii) | theorem | `Neural.echo_eq_of_eqOn_Iio` | `ctds:thm:contracting-reservoirs:memory:causal` | `ControlLib/Contraction/Neural/Reservoirs.lean:339` | proved |
| Theorem 10.17 (iv) | theorem | `Neural.echo_periodic` | `ctds:thm:contracting-reservoirs:shift:periodic` | `ControlLib/Contraction/Neural/Reservoirs.lean:367` | proved |
| Theorem 10.17 (iv) | theorem | `Neural.echo_const` | `ctds:thm:contracting-reservoirs:shift:constant` | `ControlLib/Contraction/Neural/Reservoirs.lean:394` | proved |
| — | theorem | `Neural.norm_elementwiseMap_sub_le_of_isMonotone` | `lem:neural-elementwiseMap-nonexpansive-of-isMonotone` | `ControlLib/Contraction/Neural/Reservoirs.lean:419` | proved |
| — | theorem | `Neural.norm_echoStateMap_sub_le` | `lem:neural-echoStateMap-increment` | `ControlLib/Contraction/Neural/Reservoirs.lean:438` | proved |
| Corollary 10.18 | theorem | `Neural.lipschitzConstant_echoStateMap_le` | `ctds:cor:firing-rate-reservoirs:contracting` | `ControlLib/Contraction/Neural/Reservoirs.lean:492` | proved |
| Corollary 10.18 | theorem | `Neural.hasFadingMemory_echoStateReservoir` | `ctds:cor:firing-rate-reservoirs:memory` | `ControlLib/Contraction/Neural/Reservoirs.lean:524` | proved |
| Corollary 10.18 | theorem | `Neural.tsum_echoState_weights` | `ctds:cor:firing-rate-reservoirs:sum` | `ControlLib/Contraction/Neural/Reservoirs.lean:563` | proved |
| Remark 10.19 (i) | theorem | `Neural.not_hasEchoStateProperty_of_realSpectralRadius` | `ctds:rem:reservoir-design:necessity` | `ControlLib/Contraction/Neural/Reservoirs.lean:592` | sorry |
| — | theorem | `Neural.ofReal_mem_spectrum_complexify_of_mulVec_eq` | `lem:neural-ofReal-mem-spectrum-complexify` | `ControlLib/Contraction/Neural/Reservoirs.lean:609` | proved |
| Remark 10.19 (ii) | theorem | `Neural.realSpectralRadius_leaky_of_nonneg` | `ctds:rem:reservoir-design:nonnegative:radius` | `ControlLib/Contraction/Neural/Reservoirs.lean:633` | proved |
| Remark 10.19 (ii) | theorem | `Neural.hasFadingMemory_of_nonneg` | `ctds:rem:reservoir-design:nonnegative:echo` | `ControlLib/Contraction/Neural/Reservoirs.lean:683` | proved |
| Remark 10.19 (ii) | theorem | `Neural.not_hasEchoStateProperty_of_nonneg` | `ctds:rem:reservoir-design:nonnegative:no-echo` | `ControlLib/Contraction/Neural/Reservoirs.lean:713` | proved |
| Remark 10.19 (iv) | theorem | `Neural.existsUnique_bounded_solution_firingRate` | `ctds:rem:reservoir-design:continuous` | `ControlLib/Contraction/Neural/Reservoirs.lean:744` | sorry |
| — | theorem | `Neural.diniDerivRight_norm_sub_firingRate_le` | `lem:neural-diniDerivRight-norm-sub-firingRate-le` | `ControlLib/Contraction/Neural/Reservoirs.lean:771` | proved |
| Remark 10.19 (iv) | theorem | `Neural.norm_sub_le_integral_firingRate` | `ctds:rem:reservoir-design:continuous:memory` | `ControlLib/Contraction/Neural/Reservoirs.lean:856` | proved |
| Theorem 10.20 | theorem | `Neural.contDiff_directParametrization` | `ctds:thm:neural-direct-parametrization:smooth` | `ControlLib/Contraction/Neural/Reservoirs.lean:955` | sorry |
| — | theorem | `Neural.dotProduct_mulVec_self_le_sum_sq` | `lem:neural-dotProduct-mulVec-self-le-sum-sq` | `ControlLib/Contraction/Neural/Reservoirs.lean:969` | proved |
| — | theorem | `Neural.diagonal_exp_half_mul_neg` | `lem:neural-diagonal-exp-half-mul-neg` | `ControlLib/Contraction/Neural/Reservoirs.lean:984` | proved |
| — | theorem | `Neural.diagonal_exp_neg_mul_half` | `lem:neural-diagonal-exp-neg-mul-half` | `ControlLib/Contraction/Neural/Reservoirs.lean:995` | proved |
| — | theorem | `Neural.diagonal_exp_eq_mul` | `lem:neural-diagonal-exp-eq-mul` | `ControlLib/Contraction/Neural/Reservoirs.lean:1006` | proved |
| — | theorem | `Neural.dotProduct_directParametrization_le` | `lem:neural-dotProduct-directParametrization-le` | `ControlLib/Contraction/Neural/Reservoirs.lean:1025` | proved |
| Theorem 10.20 (i) | theorem | `Neural.opNorm_directParametrization_lt` | `ctds:thm:neural-direct-parametrization:contractivity` | `ControlLib/Contraction/Neural/Reservoirs.lean:1089` | proved |
| Theorem 10.20 (i) | theorem | `Neural.hasFadingMemory_directParametrization` | `ctds:thm:neural-direct-parametrization:echo` | `ControlLib/Contraction/Neural/Reservoirs.lean:1123` | proved |
| Theorem 10.20 (ii) | theorem | `Neural.posDef_iff_exists_directParametrization` | `ctds:thm:neural-direct-parametrization:surjectivity` | `ControlLib/Contraction/Neural/Reservoirs.lean:1150` | proved |
| — | theorem | `Neural.mem_spectrum_complexify_fin_two_iff` | `lem:neural-mem-spectrum-complexify-fin-two-iff` | `ControlLib/Contraction/Neural/Reservoirs.lean:1236` | proved |
| Exercise E10.18 (i) | theorem | `Neural.realSpectralRadius_example` | `ctds:ex:reservoir-spectral-radius:spectrum:radius` | `ControlLib/Contraction/Neural/Reservoirs.lean:1255` | proved |
| Exercise E10.18 (i) | theorem | `Neural.exists_opNorm_example_lt` | `ctds:ex:reservoir-spectral-radius:spectrum:norm` | `ControlLib/Contraction/Neural/Reservoirs.lean:1291` | proved |
| Exercise E10.18 (i) | theorem | `Neural.one_lt_realSpectralRadius_abs_example` | `ctds:ex:reservoir-spectral-radius:spectrum:abs` | `ControlLib/Contraction/Neural/Reservoirs.lean:1330` | proved |
| Exercise E10.18 (i) | theorem | `Neural.not_isSchurDiagonallyStable_example` | `ctds:ex:reservoir-spectral-radius:spectrum:schur` | `ControlLib/Contraction/Neural/Reservoirs.lean:1365` | proved |
| Exercise E10.18 (ii) | theorem | `Neural.realSpectralRadius_vertex_example` | `ctds:ex:reservoir-spectral-radius:vertex` | `ControlLib/Contraction/Neural/Reservoirs.lean:1383` | proved |
| Exercise E10.18 (ii) | theorem | `Neural.one_lt_iSup_lipschitzConstant_example` | `ctds:ex:reservoir-spectral-radius:vertex:no-contraction` | `ControlLib/Contraction/Neural/Reservoirs.lean:1423` | proved |
| Exercise E10.18 (iii) | theorem | `Neural.fixedPoint_example_one_one` | `ctds:ex:reservoir-spectral-radius:fixed-points:plus` | `ControlLib/Contraction/Neural/Reservoirs.lean:1466` | proved |
| Exercise E10.18 (iii) | theorem | `Neural.fixedPoint_example_neg_one_one` | `ctds:ex:reservoir-spectral-radius:fixed-points:minus` | `ControlLib/Contraction/Neural/Reservoirs.lean:1485` | proved |
| Exercise E10.18 (iii) | theorem | `Neural.not_hasEchoStateProperty_example` | `ctds:ex:reservoir-spectral-radius:fixed-points` | `ControlLib/Contraction/Neural/Reservoirs.lean:1504` | proved |
| Exercise E10.18 (iv) | theorem | `Neural.exists_opNorm_weightedLinfty_lt` | `ctds:ex:reservoir-spectral-radius:nonnegative` | `ControlLib/Contraction/Neural/Reservoirs.lean:1532` | proved |
| Exercise E10.19 (i) | theorem | `Neural.deepReservoirMap_lipschitz` | `ctds:ex:deep-reservoirs:contraction` | `ControlLib/Contraction/Neural/Reservoirs.lean:1563` | proved |
| Exercise E10.19 (i) | theorem | `Neural.exists_eps_deepReservoirMap_lipschitz` | `ctds:ex:deep-reservoirs:contraction:factor` | `ControlLib/Contraction/Neural/Reservoirs.lean:1644` | proved |
| — | theorem | `Neural.exists_vectorNorm_iSup` | `lem:neural-exists-vectorNorm-iSup` | `ControlLib/Contraction/Neural/Reservoirs.lean:1693` | proved |
| — | theorem | `Neural.hasEchoStateProperty_of_continuousLinearEquiv` | `lem:neural-hasEchoStateProperty-of-continuousLinearEquiv` | `ControlLib/Contraction/Neural/Reservoirs.lean:1730` | proved |
| Exercise E10.19 (i) | theorem | `Neural.hasEchoStateProperty_deepReservoirMap` | `ctds:ex:deep-reservoirs:contraction:echo` | `ControlLib/Contraction/Neural/Reservoirs.lean:1767` | proved |
| Exercise E10.20 | theorem | `Neural.continuous_echoMapOperator` | `ctds:ex:generalized-synchronization:continuous` | `ControlLib/Contraction/Neural/Reservoirs.lean:1857` | proved |
| Exercise E10.20 (i) | theorem | `Neural.norm_echoMapOperator_sub_le` | `ctds:ex:generalized-synchronization:contraction` | `ControlLib/Contraction/Neural/Reservoirs.lean:1890` | proved |
| Exercise E10.20 (ii) | theorem | `Neural.existsUnique_echoMap` | `ctds:ex:generalized-synchronization:map` | `ControlLib/Contraction/Neural/Reservoirs.lean:1913` | proved |
| Exercise E10.20 (ii) | theorem | `Neural.eq_echoMap_iff` | `ctds:ex:generalized-synchronization:map:characterization` | `ControlLib/Contraction/Neural/Reservoirs.lean:1947` | proved |
| Exercise E10.20 (iii) | theorem | `Neural.isEcho_echoMap` | `ctds:ex:generalized-synchronization:sync` | `ControlLib/Contraction/Neural/Reservoirs.lean:1977` | proved |
| Exercise E10.20 (iii) | theorem | `Neural.norm_sub_echoMap_le` | `ctds:ex:generalized-synchronization:sync:forgetting` | `ControlLib/Contraction/Neural/Reservoirs.lean:2004` | proved |
| Exercise E10.20 (iv) | theorem | `Neural.norm_echoMap_sub_le` | `ctds:ex:generalized-synchronization:Lipschitz` | `ControlLib/Contraction/Neural/Reservoirs.lean:2036` | proved |
| Example 10.3 | theorem | `Neural.two_neuron_mulVec` | `ctds:exa:two-neuron-Hopfield-revisited:perron` | `ControlLib/Examples/Neural.lean:40` | proved |
| Example 10.3 | theorem | `Neural.oneSidedLipschitz_two_neuron` | `ctds:exa:two-neuron-Hopfield-revisited:osL` | `ControlLib/Examples/Neural.lean:63` | proved |
| — | theorem | `Neural.spectralAbscissa_metzlerMajorant_two_neuron_lt` | `lem:neural-spectralAbscissa-metzlerMajorant-two-neuron-lt` | `ControlLib/Examples/Neural.lean:93` | proved |
| Example 10.3 | theorem | `Neural.existsUnique_two_neuron` | `ctds:exa:two-neuron-Hopfield-revisited:equilibrium` | `ControlLib/Examples/Neural.lean:128` | proved |
| Example 10.3 | theorem | `Neural.globallyExponentiallyStable_two_neuron` | `ctds:exa:two-neuron-Hopfield-revisited:GES` | `ControlLib/Examples/Neural.lean:148` | proved |
| Example 10.3 | theorem | `Neural.oneSidedLipschitz_two_neuron_critical` | `ctds:exa:two-neuron-Hopfield-revisited:critical` | `ControlLib/Examples/Neural.lean:170` | proved |
| Example 10.10 | theorem | `Neural.metzlerMajorant_example` | `ctds:exa:firing-rate-weighted-infinity:majorant` | `ControlLib/Examples/Neural.lean:193` | proved |
| Example 10.10 | theorem | `Neural.logNorm_lpNorm_top_example` | `ctds:exa:firing-rate-weighted-infinity:lognorm` | `ControlLib/Examples/Neural.lean:209` | proved |
| — | theorem | `Neural.hasJacobianAt_firingRateField_tanh` | `lem:neural-hasJacobianAt-firingRateField-tanh` | `ControlLib/Examples/Neural.lean:227` | proved |
| Example 10.10 | theorem | `Neural.oneSidedLipschitz_lpNorm_top_example` | `ctds:exa:firing-rate-weighted-infinity:osL` | `ControlLib/Examples/Neural.lean:269` | proved |
| Example 10.10 | theorem | `Neural.spectralAbscissa_majorant_example` | `ctds:exa:firing-rate-weighted-infinity:abscissa` | `ControlLib/Examples/Neural.lean:311` | proved |
| Example 10.10 | theorem | `Neural.majorant_mulVec_example` | `ctds:exa:firing-rate-weighted-infinity:eigenvector` | `ControlLib/Examples/Neural.lean:336` | proved |
| Example 10.10 | theorem | `Neural.oneSidedLipschitz_weightedLinfty_example` | `ctds:exa:firing-rate-weighted-infinity:contracting` | `ControlLib/Examples/Neural.lean:367` | proved |
| — | theorem | `Matrix.exists_pos_mulVec_eq_spectralAbscissa_smul` | `lem:exists-pos-mulVec-eq-spectralAbscissa-smul` | `ControlLib/MatrixAlgebra/PerronFrobenius.lean:1324` | proved |
| — | theorem | `Matrix.exists_pos_vecMul_eq_spectralAbscissa_smul` | `lem:exists-pos-vecMul-eq-spectralAbscissa-smul` | `ControlLib/MatrixAlgebra/PerronFrobenius.lean:1344` | proved |
| — | theorem | `Matrix.IsIrreducible.smul_of_pos` | `lem:isIrreducible-smul-of-pos` | `ControlLib/MatrixAlgebra/PerronFrobenius.lean:1362` | proved |
| — | theorem | `Matrix.isIrreducible_diagonal_add_smul_sub_diagonal_diag` | `lem:isIrreducible-diagonal-add-smul-sub-diagonal-diag` | `ControlLib/MatrixAlgebra/PerronFrobenius.lean:1385` | proved |

## Deferred and skipped

- Exercise E10.15 (`ex:neural-graph`, identical firing-rate networks on a graph): deferred; it
  needs Laplacian and Kronecker-product results not yet in ControlLib.
- Exercise E10.19 (ii) (linearization of a deep reservoir and its spectrum): deferred; it needs
  spectra of block lower triangular matrices.
- Exercise E10.13: the termination of the greedy vertex search is not stated (an algorithmic
  claim); its step and lower bound are.
- Remark 10.19 (iii) has no mathematical claim.
- The prose bound on the Lipschitz constant of the input-to-output map after Theorem 10.20 is not
  stated.
- The prose after Corollary 10.4 (no class-wide rate beyond `min_i c_i` when the class contains
  the constants) is stated as the foundation `rate_le_dissipation_of_hopfield`
  (`lem:neural-hopfield-rate-le-dissipation`), for the Hopfield field only.

## Remaining sorries

| Item | Lean name | What is missing |
|---|---|---|
| Exercise E10.12 (ii) | `isFiringRateSlopeCTCertificate_of_normal` | the Schur-complement reduction is proved; missing is the spectral theorem for real normal matrices (simultaneous diagonalization of the commuting `A + Aᵀ` and `AᵀA`), not in Mathlib |
| Exercise E10.12 (iii) | `not_oneSidedLipschitz_firingRateField_relu_skew_le` | `μ_N(J) ≤ 0 ⇒ ‖exp(tJ)‖_N ≤ 1`, the closed forms `exp(tJₖ) = e^{−t}(I + tNₖ)` of the two vertex Jacobians, and `μ_N(Jₖ) ≤ 0` from the one-sided Lipschitz bound on the cones where the field is linear; then `exp(J₁) exp(J₂)` has an eigenvalue of modulus `> 1` |
| Exercise E10.16 (i) | `exists_nhds_oneSidedLipschitz_sparseField_le` | strict complementarity at the minimizer, affineness of the field on a ball, and eigenvalue bounds for the `(E, Eᶜ)` block Jacobian on subtypes |
| Exercise E10.17 (i) | `exists_exp_led_sparseField` | the piecewise-affine structure of the field near `x⋆`, ray scaling, and a compactness minimum over the sphere |
| Remark 10.19 (i) | `not_hasEchoStateProperty_of_realSpectralRadius` | a nonzero solution on `ℤ` bounded on `(−∞, 0]` (an unstable manifold, or discrete-time instability by linearization together with a global attractor) |
| Remark 10.19 (iv) | `existsUnique_bounded_solution_firingRate` | existence of a solution on all of `ℝ` that is bounded (a pullback construction); uniqueness is easy, and the library only has forward solutions on `[t₀, ∞)` |
| Theorem 10.20 | `contDiff_directParametrization` | smoothness of the matrix square root `CFC.sqrt` on positive definite matrices (implicit function theorem for `X ↦ X²` with a Sylvester-equation argument), not in Mathlib |

## Departures from the book

| Item | Lean statement | What is needed |
|---|---|---|
| Section 10.5.1 | the LASSO and the nonnegative LASSO are one `SparseVariant` parameter; the book treats them in parallel prose | nothing, unless separate statements are wanted |
| Theorem 10.6 (ii), (iii), Corollary 10.8 (i) | stated in two forms (see the modelling choices) | nothing; Exercises E10.5, E10.6 still assume the eigenvector |
| Example 10.2 (i) | the saturation is stated for all extended-real bounds `a, b` (the book has `a ≤ b`, `a < +∞`, `b > −∞`) | nothing (generalization) |
| Exercise E10.7 | each node keeps only the standing hypotheses its proof uses (irreducible `A`, `1 < card ι`, positive left null vector `v̄` of `D − A`, `φ` smooth, `(0, 1)` slope-restricted, `φ 0 = 0`); items (i)–(v) drop, among `hn`, `v`, `hv`, `hvL`, `hφs`, `hφ0`, `hφ`, `hφa`, `hA`, those that are unused | nothing (more general) |
| Exercise E10.7 (iii) | the trajectories start at an arbitrary time `t₀` (`Ici t₀`), not at `0` | nothing (more general) |
| Exercise E10.8 | the positive definiteness of `Q` is a hypothesis `(Q * Q).PosDef` | derive it from `posDef_shiftedSqrtWeight` (`Q ≻ 0` for `a > 0`) |
| Corollary 10.4 | `iSup_oneSidedLipschitz_{hopfield,firingRate}Field`: `[Nonempty ι]` added (false for `n = 0`), no hypothesis `0 ≤ c` | nothing (`n ≥ 1`; more general in `c`) |
| Theorem 10.6 (i) | the weighted `ℓ₁`/`ℓ∞` bounds have no hypothesis `0 ≤ c`; the linear-activation equalities `oneSidedLipschitz_{hopfield,firingRate}Field_linear` assume `[Nonempty ι]` | nothing (`n ≥ 1`; more general in `c`) |
| Theorem 10.6 (ii), (iii) | no hypothesis `0 ≤ c` (zero slope) or `0 ≤ γ` (scalar case); the zero-slope infima need no `[Nonempty ι]`; the attained scalar bounds `exists_max_logNorm_weighted{L1,Linfty}_scalar_eq_of_isIrreducible` assume `[Nonempty ι]` | nothing |
| Remark 10.7 | `oneSidedLipschitz_hopfieldField_weightedL1_eq`, `oneSidedLipschitz_firingRateField_weightedLinfty_eq`: `[Nonempty ι]` added, no hypothesis `0 ≤ c` | nothing |
| Corollary 10.8 | no hypothesis `α(⌈A⌉_Mzr) < 1` in (i), (ii), and no `c > 0` in (ii): the bounds hold for every `A` | nothing (more general) |
| Exercise E10.4 (i) | no hypothesis `0 ≤ c` | nothing (more general) |
| Exercise E10.5 | no hypotheses `0 ≤ c`, `φᵢ` locally Lipschitz, and positive rate | nothing (more general) |
| Exercise E10.6 (ii) | no hypotheses `0 ≤ d_min` and `α(⌈A⌉_Mzr − d_min C) < 0` | nothing (more general) |
| Theorem 10.12 | the four continuous-time bounds have no hypotheses `γ > 0`, `c > 0` | nothing (more general) |
| Theorem 10.13 (ii) | the time-domain relations assume `C = γ I` and `ℓ > 0` only; the two `1`-Lipschitz relations add `P ≻ 0` (the standing assumption of the theorem, needed there), the two slope relations derive `P ⪰ 0` from the certificate; no hypotheses `γ > 0`, `ℓ < min(1, γ)`; `Λ ≻ 0` is not assumed (unused) | nothing |
| Theorem 10.13 (iii), (iv) | no hypothesis `γ > 0` (resp. `γ ≥ 0`) | nothing (more general) |
| Exercise E10.8 | `posDef_shiftedSqrtWeight` needs only `a > 0` (no symmetry, no `λ_max(A) ≤ a`); item (i) has no hypothesis `λ_max(A) < 0`; item (ii) has no hypothesis `λ_max(A) < 1` | nothing (more general) |
| Exercise E10.11 | (i) has no hypothesis `ℓ ∈ (0, 1)`; (iv) has no hypothesis `P ≻ 0` | nothing (more general) |
| Exercise E10.12 | (i) has no hypotheses `P ≻ 0`, `Λ ≻ 0`, `c > 0`; (ii) no `c > 0`; (iv) no `2/√3 ≤ β`, `β < √2` where unused | nothing (more general) |
| Exercise E10.13 | (ii) assumes `[Nonempty ι]` and not `0 ≤ c`; (iii) `worstCaseSet_nonempty` and `existsUnique_nearest_worstCaseSet` assume `[Nonempty ι]`; closedness and convexity of the set hold without hypotheses | nothing (`n ≥ 1`) |
| Theorem 10.14 (ii), (iii) | `sparseRate_pos` has no hypotheses `λ > 0`, `x⋆` feasible, `x⋆` minimizer; the local bounds of (ii), (iii) do not assume the rank condition on `H_E` | nothing (more general) |
| Remark 10.15 | no hypothesis `1 ≤ |E|` | nothing (more general) |
| Theorem 10.17 (ii), (iv) | no input Lipschitz constant `ℓ` and no boundedness of the input in `norm_sub_echo_le`, `echo_periodic`, `echo_const` | nothing (more general) |
| Corollary 10.18 | `lipschitzConstant_echoStateMap_le` takes no input norm | nothing |
| Remark 10.19 (ii) | `realSpectralRadius_leaky_of_nonneg` assumes `[Nonempty ι]`; `hasFadingMemory_of_nonneg` does not | nothing (`n ≥ 1`) |
| Remark 10.19 (iv) | no hypothesis `α(⌈A⌉_Mzr) < 1` | nothing (more general) |
| Exercise E10.18 (iv) | no `[Nonempty ι]` | nothing (more general) |
| Exercise E10.19 (i) | no hypotheses `ρᵢ < 1`, `ℓ₁ = 0` where unused | nothing (more general) |
| Exercise E10.20 | the echo map operator is continuous for every `ρ`, `ℓ` and every topological space `Z`; items (i)–(iii) have no hypothesis `ℓ ≥ 0` (and (i) no continuity of `ω`) | nothing (more general) |
| Exercise E10.14 | stated for an arbitrary index subset `S` (principal submatrix), not only for the blocks of a partition | nothing (generalization) |
| Exercise E10.3 | stated for any monotonic norm, plus a node for the diagonally weighted case | nothing |
| Theorem 10.20 (i) | `opNorm_directParametrization_lt` takes `hg : (diagonal (exp ∘ g)).PosDef` as an argument (the weighted Euclidean norm needs a proof term) | the hypothesis is always true; supply it by a lemma |
| Exercise E10.16 | the rate `β` is passed with `hβ : β ^ 2 = λ_max(…)` | nothing |
| Exercise E10.19 (i) | the layer norms are indexed by `ℕ` (`N k` on `Fin (d k) → ℝ`, `d 0` the input dimension); the mixed induced norms `ℓ_i` are upper-bound hypotheses; `ε`-weighted max norm written as an `iSup` over `Fin L` | nothing |
| Exercise E10.20 | the compact set `K` is a compact topological space `Z` with a homeomorphism `G : Z ≃ₜ Z`; the maximum norm is the sup norm of `C(Z, E)`; item (iv) assumes a metric on `Z` | nothing |

Modelling choices (no action needed unless the author disagrees):

- `ℝⁿ` is `ι → ℝ` for a finite index type `ι`.  The dissipation matrix is `C = diagonal c` with
  `c : ι → ℝ`: the book's diagonal `C ⪰ 0` is `0 ≤ c`, and `C ≻ 0` is `∀ i, 0 < c i` (on
  functions `0 < c` is not the pointwise strict order); `C = I_n` is `c = 1` and `C = γ I_n` is
  `c = fun _ => γ`.  In the Euclidean certificates, their relations and duality, and in
  `rate_le_dissipation_of_hopfield`, the dissipation vector is named `γ`, because `c` is the
  contraction rate there.
- Perron weights.  The `ctds:` nodes of Theorem 10.6 (ii), (iii) and Corollary 10.8 (i) keep the
  hypothesis "`M` irreducible" for the Metzler majorant `M`, as
  `(M - diagonal M.diag).IsIrreducible`, and conclude that a positive dominant left (resp. right)
  eigenvector exists and gives the attained bound.  They are proved from the more general `lem:`
  nodes `lem:neural-{zero-slope,scalar}-{Hopfield,firing-rate}-attained-of-eigenvector` and
  `lem:neural-Metzler-{Hopfield,firing-rate}-of-eigenvector`, which assume only a positive
  eigenvector for `α`, through Perron–Frobenius (`exists_pos_vecMul_eq_spectralAbscissa_smul`,
  `exists_pos_mulVec_eq_spectralAbscissa_smul`, `isIrreducible_diagonal_add_smul_sub_diagonal_diag`
  in `MatrixAlgebra/PerronFrobenius.lean`).
- The ReLU is `relu t = max 0 t`; its identity with the saturation `sat_{[0, +∞]}` is
  `relu_eq_saturation` (`ctds:fact:activation-functions:slope:relu-eq-saturation`).
- An activation class is quantified as `∀ i, SlopeRestricted dmin dmax (φ i)` over families
  `φ : ι → ℝ → ℝ`; the `1`-Lipschitz class is `∀ i, LipschitzWith 1 (φ i)`.  "Sup over the class"
  is an `iSup` over `φ` and the proof of membership.
- Strong infinitesimal contractivity with rate `c` is
  `N.oneSidedLipschitz univ f ≤ ((-c : ℝ) : EReal)`; strong contractivity of a map with factor
  `ℓ` is `N.lipschitzConstant univ T ≤ ENNReal.ofReal ℓ`.  The weighted Euclidean norm
  `‖·‖_{2,P^{1/2}}` is `VectorNorm.weightedEuclidean hP` (`√(xᵀPx)`).
- Reservoir theory (Theorem 10.17) is stated for a Banach state space `E` and a normed input space
  `V`, with solutions indexed by `ℤ`.  The echo of `u` is a solution on `ℤ` with bounded range;
  the echo state property says every bounded input in `𝒰` has an echo, and every solution bounded
  on `(-∞, 0]` equals it; fading memory carries the weights `w : ℕ → ℝ` (nonnegative, summable)
  and the bound `‖x_u(k) − x_v(k)‖ ≤ ∑_{j ≥ 0} w(j+1) ‖u(k−j−1) − v(k−j−1)‖`, so `w 0` is unused.
- The echo state network between normed spaces is `echoStateReservoir N NU …` on
  `WithVectorNorm N × WithVectorNorm NU`, so that the generic reservoir results apply in the norm
  of Corollary 10.18.
- The dual norm is new (`Contraction/Norms/Dual.lean`): the operator norm of `x ↦ xᵀy`.
- The Euclidean certificates are `(-fromBlocks …).PosSemidef` of the book's block matrices
  `⪯ 0`.
- The negative-slope leaky ReLU of Figure 10.1 is `leakyReLU (-β)`, with `β ∈ (0, 1]` as in
  Example 10.2 (iii).

## Overlaps with the rest of the library

- The continuous-time fields are defined through the discrete-time maps, as the fixed-point
  flow of Chapter 6 is defined through its map: `hopfieldField c A φ u x = -(diagonal c *ᵥ x) +
  hopfieldMap A φ u x`, and likewise for the firing-rate model.  The forward Euler identities
  `x + f(x) = (I - C) x + 𝒯(x)` (`add_hopfieldField`, `add_firingRateField`) play the role of
  the forward-backward step lemma of Chapter 8.
- Systems are written with the library constructors: a network vector field `f` is the
  system `ContinuousSystem.timeInvariant (fun z _ => f z) fun _ _ => ()`, and a network map
  `T` is `DiscreteSystem.timeInvariant (fun z _ => T z) fun _ _ => ()`; there is no
  chapter-specific wrapper.
- `SlopeRestricted`, `SlopeRestricted.le` and `slopeRestricted_const_mul` moved from
  `Lure/Defs.lean` to `Activation.lean` (labels kept; `lem:lure-slopeRestricted-*` became
  `lem:slopeRestricted-*`).
- Activation functions reuse `saturation`/`symmetricSaturation`, `softThreshold`, `prox`, and the
  `tanh` facts of `Analysis/SpecialFunctions/Tanh.lean`; the incremental multiplier of the
  elementwise prox uses `Lure.isIncrMultiplier_elementwise_lipschitz_monotone`.
- Symmetric bilinear forms use Mathlib's `Matrix.IsSymm.dotProduct_mulVec_comm` (three local
  copies removed); secant slopes of slope-restricted maps use `slopeRestricted_iff_secant`; the
  increments of the Hopfield and firing-rate fields are `hopfieldField_sub`, `firingRateField_sub`
  (`Vertices.lean`) only; near-optimal weighted `ℓ∞` norms are `exists_opNorm_weightedLinfty_le`
  only.
