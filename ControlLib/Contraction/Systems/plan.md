# Plan: Contraction theory — contracting systems

Remaining work for `Contraction/Systems/` outside chapter 4 of the book, which is tracked in
`CTDS/chapter04.md` and mapped in `CTDS/map/chapter04.md` (well-posedness, grades of
contractivity, Jacobian tests, the worked certificates).  Statements about solutions are made on
`ContinuousSystem` / `DiscreteSystem` and their trajectories.  Status: ✗ missing (easy / med /
hard).

| Result | Status | Where / what is needed |
|---|---|---|
| Comparison with an approximate trajectory `z`: forcing `‖F(s, z(s)) - ż(s)‖` | ✗ med | generalizes the displacement bound `IsTrajectoryOn.norm_sub_le_integral_exp_integral` (the book's exercise) |
| Forward completeness on a closed forward-invariant convex set | ✗ hard | the proof of Theorem 4.10(iii), with local existence in the set assumed (the book's remark only) |
| Nagumo forward invariance for a time-varying input | ✗ med | generalize `ContinuousSystem.nagumo` (`Systems/Continuous.lean`) to `F(t, x)` continuous in `t`, locally Lipschitz in `x`; tech debt in `CTDS/map/chapter04.md` (Example 4.24 uses a field-specific Grönwall penalty) |
| Speed bound `‖F(x(t))‖ ≤ e^{-c(t-s)} ‖F(x(s))‖`, any norm | ✗ med | contraction bound applied to `x` and its time shift |
| Averaged estimate: `D⁺‖x - y‖ ≤ (∫₀¹ μ(DF(t, y + α(x - y))) dα) ‖x - y‖` | ✗ med | optional; integral form of the mean value theorem |
| Molecule sequestered by `n` substrates | ✗ med | weighted ℓ¹, Metzler certificate (book ed. 1 example) |
