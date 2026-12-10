# Plan: Contraction theory — gradient systems

Contraction of gradient, saddle-point, primal-dual and proximal dynamics: chapter 8 of the book,
planned and tracked in `CTDS/chapter08.md`.  Statements about solutions are made on
`ContinuousSystem` and its trajectories.  The convex-analysis tools these files use
(subdifferentials, proximal operators, Moreau envelopes, smoothness) live in
`Analysis/ConvexAnalysis/`; Nash equilibria of games live in `Interconnection/Games.lean`, since
their proofs are the Network Contraction Theorem.

| File | Holds | Status |
|---|---|---|
| `GradientFlow.lean` | the negative gradient flow `ẋ = -∇E(x)`: contraction under strong convexity, the dissipation identity, convergence to the minimizer (§8.3.1, Corollary 8.5) | drafted (statements with `sorry`) |
| `SaddleFlow.lean` | the saddle field of a convex–concave `L`: contraction and convergence to the saddle point (§8.3.2) | drafted (statements with `sorry`) |
| `PrimalDual.lean` | primal-dual dynamics: as a two-time-scale interconnection (Corollary 7.13, moved from `Interconnection/TwoTimescale.lean`), and the primal-dual field of an equality-constrained problem on `WithLp 2 (X × Λ)` (§8.3.3, Exercise E8.8) | Corollary 7.13 done; chapter 8 drafted (statements with `sorry`) |
| `ProximalGradient.lean` | curves following `ẋ = w(t) - x` (foundations); the proximal-gradient field: well-posedness, equilibria, energy dissipation, the nonexpansive fixed-point representation, convergence and rates, the forward–backward iteration, and the convergence hierarchy (§8.4.2) | drafted (statements with `sorry`) |
| `ProximalAugmentedLagrangian.lean` | the proximal augmented Lagrangian and its primal-dual field (§8.4.3, Exercise E8.15): the augmented saddle operator and its common weight, equilibria as KKT pairs, contraction in the weighted norm, inequality constraints | drafted (statements with `sorry`) |
| `ParametricOptimization.lean` | parametric optimization: parameter sensitivity and equilibrium tracking for a uniformly contracting family, and the parameter Lipschitz bounds of the unconstrained, composite, saddle, equality-constrained and proximal augmented Lagrangian dynamics (§8.6, Exercise E8.17) | drafted (statements with `sorry`) |

The two encodings of primal-dual dynamics (`Λ × X` with the sup norm in Corollary 7.13,
`WithLp 2 (X × Λ)` in chapter 8) sit side by side in `PrimalDual.lean` until the reorganization
after chapter 10 unifies them.
