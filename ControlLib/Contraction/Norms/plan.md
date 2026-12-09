# Plan: Contraction theory — norms, log norms and pairings

Remaining work for `Contraction/Norms/` outside the book chapters tracked in `CTDS/` (chapter 3,
norms; chapter 4, one-sided Lipschitz maps: see `CTDS/map/chapter03.md`, `CTDS/map/chapter04.md`).
Status: ✗ missing (easy / med / hard).

| Result | Status | Where / what is needed |
|---|---|---|
| `HasJacobianAt` on `EuclideanSpace`: `HasFDerivAt f (toEuclideanCLM A) x` ⟺ `HasJacobianAt (ofLp ∘ f ∘ toLp) A (ofLp x)` | ✗ easy | for the linearization theorems (`Stability/Continuous/Linearization.lean`) |
| One-sided Lipschitz but not Lipschitz: `1/√x` on `(0, 1)` | ✗ easy | optional example (`-x - x³` is done, `Examples/Lipschitz.lean`) |
