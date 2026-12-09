# Plan: convex analysis — rework needed

`Analysis/ConvexAnalysis/` (subdifferentials, the proximal operator, cocoercivity of convex
gradients) was written quickly as support for proximal gradient dynamics and needs a rework before
it is part of the library proper.

Remaining work only; done items are removed.

## Known issues

| Issue | What is needed |
|---|---|
| No blueprint nodes | nodes for the definitions and main results |
| `ConvexOn.baillon_haddad` is not readable to a control theorist | rename to `ConvexOn.cocoercive_gradient`, keeping "Baillon–Haddad theorem" in the docstring title; rename `BaillonHaddad.lean` to match |
| No projection onto a closed convex set | define it as `prox` of the indicator `C.convexIndicator` (closed convex proper by `isClosedConvexProper_convexIndicator`) and prove it is the nearest point of `C` |
| `prox` is total, with the junk value `v` when no minimizer exists | check that every result states its hypotheses so the junk value never matters |
