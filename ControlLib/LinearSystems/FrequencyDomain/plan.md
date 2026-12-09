# Plan: Frequency-Domain Control Theory

Roadmap for the `ControlLib/LinearSystems/FrequencyDomain` track.

Primary references are Karl J. Åström & Richard M. Murray, *Feedback Systems: An Introduction
for Scientists and Engineers*, and Kemin Zhou, John C. Doyle & Keith Glover, *Robust and Optimal
Control*, alongside João P. Hespanha, *Linear Systems Theory* (2nd ed.) for the state-space
stability bridges.

## Directory structure

```
ControlLib/LinearSystems/FrequencyDomain/
  Defs.lean                 Hurwitz polynomials, properness, Nyquist curve, return difference,
                            Nyquist integrand, encirclement counts (CCW & CW)
  LogDeriv.lean             Polynomial logarithmic derivative, derivative on D-contour, radius
  SemicircleIntegral.lean   Vanishing of the outer semicircular Nyquist contour integral as R → ∞
  ImagAxisIntegral.lean     Logarithmic derivative antiderivative and imaginary-axis limit I_ω → ±∞
  PhaseLift.lean            Continuous factor phase lifts, polar factorization, asymptotic limits
  Criterion.lean            Main rational Nyquist stability criteria (CCW, CW, strictly proper,
                            open-loop stable, real conjugate symmetry) and continuous phase lift
  Margins.lean              Small-gain stability, gain margin theorem, coprime RHP cancellation
  StateSpace.lean           Weinstein–Aronszajn transfer bridge for ContinuousLTI, Hurwitz ↔
                            charpoly equivalence, and closed-loop exponential decay
  Examples.lean             Verified rational and state-space ContinuousLTI stability examples
  ArgumentPrinciple.lean    General Cauchy argument principle and Rouché's theorem (planned)
  Indentation.lean          Indented D-contour at the origin for Type-1 / integrator plants (planned)
  TimeDelay.lean            Infinite-dimensional delay-system stability with e^{-s τ} (planned)
```

## Milestone 1 (this track): Rational Nyquist Criterion & State-Space Bridge

- Complete self-contained D-contour proof of the rational Nyquist stability criterion via explicit
  logarithmic derivative decomposition (`SemicircleIntegral`, `ImagAxisIntegral`), avoiding any
  black-box external residue theorem.
- Continuous phase-lift formulation (`PhaseLift`, `nyquist_phase_lift`) matching topological winding
  numbers without invoking unbundled winding-number machinery.
- Bridge `LinearSystems.ContinuousLTI` and `LinearSystems.IsHurwitz` via
  `Matrix.det_add_mul` (`StateSpace.lean`), yielding closed-loop exponential state decay via
  `IsHurwitz.exists_norm_toEuclideanCLM_exp_le`.
- Classical gain-margin and small-gain robustness results (`Margins.lean`).

## Milestone 2 (planned follow-ups)

- `ArgumentPrinciple.lean`: General Cauchy argument principle and Rouché's theorem on circles and
  rectangles in `ℂ`.
- `Indentation.lean`: Small-semicircle indentation around poles at `s = 0` (Type-1 integrator systems).
- `TimeDelay.lean`: Extension of the small-gain and Nyquist criteria to time-delay plants
  `L(s) e^{-s τ}` (`τ ≥ 0`).
