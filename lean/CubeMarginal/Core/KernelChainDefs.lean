-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.KernelLineDefs

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CubeMarginal

/-- The end points `b_j = 1 - (31/32)^j` of the chain. -/
def chainPoint (j : ℕ) : ℝ := 1 - (31 / 32 : ℝ) ^ j

/-- The one-dimensional law. With probability one half all four points agree and are uniform.
Otherwise an interval is chosen with weight its length over four among the central interval
`[-1/32, 1/32]`, the intervals `[b_j, b_{j+2}]` and their negatives, and the four points
follow the law of that interval. -/
def lineLaw : Measure (Four ℝ) :=
  (2 : ℝ≥0∞)⁻¹ • (unitProb.map fun x => (x, x, x, x)) +
    (2 : ℝ≥0∞)⁻¹ •
      (ENNReal.ofReal (chainPoint 1 / 2) • segLaw (-chainPoint 1) (chainPoint 1) +
        (Measure.sum fun j : ℕ => ENNReal.ofReal ((chainPoint (j + 2) - chainPoint j) / 4) •
          segLaw (chainPoint j) (chainPoint (j + 2))) +
        Measure.sum fun j : ℕ => ENNReal.ofReal ((chainPoint (j + 2) - chainPoint j) / 4) •
          segLaw (-chainPoint (j + 2)) (-chainPoint j))

end CubeMarginal
