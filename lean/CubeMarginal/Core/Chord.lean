-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CubeMarginal

/-! # Log-concave functions over a segment -/

variable {k : ℕ}

/-- Mass of the section at `s`. -/
def lineMass (q : ℝ × Vec k → ℝ) (s : ℝ) : ℝ := ∫ y, q (s, y)

/-- Normalized section at `s`. -/
def lineFiber (q : ℝ × Vec k → ℝ) (s : ℝ) (y : Vec k) : ℝ := q (s, y) / lineMass q s

def lineLog (q : ℝ × Vec k → ℝ) (s : ℝ) : ℝ := Real.log (lineMass q s)

/-- The midpoint defect on `[0,1]`. -/
def lineGamma (q : ℝ × Vec k → ℝ) : ℝ := lineLog q (1 / 2) - (lineLog q 0 + lineLog q 1) / 2

/-- The bound for the total curvature on `[0,1]` by the two outer secants. -/
def lineTau (q : ℝ × Vec k → ℝ) : ℝ := lineLog q 0 - lineLog q (-1) + (lineLog q 1 - lineLog q 2)

/-- A log-concave function with positive masses near `[-1,2]`. -/
structure LineData (q : ℝ × Vec k → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ q z
  measurable : Measurable q
  logConcave : LogConcave q
  integrable : Integrable q
  positive : ∃ η : ℝ, 0 < η ∧ ∀ s ∈ Ioo (-1 - η) (2 + η), 0 < lineMass q s

/-- The comparison of the sections at `0`, `1/2` and `1`, with an absolute constant.
These are the bounds (5.1) and (5.2) of the paper in integrated form. -/
structure ChordBounds (C : ℝ) (q : ℝ × Vec k → ℝ) : Prop where
  first : frobSq (matLog (cov (lineFiber q 0)) - matLog (cov (lineFiber q 1))) ≤
    C * chordCost (lineGamma q) (lineTau q)
  second : frobSq (matLog (cov (lineFiber q 0)) + matLog (cov (lineFiber q 1)) -
      (2 : ℝ) • matLog (cov (lineFiber q (1 / 2)))) ≤
    (C * Real.exp (C * lineTau q) * defect (lineGamma q)) ^ 2
  means : ∀ R : ℝ, 0 ≤ R → (∀ v, quad (cov (lineFiber q 0)) v ≤ R * sqNorm v) →
    sqNorm (mean (lineFiber q 0) + mean (lineFiber q 1) -
      (2 : ℝ) • mean (lineFiber q (1 / 2))) ≤
    R * (C * Real.exp (C * lineTau q) * defect (lineGamma q)) ^ 2

end CubeMarginal
