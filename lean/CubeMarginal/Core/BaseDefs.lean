-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CubeMarginal

/-- The density proportional to `e^u` on the cube. -/
def tiltDensity {d : ℕ} (u : Vec d → ℝ) (x : Vec d) : ℝ :=
  (cube d).indicator (fun x => Real.exp (u x)) x / ∫ y in cube d, Real.exp (u y)

end CubeMarginal
