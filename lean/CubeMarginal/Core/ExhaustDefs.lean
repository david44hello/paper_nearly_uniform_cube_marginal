-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace CubeMarginal

variable {d k : ℕ}

/-- The law restricted to the base `sQ` and rescaled to `Q`. -/
def restrictBase (s : ℝ) (p : Vec d × Vec k → ℝ) (z : Vec d × Vec k) : ℝ :=
  (openCube d ×ˢ (univ : Set (Vec k))).indicator (fun w => p (s • w.1, w.2)) z /
    ∫ w in openCube d ×ˢ (univ : Set (Vec k)), p (s • w.1, w.2)

end CubeMarginal
