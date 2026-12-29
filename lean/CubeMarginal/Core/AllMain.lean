-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.Main
public import CubeMarginal.Core.BodiesLaw
public import CubeMarginal.Core.BodiesShear
public import CubeMarginal.Core.BodiesTransfer
public import CubeMarginal.Core.BallsMain
public import CubeMarginal.Core.AlignMain
public import CubeMarginal.Core.SkewMain

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

/-- All five theorems from the inequality of Song and Zhang. -/
theorem all_theorems (hSZ : Inputs.SongZhang) :
    Theorem11 ∧ Theorem12 ∧ Theorem13 ∧ Theorem81 ∧ Theorem91 :=
  have h := transfer_of_lift (lift hSZ)
  ⟨lift hSZ, h, skew_of_transfer h, balls_of_transfer h, alignment_of_transfer h⟩

end CubeMarginal
