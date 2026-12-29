-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

/-- The gauge of `B` minus one on the four faces of the square, `σ(e_i + z e_j)`. The index
`(i, true)` belongs to the sign `+`. -/
def faceGauge (B : Set (Vec 2)) (p : Fin 2 × Bool) (z : ℝ) : ℝ :=
  gauge B ((if p.2 then (1 : ℝ) else -1) •
    (Pi.single p.1 1 + z • Pi.single (1 - p.1) 1 : Vec 2)) - 1

/-- Mean over `[-1,1]`. -/
def lineMean (f : ℝ → ℝ) : ℝ := (∫ z in (-1 : ℝ)..1, f z) / 2

/-- The curvature cost of a face. -/
def faceCost (B : Set (Vec 2)) (p : Fin 2 × Bool) : ℝ :=
  lineMean fun z => (3 * z ^ 2 - 1) * faceGauge B p z

/-- The slope of a face. -/
def faceSlope (B : Set (Vec 2)) (p : Fin 2 × Bool) : ℝ :=
  15 / 2 * lineMean fun z => z * (1 - z ^ 2) * faceGauge B p z

/-- The size of the four gauge functions. -/
def faceSize (B : Set (Vec 2)) : ℝ := ∑ p, lineMean fun z => |faceGauge B p z|

/-- Squares `(1-δ)Q ⊂ B ⊂ (1+δ)Q`. -/
def NearSquare (δ : ℝ) (B : Set (Vec 2)) : Prop :=
  ConvexBody B ∧ (1 - δ) • cube 2 ⊆ B ∧ B ⊆ (1 + δ) • cube 2

end CubeMarginal
