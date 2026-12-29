-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.KernelDefs

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CubeMarginal

/-- The uniform probability on `[a,b]`. -/
def segProb (a b : ℝ) : Measure ℝ := (ENNReal.ofReal (b - a))⁻¹ • volume.restrict (Icc a b)

/-- Two independent uniform points of `[a,b]`, and a second pair with the same sum, uniform on
the segment of `[a,b]²` cut out by the sum. The third coordinate `w` of the source is uniform
on `[0,1]`. -/
def segLaw (a b : ℝ) : Measure (Four ℝ) :=
  ((segProb a b).prod ((segProb a b).prod (segProb 0 1))).map fun t =>
    let σ := t.1 + t.2.1
    let lo := max a (σ - b)
    let hi := min b (σ - a)
    (t.1, t.2.1, lo + t.2.2 * (hi - lo), σ - (lo + t.2.2 * (hi - lo)))

end CubeMarginal
