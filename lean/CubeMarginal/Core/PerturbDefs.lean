-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CubeMarginal

/-- Mean vector of a probability. -/
def lawMean {k : ℕ} (ν : Measure (Vec k)) : Vec k := fun i => ∫ y, y i ∂ν

/-- Covariance matrix of a probability. -/
def lawCov {k : ℕ} (ν : Measure (Vec k)) : Mat k :=
  Matrix.of fun i j => ∫ y, (y i - lawMean ν i) * (y j - lawMean ν j) ∂ν

/-- A log-concave probability density with all moments. -/
structure FiberDensity {k : ℕ} (f : Vec k → ℝ) : Prop where
  nonneg : ∀ y, 0 ≤ f y
  measurable : Measurable f
  logConcave : LogConcave f
  mass : (∫ y, f y) = 1

end CubeMarginal
