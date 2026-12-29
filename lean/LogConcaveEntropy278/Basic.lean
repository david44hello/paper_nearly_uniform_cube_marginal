-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Prerequisites

@[expose] public section
noncomputable section
open MeasureTheory

namespace LogConcaveEntropy278

/-- Differential entropy in nats. Use with integrable log-density weighted by the law. -/
def entropy {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : ℝ :=
  -(∫ x, f x * Real.log (f x) ∂μ)

/-- A density and the finiteness conditions for real-valued entropy. -/
structure Law {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : X → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  integrable : Integrable f μ
  mass : (∫ x, f x ∂μ) = 1
  logInt : Integrable (fun x => f x * Real.log (f x)) μ

/-- Cube deficit using a covariance matrix, in the sign convention positive near a cube. -/
def gap {ι : Type*} [Fintype ι] [DecidableEq ι] (h : ℝ) (C : Matrix ι ι ℝ) : ℝ :=
  2 * h - (Fintype.card ι : ℝ) * Real.log 12 - Real.log C.det

end LogConcaveEntropy278
