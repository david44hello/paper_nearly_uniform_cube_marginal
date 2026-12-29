-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Chord

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal

namespace CubeMarginal

variable {k : ℕ}

/-- A smooth uniformly convex potential on the line times the section space, with
bounded Hessian. The Hessian bounds are written along lines. -/
structure SmoothPotential (V : ℝ × Vec k → ℝ) (α β : ℝ) : Prop where
  alpha_pos : 0 < α
  le : α ≤ β
  smooth : ContDiff ℝ ∞ V
  lower : ∀ z w : ℝ × Vec k, α * (w.1 ^ 2 + sqNorm w.2) ≤
    iteratedDeriv 2 (fun t : ℝ => V (z + t • w)) 0
  upper : ∀ z w : ℝ × Vec k, iteratedDeriv 2 (fun t : ℝ => V (z + t • w)) 0 ≤
    β * (w.1 ^ 2 + sqNorm w.2)

/-- The weight of a potential. -/
def expPot (V : ℝ × Vec k → ℝ) (z : ℝ × Vec k) : ℝ := Real.exp (-V z)

/-- The curvature `-ℓ''` of the log mass. -/
def curvature (V : ℝ × Vec k → ℝ) (s : ℝ) : ℝ := -deriv (deriv (lineLog (expPot V))) s

/-- The length `∫ √(-ℓ'')` on `[a,b]`. -/
def curveLength (V : ℝ × Vec k → ℝ) (a b : ℝ) : ℝ := ∫ s in a..b, Real.sqrt (curvature V s)

/-- A coupling of two probabilities. -/
structure Coupling (π : Measure (Vec k × Vec k)) (μ ν : Measure (Vec k)) : Prop where
  fst : π.map Prod.fst = μ
  snd : π.map Prod.snd = ν

end CubeMarginal
