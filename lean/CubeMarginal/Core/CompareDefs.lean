-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Chord

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CubeMarginal

/-! # The comparison on the random chord (Section 5) -/

/-- A law with normalized section coordinates, a chord law and all its hypotheses. -/
structure Setup {d k : ℕ} (p₀ C₀ : ℝ) (p : Vec d × Vec k → ℝ) (r ε : ℝ)
    (π : Measure (Vec d × Vec d)) : Prop where
  exponent : 2 < p₀ ∧ p₀ ≤ 3
  constant : 0 < C₀
  regular : Regular p r
  nonneg : 0 ≤ ε
  lower : ∀ x ∈ box d r, -ε ≤ logRatio p x
  normalized : ∀ i j, (∫ x, matLog (cov (fiber p x)) i j ∂cubeProb d) = 0
  chord : ChordLaw p₀ C₀ d π
  /-- The bounds (5.1) and (5.2) along every chord inside the open cube. -/
  bounds : ∀ a b : Vec d, (∀ s ∈ Icc (-2 : ℝ) 2, a + s • (b - a) ∈ openCube d) →
    (frobSq (matLog (cov (fiber p a)) - matLog (cov (fiber p b))) ≤
      C₀ * chordCost (logRatio p (mid (a, b)) - (logRatio p a + logRatio p b) / 2)
        (4 * (logRatio p a + ε))) ∧
    (frobSq (matLog (cov (fiber p a)) + matLog (cov (fiber p b)) -
        (2 : ℝ) • matLog (cov (fiber p (mid (a, b))))) ≤
      (C₀ * Real.exp (C₀ * (logRatio p a + ε)) *
        defect (logRatio p (mid (a, b)) - (logRatio p a + logRatio p b) / 2)) ^ 2) ∧
    ∀ R : ℝ, 0 ≤ R → (∀ v, quad (cov (fiber p a)) v ≤ R * sqNorm v) →
      sqNorm (mean (fiber p a) + mean (fiber p b) - (2 : ℝ) • mean (fiber p (mid (a, b)))) ≤
        R * (C₀ * Real.exp (C₀ * (logRatio p a + ε)) *
          defect (logRatio p (mid (a, b)) - (logRatio p a + logRatio p b) / 2)) ^ 2

/-- The largest eigenvalue of the conditional covariance. -/
def topVar {d k : ℕ} (p : Vec d × Vec k → ℝ) (x : Vec d) : ℝ :=
  ⨆ v : {v : Vec k // sqNorm v = 1}, quad (cov (fiber p x)) v

/-- The exceptional set of large conditional variance or large density. -/
def badSet {d k : ℕ} (p : Vec d × Vec k → ℝ) : Set (Vec d) :=
  {x | Real.exp 2 < topVar p x ∨ 1 < logRatio p x}

end CubeMarginal
