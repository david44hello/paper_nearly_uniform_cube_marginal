-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Definitions
public import CubeMarginal.Inputs.Published

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CubeMarginal

/-! # Notation for the proofs -/

/-- Squared Frobenius norm. -/
def frobSq {k : ℕ} (A : Mat k) : ℝ := ∑ i, ∑ j, A i j ^ 2

theorem sqNorm_nonneg {m : ℕ} (v : Vec m) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_sqNorm (m : ℕ) : Continuous (sqNorm : Vec m → ℝ) := by
  unfold sqNorm; fun_prop

/-- The quadratic form `vᵀ A v`. -/
def quad {k : ℕ} (A : Mat k) (v : Vec k) : ℝ := ∑ i, ∑ j, v i * A i j * v j

/-- The matrix logarithm of a symmetric positive definite matrix. -/
def matLog {k : ℕ} (A : Mat k) : Mat k := cfc Real.log A

/-- The function `B(v) = v log²(e + 1/v)`, zero at zero. -/
def defect (v : ℝ) : ℝ := v * Real.log (Real.exp 1 + 1 / v) ^ 2

/-- The cost `γ log(1 + τ/(2γ))` of a chord, zero at `γ = 0`. -/
def chordCost (γ τ : ℝ) : ℝ := γ * Real.log (1 + τ / (2 * γ))

/-- The open cube of half side `r`. -/
def box (d : ℕ) (r : ℝ) : Set (Vec d) := {x | ∀ i, |x i| < r}

/-- A log-concave function whose marginal is positive on a cube larger than `Q`.
The total mass is arbitrary. -/
structure Regular {d k : ℕ} (p : Vec d × Vec k → ℝ) (r : ℝ) : Prop where
  one_lt : 1 < r
  nonneg : ∀ z, 0 ≤ p z
  measurable : Measurable p
  logConcave : LogConcave p
  even : ∀ z, p (-z) = p z
  integrable : Integrable p
  positive : ∀ x ∈ box d r, 0 < marginal p x

/-- An even concave function on a cube larger than `Q`, of uniform mean zero, above `-ε`. -/
structure EvenProfile {d : ℕ} (u : Vec d → ℝ) (ε r : ℝ) : Prop where
  one_lt : 1 < r
  nonneg : 0 ≤ ε
  concave : ConcaveOn ℝ (box d r) u
  even : ∀ x ∈ box d r, u (-x) = u x
  mean_zero : (∫ x, u x ∂cubeProb d) = 0
  lower : ∀ x ∈ box d r, -ε ≤ u x

/-- The number `Δ` of a function. -/
def deltaOf {d : ℕ} (u : Vec d → ℝ) : ℝ := -∫ x, score x * u x ∂cubeProb d

/-- The projection of `f` onto affine functions in `L²` of the uniform probability on the
cube. The coordinates have variance `1/3`. -/
def affProj {d m : ℕ} (f : Vec d → Vec m) (x : Vec d) : Vec m :=
  fun j => (∫ y, f y j ∂cubeProb d) + ∑ i, 3 * (∫ y, y i * f y j ∂cubeProb d) * x i

/-- The midpoint of a pair. -/
def mid {d : ℕ} (z : Vec d × Vec d) : Vec d := (1 / 2 : ℝ) • (z.1 + z.2)

/-- Boundedness on the open cube. -/
def BoundedOnCube {d : ℕ} (f : Vec d → ℝ) : Prop := ∃ B : ℝ, ∀ x ∈ openCube d, |f x| ≤ B

/-- The properties of the law of the random chord in Lemma 3.1, with exponent `p₀ > 2`. -/
structure ChordLaw (p₀ C : ℝ) (d : ℕ) (π : Measure (Vec d × Vec d)) : Prop where
  prob : IsProbabilityMeasure π
  fst : π.map Prod.fst = cubeProb d
  symm : π.map Prod.swap = π
  chord : ∀ᵐ z ∂π, ∀ s ∈ Icc (-2 : ℝ) 2, z.1 + s • (z.2 - z.1) ∈ openCube d
  mid_le : ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ π.map mid ≤ M • cubeProb d
  poincare : ∀ f : Vec d → ℝ, Measurable f → BoundedOnCube f →
    (∫ x, (f x - ∫ y, f y ∂cubeProb d) ^ 2 ∂cubeProb d) ≤ C * ∫ z, (f z.1 - f z.2) ^ 2 ∂π
  affine : ∀ (m : ℕ) (f : Vec d → Vec m), Measurable f → (∀ j, BoundedOnCube fun x => f x j) →
    ∀ p : ℝ, p = 2 ∨ p = p₀ →
      (∫ x, sqNorm (f x - affProj f x) ^ (p / 2) ∂cubeProb d) ≤
        C * ∫ z, sqNorm (f z.1 + f z.2 - (2 : ℝ) • f (mid z)) ^ (p / 2) ∂π
  defect_le : ∀ u : Vec d → ℝ, ConcaveOn ℝ (openCube d) u → BoundedOnCube u →
    (∫ z, (u (mid z) - (u z.1 + u z.2) / 2) ∂π) ≤ 2 * deltaOf u

end CubeMarginal
