-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CubeMarginal

/-! # Laws of two pairs with the same sum -/

/-- Four points `(x, y, u, v)`. -/
abbrev Four (E : Type) := E × E × E × E

namespace Four
variable {E : Type}
def x (z : Four E) : E := z.1
def y (z : Four E) : E := z.2.1
def u (z : Four E) : E := z.2.2.1
def v (z : Four E) : E := z.2.2.2
/-- Exchange the first two points. -/
def swap (z : Four E) : Four E := (z.2.1, z.1, z.2.2.1, z.2.2.2)
/-- Exchange the two pairs. -/
def flip (z : Four E) : Four E := (z.2.2.1, z.2.2.2, z.1, z.2.1)
end Four

/-- The uniform probability on `(-1,1)`. -/
def unitProb : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Ioo (-1 : ℝ) 1)

/-- Bounded measurable functions on the interval. -/
def GoodFun (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ B : ℝ, ∀ x, |f x| ≤ B

/-- The one-dimensional law of Lemma 3.1, with spectral gap `κ`. The points `x, y` are the
ends of the chord, and `u, v` are resampled with the same sum. -/
structure LineLaw (κ : ℝ) (Q : Measure (Four ℝ)) : Prop where
  prob : IsProbabilityMeasure Q
  fst : Q.map Four.x = unitProb
  swap : Q.map Four.swap = Q
  flip : Q.map Four.flip = Q
  sum : ∀ᵐ z ∂Q, z.x + z.y = z.u + z.v
  chord : ∀ᵐ z ∂Q, ∀ s ∈ Icc (-2 : ℝ) 2, z.x + s * (z.y - z.x) ∈ Ioo (-1 : ℝ) 1
  mid_le : Q.map (fun z => (z.x + z.y) / 2) ≤ (2 : ℝ≥0∞) • unitProb
  /-- The operator from `x` to `y` is positive. -/
  pos_y : ∀ f, GoodFun f → 0 ≤ ∫ z, f z.x * f z.y ∂Q
  /-- The operator from `x` to `u` is positive. -/
  pos_u : ∀ f, GoodFun f → 0 ≤ ∫ z, f z.x * f z.u ∂Q
  /-- The gap of `I - T` off constants. -/
  gap_const : ∀ f, GoodFun f →
    κ * ∫ x, (f x - ∫ y, f y ∂unitProb) ^ 2 ∂unitProb ≤ ∫ z, (f z.x - f z.y) ^ 2 ∂Q
  /-- The gap of `I + T - 2S` off affine functions. -/
  gap_affine : ∀ f, GoodFun f →
    κ * ∫ x, (f x - (∫ y, f y ∂unitProb) - 3 * (∫ y, y * f y ∂unitProb) * x) ^ 2 ∂unitProb ≤
      ∫ z, (f z.x + f z.y - f z.u - f z.v) ^ 2 ∂Q
  /-- The mean drift from `x` to the midpoint. -/
  drift : ∃ h : ℝ → ℝ, Measurable h ∧ (∀ x, h (-x) = -h x) ∧ (∀ x, |h x| ≤ 1) ∧
    (∀ x ∈ Ico (0 : ℝ) 1, -h x ≤ 2 * x * (1 - x ^ 2)) ∧
    ∀ f, GoodFun f → (∫ z, f z.x * ((z.x + z.y) / 2 - z.x) ∂Q) = ∫ x, f x * h x ∂unitProb

/-- The product law in dimension `d`, one independent copy for each coordinate. -/
def productLaw (d : ℕ) (Q : Measure (Four ℝ)) : Measure (Four (Vec d)) :=
  (Measure.pi fun _ : Fin d => Q).map fun w =>
    (fun i => (w i).x, fun i => (w i).y, fun i => (w i).u, fun i => (w i).v)

/-- The law in dimension `d`, with spectral gap `κ`. -/
structure SpaceLaw (κ : ℝ) (d : ℕ) (Q : Measure (Four (Vec d))) : Prop where
  prob : IsProbabilityMeasure Q
  fst : Q.map Four.x = cubeProb d
  swap : Q.map Four.swap = Q
  flip : Q.map Four.flip = Q
  sum : ∀ᵐ z ∂Q, z.x + z.y = z.u + z.v
  chord : ∀ᵐ z ∂Q, ∀ s ∈ Icc (-2 : ℝ) 2, z.x + s • (z.y - z.x) ∈ openCube d
  mid_le : Q.map (fun z => (1 / 2 : ℝ) • (z.x + z.y)) ≤ (2 : ℝ≥0∞) ^ d • cubeProb d
  gap_const : ∀ f : Vec d → ℝ, Measurable f → BoundedOnCube f →
    κ * ∫ x, (f x - ∫ y, f y ∂cubeProb d) ^ 2 ∂cubeProb d ≤ ∫ z, (f z.x - f z.y) ^ 2 ∂Q
  gap_affine : ∀ (m : ℕ) (f : Vec d → Vec m), Measurable f →
    (∀ j, BoundedOnCube fun x => f x j) →
    κ * ∫ x, sqNorm (f x - affProj f x) ∂cubeProb d ≤
      ∫ z, sqNorm (f z.x + f z.y - f z.u - f z.v) ∂Q

end CubeMarginal
