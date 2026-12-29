-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace CubeMarginal.Inputs

/-- An isotropic log-concave probability density: mean zero, covariance the identity. -/
structure Isotropic {n : ℕ} (f : Vec n → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  measurable : Measurable f
  logConcave : LogConcave f
  mass : (∫ x, f x) = 1
  mean_zero : mean f = 0
  cov_one : cov f = 1

/-- Squared Euclidean length of the gradient. -/
def gradSq {n : ℕ} (b : Vec n → ℝ) (x : Vec n) : ℝ :=
  ∑ i, (fderiv ℝ b x (Pi.single i 1)) ^ 2

/-- **Song and Zhang, arXiv:2610.01447v3, Theorem 6.1.** One absolute constant bounds the
Poincaré constant of every isotropic log-concave probability in every dimension. It is
only used for bounded smooth functions with bounded gradient. -/
def SongZhang : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : Vec n → ℝ), Isotropic f →
    ∀ b : Vec n → ℝ, ContDiff ℝ ∞ b → (∃ B : ℝ, ∀ x, |b x| ≤ B ∧ gradSq b x ≤ B) →
      (∫ x, (b x - ∫ y, b y * f y) ^ 2 * f x) ≤ C * ∫ x, gradSq b x * f x

end CubeMarginal.Inputs
