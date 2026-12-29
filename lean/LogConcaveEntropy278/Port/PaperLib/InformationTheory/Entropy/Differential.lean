module
-- Adapted from formal-papers da9b15ab8c97, module PaperLib.InformationTheory.Entropy.Differential.
-- Selected declarations and adjusted imports for Lean 4.37.1. See NOTICE.

public import LogConcaveEntropy278.Prerequisites
public import LogConcaveEntropy278.Port.TauCeti.MeasureTheory.OptimalTransport.Wasserstein.InternalEnergy.Basic
import LogConcaveEntropy278.Port.TauCeti.Probability.Distributions.Gaussian.Basic
public import LogConcaveEntropy278.Port.TauCeti.Analysis.Matrix.EuclideanLin
public import LogConcaveEntropy278.Port.TauCeti.Analysis.SpecialFunctions.Pow.Real
public import LogConcaveEntropy278.Port.TauCeti.MeasureTheory.Function.Holder
public import LogConcaveEntropy278.Port.TauCeti.MeasureTheory.Integral.Pi
public import LogConcaveEntropy278.Port.TauCeti.MeasureTheory.Measure.Haar.NormedSpace
public import LogConcaveEntropy278.Port.TauCeti.MeasureTheory.Measure.Tilted
public import LogConcaveEntropy278.Port.TauCeti.MeasureTheory.Measure.WithDensity
public import LogConcaveEntropy278.Port.TauCeti.Probability.Distributions.Gaussian.Multivariate

@[expose] public section
open Filter _root_.MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology BoundedContinuousFunction
namespace InformationTheory

/-- The *differential entropy* `h_m(μ) = -Ent_m(μ) ∈ [-∞, +∞]` of `μ` relative to `m`. -/
noncomputable def relDiffEntropy {X : Type*} [MeasurableSpace X] (m μ : Measure X) : EReal :=
  -TauCeti.boltzmannEntropy m μ

/-- Definitional unfolding of `relDiffEntropy` as `-TauCeti.boltzmannEntropy`. -/
theorem relDiffEntropy_def {X : Type*} [MeasurableSpace X] (m μ : Measure X) : relDiffEntropy m μ =
    -TauCeti.boltzmannEntropy m μ := rfl

/-- If `μ ≪ m` and `ρ log ρ` is integrable against `m`, `relDiffEntropy m μ = -∫ ρ log ρ dm`. -/
theorem relDiffEntropy_of_integrable {X : Type*} [MeasurableSpace X] {m μ : Measure X} (h : μ ≪ m)
    (hi : Integrable (fun x ↦ (μ.rnDeriv m x).toReal * Real.log (μ.rnDeriv m x).toReal) m) :
    relDiffEntropy m μ = ((-∫ x, (μ.rnDeriv m x).toReal * Real.log (μ.rnDeriv m x).toReal ∂m : ℝ) :
    EReal) := by rw [relDiffEntropy_def, TauCeti.boltzmannEntropy_of_integrable h hi, EReal.coe_neg]

/-- If `μ` is not absolutely continuous with respect to `m`, then `relDiffEntropy m μ = ⊥`. -/
theorem relDiffEntropy_of_not_absolutelyContinuous {X : Type*} [MeasurableSpace X] {m μ : Measure X}
    [μ.HaveLebesgueDecomposition m] (h : ¬ μ ≪ m) : relDiffEntropy m μ = ⊥ := by
  rw [relDiffEntropy_def, TauCeti.boltzmannEntropy_of_not_absolutelyContinuous h]; simp

end InformationTheory
