-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Density
public import LogConcaveEntropy278.Port.Papers.arxiv_2605_04246.Setup

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open Papers.arxiv_2605_04246
open scoped ENNReal

namespace LogConcaveEntropy278

/-- Translation from the real integral convention to extended measure entropy. -/
theorem Law.relDiffEntropy_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {f : X → ℝ} (hf : Law μ f) :
    relDiffEntropy μ (densityMeasure μ f) = (entropy μ f : EReal) := by
  have he : (fun x => ((densityMeasure μ f).rnDeriv μ x).toReal *
      Real.log ((densityMeasure μ f).rnDeriv μ x).toReal) =ᵐ[μ]
      fun x => f x * Real.log (f x) := by
    filter_upwards [hf.rnDeriv] with x hx
    rw [hx]
  rw [relDiffEntropy_of_integrable (densityMeasure_ac _ _) (hf.logInt.congr he.symm),
    integral_congr_ae he, entropy]

variable {ι : Type*} [Fintype ι]

/-- The dimension-dependent term shared by Gaussian entropy and isotropic deficit. -/
def gaussianEntropy (n : ℕ) : ℝ := n / 2 * Real.log (2 * Real.pi * Real.exp 1)

theorem gaussianEntropy_eq (n : ℕ) :
    gaussianEntropy n = (n : ℝ) / 2 * (1 + Real.log (2 * Real.pi)) := by
  rw [gaussianEntropy, Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp, add_comm]

/-- The covariance of an absolutely continuous probability law with a finite second
moment is nonsingular. The following entropy estimate therefore uses a real logarithm. -/
theorem Law.covMatrix_posDef {f : EuclideanSpace ℝ ι → ℝ} (hf : Law volume f)
    (h2 : MemLp id 2 (densityMeasure volume f)) :
    (TauCeti.covMatrix (densityMeasure volume f)).PosDef := by
  let _ := hf.prob
  exact posDef_covMatrix_of_absolutelyContinuous_volume h2 (densityMeasure_ac _ _)

variable [DecidableEq ι]

/-- Gaussian maximum entropy, with the covariance of the density itself. -/
theorem Law.entropy_le_gaussian {f : EuclideanSpace ℝ ι → ℝ} (hf : Law volume f)
    (h2 : MemLp id 2 (densityMeasure volume f)) :
    entropy volume f ≤ gaussianEntropy (Fintype.card ι) +
      Real.log (TauCeti.covMatrix (densityMeasure volume f)).det / 2 := by
  let _ := hf.prob
  have h := diffEntropyEuclidean_le_diffEntropyEuclidean_multivariateGaussian h2 0
  rw [diffEntropyEuclidean_multivariateGaussian _ (hf.covMatrix_posDef h2),
    diffEntropyEuclidean_def, hf.relDiffEntropy_eq, EReal.coe_le_coe_iff] at h
  rw [gaussianEntropy_eq]
  linarith

/-- In isotropic position the deficit relative to Gaussian entropy is nonnegative. -/
theorem Law.gaussian_deficit_nonneg {f : EuclideanSpace ℝ ι → ℝ} (hf : Law volume f)
    (h2 : MemLp id 2 (densityMeasure volume f))
    (hI : TauCeti.covMatrix (densityMeasure volume f) = 1) :
    0 ≤ gaussianEntropy (Fintype.card ι) - entropy volume f := by
  have h := hf.entropy_le_gaussian h2
  rw [hI, Matrix.det_one, Real.log_one, zero_div, add_zero] at h
  exact sub_nonneg.mpr h

end LogConcaveEntropy278
