/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
-- Adapted from TauCeti 8da081f38942, module TauCeti.Probability.Distributions.Gaussian.Pi.
-- Selected declarations and adjusted imports for Lean 4.37.1. See NOTICE.

public import Mathlib.Probability.Distributions.Gaussian.Basic
public import LogConcaveEntropy278.Port.TauCeti.MeasureTheory.Measure.PiWithDensity
public import LogConcaveEntropy278.Port.TauCeti.Probability.Distributions.Gaussian.Basic
import LogConcaveEntropy278.Port.TauCeti.Analysis.SpecialFunctions.Pow.Real
import LogConcaveEntropy278.Port.TauCeti.MeasureTheory.Measure.WithDensity

public section

open _root_.MeasureTheory ProbabilityTheory Real

open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- **A finite product of nondegenerate Gaussian laws on `ℝ` is `volume^ι` weighted by the product
of their densities.** Each factor is `volume` weighted by its density
(`ProbabilityTheory.gaussianReal_of_var_ne_zero`), and coordinatewise densities multiply
(`TauCeti.pi_withDensity`). -/
theorem pi_gaussianReal_eq_withDensity_prod_gaussianPDF {ι : Type*} [Fintype ι] {μ : ι → ℝ}
    {v : ι → ℝ≥0} (hv : ∀ i, v i ≠ 0) :
    (Measure.pi fun i ↦ gaussianReal (μ i) (v i))
      = (Measure.pi fun _ : ι ↦ (volume : Measure ℝ)).withDensity
        fun x ↦ ∏ i, gaussianPDF (μ i) (v i) (x i) := by
  have (i : ι) : SigmaFinite ((volume : Measure ℝ).withDensity (gaussianPDF (μ i) (v i))) := by
    rw [← gaussianReal_of_var_ne_zero _ (hv i)]
    infer_instance
  simp_rw [gaussianReal_of_var_ne_zero _ (hv _)]
  exact pi_withDensity _ fun i ↦ measurable_gaussianPDF (μ i) (v i)

variable (ι : Type*) [Fintype ι]

/-- **The joint standard Gaussian density on `ℝ^ι` in closed form**: the normalisation
`(2π)^(-d/2)` in the dimension `d`, times the exponential of minus half the sum of the squared
coordinates. -/
theorem prod_gaussianPDFReal_zero_one (x : ι → ℝ) :
    ∏ i, gaussianPDFReal 0 1 (x i)
      = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * exp (-(∑ i, x i ^ 2) / 2) := by
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hconst : (√(2 * π))⁻¹ ^ Fintype.card ι = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) :=
    Real.inv_sqrt_pow_eq_rpow hπ.le _
  have hexp : ∑ i, -(x i ^ 2 / 2) = -(∑ i, x i ^ 2) / 2 := by
    rw [Finset.sum_neg_distrib, ← Finset.sum_div]
    ring
  rw [Finset.prod_congr rfl fun i (_ : i ∈ Finset.univ) => gaussianPDFReal_zero_one (x i),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, ← Real.exp_sum, hconst, hexp]

/-- **The standard Gaussian on `ℝ^ι` is `volume^ι` weighted by the joint density**, written as
the real product `∏ i, gaussianPDFReal 0 1 (x i)`. -/
theorem pi_gaussianReal_eq_withDensity :
    (Measure.pi fun _ : ι => (gaussianReal 0 1 : Measure ℝ))
      = (Measure.pi fun _ : ι => (volume : Measure ℝ)).withDensity
        fun x => ENNReal.ofReal (∏ i, gaussianPDFReal 0 1 (x i)) := by
  rw [pi_gaussianReal_eq_withDensity_prod_gaussianPDF fun _ => one_ne_zero]
  exact withDensity_congr_ae (Filter.Eventually.of_forall fun x =>
    (ENNReal.ofReal_prod_of_nonneg fun i _ => gaussianPDFReal_nonneg 0 1 (x i)).symm)

end TauCeti.Probability
