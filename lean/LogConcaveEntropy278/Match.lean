-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Deficit

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory
open Papers.arxiv_2605_04246
open scoped ENNReal RealInnerProductSpace

namespace LogConcaveEntropy278

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- KL divergence from the Gaussian with the same mean and covariance is exactly
the real entropy shortfall. The equality in EReal also proves finiteness. -/
theorem Law.kl_matched {f : EuclideanSpace ℝ ι → ℝ} (hf : Law volume f)
    (h2 : MemLp id 2 (densityMeasure volume f)) :
    let P := densityMeasure volume f
    (klDiv P (multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P)) : EReal) =
      ((gaussianEntropy (Fintype.card ι) + Real.log (TauCeti.covMatrix P).det / 2 -
        entropy volume f : ℝ) : EReal) := by
  let P := densityMeasure volume f
  let _ : IsProbabilityMeasure P := hf.prob
  have hC := hf.covMatrix_posDef h2
  have hinv := Matrix.nonsing_inv_mul (TauCeti.covMatrix P) (isUnit_iff_ne_zero.mpr hC.det_pos.ne')
  have h := klDiv_multivariateGaussian_eq_neg_diffEntropyEuclidean_add h2 (∫ x, x ∂P) hC
  rw [integral_inner_toEuclideanLin_sub_eq_trace_add h2 hC.inv.isHermitian,
    hinv, Matrix.trace_one, sub_self, map_zero, inner_zero_right, add_zero,
    diffEntropyEuclidean_def, hf.relDiffEntropy_eq, ← EReal.coe_neg, ← EReal.coe_add] at h
  refine h.trans ?_
  rw [gaussianEntropy_eq]
  congr 1
  ring

/-- With mean zero and covariance I this is KL to the standard Gaussian. -/
theorem Law.kl_standard {f : EuclideanSpace ℝ ι → ℝ} (hf : Law volume f)
    (h2 : MemLp id 2 (densityMeasure volume f))
    (h0 : (∫ x, x ∂densityMeasure volume f) = 0)
    (hi : TauCeti.covMatrix (densityMeasure volume f) = 1) :
    (klDiv (densityMeasure volume f) (multivariateGaussian 0 1) : EReal) =
      ((deficit (Fintype.card ι) (entropy volume f) : ℝ) : EReal) := by
  simpa only [h0, hi, Matrix.det_one, Real.log_one, zero_div, add_zero, deficit]
    using hf.kl_matched h2

/-- The equality case is an equality of measures, so it is unaffected by choices
of representatives of the density on null sets. -/
theorem Law.entropy_eq_gaussian_iff {f : EuclideanSpace ℝ ι → ℝ} (hf : Law volume f)
    (h2 : MemLp id 2 (densityMeasure volume f)) :
    let P := densityMeasure volume f
    entropy volume f = gaussianEntropy (Fintype.card ι) + Real.log (TauCeti.covMatrix P).det / 2 ↔
      P = multivariateGaussian (∫ x, x ∂P) (TauCeti.covMatrix P) := by
  let _ := hf.prob
  dsimp only
  rw [← klDiv_eq_zero_iff]
  have h := hf.kl_matched h2
  dsimp only at h
  constructor
  · intro he
    rw [he, sub_self, EReal.coe_zero] at h
    exact_mod_cast h
  · intro he
    rw [he, EReal.coe_ennreal_zero] at h
    exact (sub_eq_zero.mp (show _ = (0:ℝ) by exact_mod_cast h.symm)).symm

end LogConcaveEntropy278
