/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
-- Adapted from TauCeti 8da081f38942, module TauCeti.Probability.Distributions.Gaussian.Density.
-- Selected declarations and adjusted imports for Lean 4.37.1. See NOTICE.

public import LogConcaveEntropy278.Prerequisites
public import LogConcaveEntropy278.Port.TauCeti.Analysis.Matrix.Sqrt
public import LogConcaveEntropy278.Port.TauCeti.MeasureTheory.Measure.WithDensity
public import LogConcaveEntropy278.Port.TauCeti.Probability.Distributions.Gaussian.Multivariate
public import LogConcaveEntropy278.Port.TauCeti.Probability.Distributions.Gaussian.Pi

public section

noncomputable section

open _root_.MeasureTheory ProbabilityTheory Real
open scoped ENNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **density of the multivariate Gaussian law** with mean `m` and covariance `S`, as a real
number. It is the density of `multivariateGaussian m S` when `S` is positive definite
(`TauCeti.Probability.multivariateGaussian_eq_withDensity`); at every other `S` that law has no
density with
respect to Lebesgue measure (`TauCeti.Probability.mutuallySingular_multivariateGaussian_volume`). -/
def multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ :=
  (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
    exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2)

/-- The `ℝ≥0∞`-valued companion to `TauCeti.Probability.multivariateGaussianPDFReal`. -/
def multivariateGaussianPDF (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : ℝ≥0∞ :=
  ENNReal.ofReal (multivariateGaussianPDFReal m S x)

variable {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}

/-- The defining formula of the real-valued density. -/
theorem multivariateGaussianPDFReal_def (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    multivariateGaussianPDFReal m S = fun x => (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) *
      S.det ^ (-(1 : ℝ) / 2) * exp (-⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ / 2) := (rfl)

/-- The `ℝ≥0∞`-valued density is the `ENNReal.ofReal` lift of the real-valued one. -/
theorem multivariateGaussianPDF_def (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    multivariateGaussianPDF m S =
      fun x => ENNReal.ofReal (multivariateGaussianPDFReal m S x) := (rfl)

/-- The real-valued Gaussian density is continuous in the observation for every mean and
covariance parameter. -/
@[fun_prop]
theorem continuous_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Continuous (multivariateGaussianPDFReal m S) := by
  rw [multivariateGaussianPDFReal_def]
  have hlin := S⁻¹.toEuclideanLin.continuous_of_finiteDimensional
  fun_prop

/-- The real-valued density is nonnegative at every covariance parameter. At a negative
determinant the real power `S.det ^ (-1/2)` vanishes, so the density is `0` there. -/
theorem multivariateGaussianPDFReal_nonneg (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (x : EuclideanSpace ℝ ι) : 0 ≤ multivariateGaussianPDFReal m S x := by
  have hdet : 0 ≤ S.det ^ (-(1 : ℝ) / 2) := by
    rcases le_or_gt 0 S.det with h | h
    · exact Real.rpow_nonneg h _
    -- at a negative base the real power is `exp (log · * y) * cos (y * π)`, which vanishes at
    -- the exponent `y = -1/2`
    · have harg : -(1 : ℝ) / 2 * π = -(π / 2) := by ring
      rw [Real.rpow_def_of_neg h, harg, Real.cos_neg, Real.cos_pi_div_two, mul_zero]
  have hπ : (0 : ℝ) ≤ (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) := Real.rpow_nonneg (by positivity) _
  rw [multivariateGaussianPDFReal]
  exact mul_nonneg (mul_nonneg hπ hdet) (Real.exp_nonneg _)

/-- The real-valued density is measurable. -/
@[fun_prop]
theorem measurable_multivariateGaussianPDFReal (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Measurable (multivariateGaussianPDFReal m S) :=
  (continuous_multivariateGaussianPDFReal m S).measurable

omit [DecidableEq ι] in
/-- **The standard Gaussian on `EuclideanSpace ℝ ι` has the isotropic Gaussian density.** -/
theorem stdGaussian_eq_withDensity :
    stdGaussian (EuclideanSpace ℝ ι) =
      volume.withDensity fun x =>
        ENNReal.ofReal ((2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * exp (-‖x‖ ^ 2 / 2)) := by
  have hvol : (volume : Measure (ι → ℝ)).map ⇑(MeasurableEquiv.toLp 2 (ι → ℝ)) = volume :=
    (PiLp.volume_preserving_toLp ι).map_eq
  rw [← map_pi_eq_stdGaussian, pi_gaussianReal_eq_withDensity,
    ← MeasurableEquiv.coe_toLp 2 (ι → ℝ), MeasurableEquiv.map_withDensity, ← volume_pi, hvol]
  refine withDensity_congr_ae (.of_forall fun y => congrArg ENNReal.ofReal ?_)
  rw [prod_gaussianPDFReal_zero_one, MeasurableEquiv.coe_toLp_symm,
    ← EuclideanSpace.real_norm_sq_eq]

/-- **A nondegenerate multivariate Gaussian law is Lebesgue measure with the Gaussian density.** -/
theorem multivariateGaussian_eq_withDensity (hS : S.PosDef) (m : EuclideanSpace ℝ ι) :
    multivariateGaussian m S = volume.withDensity (multivariateGaussianPDF m S) := by
  -- The square root of `S` gives the affine substitution `x ↦ m + √S x` carrying the standard
  -- Gaussian to this one; `Measure.map_affine_withDensity` transports the density along it, and
  -- the inverse square root turns the isotropic quadratic form into the one of `S⁻¹`.
  have hdetS : 0 < S.det := hS.det_pos
  have hdetR : (CFC.sqrt S).det = √S.det := by simpa using hS.posSemidef.det_sqrt
  have hdetRpos : 0 < (CFC.sqrt S).det := by rw [hdetR]; positivity
  have hRunit : (CFC.sqrt S).det ≠ 0 := hdetRpos.ne'
  -- the square root is invertible, so it induces a continuous linear equivalence
  have hAfun : (fun x : EuclideanSpace ℝ ι => m + Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S) x)
      = fun x => m + Matrix.toEuclideanCLE (CFC.sqrt S) hRunit x :=
    funext fun x => by rw [Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLE_apply]
  have hrpow : S.det ^ (-(1 : ℝ) / 2) = (√S.det)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hdetS.le]
    congr 1
    ring
  rw [multivariateGaussian, stdGaussian_eq_withDensity, hAfun, Measure.map_affine_withDensity,
    Matrix.det_toEuclideanCLE]
  refine withDensity_congr_ae (.of_forall fun y => ?_)
  simp only [multivariateGaussianPDF, multivariateGaussianPDFReal,
    Matrix.toEuclideanCLE_symm_apply]
  have hnorm : ‖(CFC.sqrt S)⁻¹.toEuclideanLin (y - m)‖ ^ 2 =
      ⟪y - m, S⁻¹.toEuclideanLin (y - m)⟫ := by
    simpa using hS.posSemidef.norm_sq_toEuclideanLin_inv_sqrt (y - m)
  rw [← ENNReal.ofReal_mul (by positivity), hnorm, abs_of_pos (by positivity), hdetR, hrpow]
  congr 1
  ring

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → EuclideanSpace ℝ ι}

end TauCeti.Probability
