module
-- Adapted from formal-papers da9b15ab8c97, module PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian.
-- Selected declarations and adjusted imports for Lean 4.37.1. See NOTICE.

public import LogConcaveEntropy278.Prerequisites
public import LogConcaveEntropy278.Port.TauCeti.Probability.Distributions.Gaussian.Multivariate
import LogConcaveEntropy278.Port.TauCeti.MeasureTheory.Function.L2Space
import LogConcaveEntropy278.Port.TauCeti.Probability.Distributions.Gaussian.Density
public import LogConcaveEntropy278.Port.TauCeti.Analysis.Matrix.EuclideanLin
public import LogConcaveEntropy278.Port.TauCeti.Analysis.SpecialFunctions.Pow.Real
public import LogConcaveEntropy278.Port.TauCeti.MeasureTheory.Function.Holder
public import LogConcaveEntropy278.Port.TauCeti.MeasureTheory.Integral.Pi
public import LogConcaveEntropy278.Port.TauCeti.MeasureTheory.Measure.Haar.NormedSpace
public import LogConcaveEntropy278.Port.TauCeti.MeasureTheory.Measure.Tilted
public import LogConcaveEntropy278.Port.TauCeti.MeasureTheory.Measure.WithDensity
public import LogConcaveEntropy278.Port.TauCeti.Probability.Distributions.Gaussian.Basic

public section

open _root_.MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace InformationTheory

section LlrAndMoments

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Under any Borel probability measure `P` on `EuclideanSpace ℝ ι` for which `id` belongs to
`L²(P)`, every shifted quadratic form `x ↦ ⟪x - c, B.toEuclideanLin (x - c)⟫` is integrable. -/
theorem integrable_inner_toEuclideanLin_sub_of_memLp_two {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (B : Matrix ι ι ℝ)
    (c : EuclideanSpace ℝ ι) :
    Integrable (fun x ↦ ⟪x - c, B.toEuclideanLin (x - c)⟫) P := by
  have hsub : MemLp (fun x : EuclideanSpace ℝ ι ↦ x - c) 2 P := hP.sub (memLp_const c)
  have hint := hsub.integrable_inner_toEuclideanLin B
  simpa only [real_inner_comm] using hint

/-- **Shifted quadratic-form expectation identity**: for a Borel probability measure `P` on
`EuclideanSpace ℝ ι` with `MemLp id 2 P`, a symmetric matrix `B : Matrix ι ι ℝ`
(`B.IsHermitian`), and any center `c : EuclideanSpace ℝ ι`,
`∫ x, ⟪x - c, B.toEuclideanLin (x - c)⟫ ∂P` equals
`(B * TauCeti.covMatrix P).trace + ⟪m - c, B.toEuclideanLin (m - c)⟫` where `m = ∫ y, y ∂P`. -/
theorem integral_inner_toEuclideanLin_sub_eq_trace_add {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) {B : Matrix ι ι ℝ} (hB : B.IsHermitian)
    (c : EuclideanSpace ℝ ι) :
    ∫ x, ⟪x - c, B.toEuclideanLin (x - c)⟫ ∂P =
      (B * TauCeti.covMatrix P).trace +
        ⟪(∫ y, y ∂P) - c, B.toEuclideanLin ((∫ y, y ∂P) - c)⟫ := by
  set m := ∫ y, y ∂P
  have hsym : B.toEuclideanLin.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB
  have hsub_mem : MemLp (fun x : EuclideanSpace ℝ ι ↦ x - m) 2 P := hP.sub (memLp_const m)
  have hquad : Integrable (fun x : EuclideanSpace ℝ ι ↦ ⟪x - m, B.toEuclideanLin (x - m)⟫) P :=
    integrable_inner_toEuclideanLin_sub_of_memLp_two hP B m
  have hlin : Integrable
      (fun x : EuclideanSpace ℝ ι ↦ 2 * ⟪x - m, B.toEuclideanLin (m - c)⟫) P :=
    ((hsub_mem.integrable one_le_two).inner_const (B.toEuclideanLin (m - c))).const_mul 2
  have hcov : ∫ x, ⟪x - m, B.toEuclideanLin (x - m)⟫ ∂P = (B * TauCeti.covMatrix P).trace := by
    have hcov_eq : (fun x : EuclideanSpace ℝ ι ↦ ⟪x - m, B.toEuclideanLin (x - m)⟫) =
        fun x ↦ ⟪B.toEuclideanLin (x - m), x - m⟫ := funext fun x ↦ real_inner_comm _ _
    rw [hcov_eq]
    exact TauCeti.integral_inner_toEuclideanLin_sub_integral_eq_trace_mul_covMatrix P hP B
  have hmean0 : ∫ x, ⟪x - m, B.toEuclideanLin (m - c)⟫ ∂P = 0 := by
    have h0 : ∫ x, x - m ∂P = 0 := by
      rw [integral_sub (f := fun x ↦ x) (hP.integrable one_le_two) (integrable_const m),
        integral_const, probReal_univ, one_smul, sub_self]
    have hmean_eq : (fun x : EuclideanSpace ℝ ι ↦ ⟪x - m, B.toEuclideanLin (m - c)⟫) =
        fun x ↦ ⟪B.toEuclideanLin (m - c), x - m⟫ := funext fun x ↦ real_inner_comm _ _
    rw [hmean_eq, integral_inner (hsub_mem.integrable one_le_two), h0, inner_zero_right]
  have hpt : ∀ x : EuclideanSpace ℝ ι, ⟪x - c, B.toEuclideanLin (x - c)⟫ =
      (⟪x - m, B.toEuclideanLin (x - m)⟫ + 2 * ⟪x - m, B.toEuclideanLin (m - c)⟫) +
        ⟪m - c, B.toEuclideanLin (m - c)⟫ := fun x ↦ by
    have hx : x - c = (x - m) + (m - c) := by abel
    have hcross : ⟪m - c, B.toEuclideanLin (x - m)⟫ = ⟪x - m, B.toEuclideanLin (m - c)⟫ :=
      (real_inner_comm _ _).trans (hsym (x - m) (m - c))
    rw [hx, map_add, inner_add_left, inner_add_right, inner_add_right, hcross]
    ring
  rw [integral_congr_ae (.of_forall hpt),
    integral_add (f := fun x ↦ ⟪x - m, B.toEuclideanLin (x - m)⟫ +
      2 * ⟪x - m, B.toEuclideanLin (m - c)⟫) (hquad.add hlin) (integrable_const _),
    integral_add (f := fun x ↦ ⟪x - m, B.toEuclideanLin (x - m)⟫) hquad hlin,
    integral_const_mul, hmean0, mul_zero, add_zero, hcov, integral_const, probReal_univ,
    one_smul]

end LlrAndMoments

end InformationTheory

