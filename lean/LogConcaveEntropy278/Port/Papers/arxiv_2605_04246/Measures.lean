module
-- Adapted from formal-papers-2026 f9d1bd914e88, module Papers.arxiv_2605_04246.Measures.
-- Selected declarations and adjusted imports for Lean 4.37.1. See NOTICE.
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruto Nakashima, Siddhartha Ganguly, Kenji
   Kashima, "Globally Solving Unbalanced Optimal Transport and Density Control for Gaussian
   Distributions", arXiv:2605.04246, https://arxiv.org/abs/2605.04246. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import LogConcaveEntropy278.Prerequisites
public import LogConcaveEntropy278.Port.PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import LogConcaveEntropy278.Port.TauCeti.Probability.Distributions.Gaussian.Multivariate

@[expose] public section

open _root_.MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2605_04246

section UnbalancedGaussianKL

variable {ι : Type*} [Fintype ι]

/-- Any Borel probability measure `P` on `EuclideanSpace ℝ ι` with finite second moment that is
absolutely continuous with respect to Lebesgue measure has a positive-definite covariance matrix. -/
theorem posDef_covMatrix_of_absolutelyContinuous_volume {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (hac : P ≪ volume) :
    (TauCeti.covMatrix P).PosDef := by
  classical
  have hpsd : (TauCeti.covMatrix P).PosSemidef := TauCeti.posSemidef_covMatrix P hP
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun v hv ↦ ?_
  refine (hpsd.dotProduct_mulVec_nonneg v).lt_of_ne' fun hzero ↦ ?_
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hu : u ≠ 0 := fun hu0 ↦ hv (by ext i; exact congrArg (fun w : EuclideanSpace ℝ ι ↦ w i) hu0)
  set m : EuclideanSpace ℝ ι := P[id]
  have hquad : covarianceBilin P u u = 0 := by
    rw [TauCeti.covarianceBilin_eq_covMatrix P hP u u]
    have hinner : ⟪u, (TauCeti.covMatrix P).toEuclideanLin u⟫ =
        star v ⬝ᵥ ((TauCeti.covMatrix P).mulVec v) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        star_trivial, dotProduct, mul_comm]
      rfl
    rw [hinner, hzero]
  have hmem_lin : MemLp (fun x : EuclideanSpace ℝ ι ↦ ⟪u, x - m⟫) 2 P :=
    (innerSL ℝ u).comp_memLp' (hP.sub (memLp_const m))
  have hint0 : ∫ x, ⟪u, x - m⟫ * ⟪u, x - m⟫ ∂P = 0 := by
    rw [← covarianceBilin_apply hP u u]; exact hquad
  have hae_zero : ∀ᵐ x ∂P, ⟪u, x - m⟫ = 0 :=
    ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun x ↦ mul_self_nonneg ⟪u, x - m⟫)
      (hmem_lin.integrable_mul hmem_lin)).mp hint0).mono fun x hx ↦ mul_self_eq_zero.mp hx
  let sub : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.ker (innerSL ℝ u).toLinearMap
  have hptop : sub ≠ ⊤ := fun htop ↦ hu (inner_self_eq_zero.mp (htop ▸ Submodule.mem_top : u ∈ sub))
  let H : AffineSubspace ℝ (EuclideanSpace ℝ ι) := AffineSubspace.mk' m sub
  have hHtop : H ≠ ⊤ := fun htop ↦ hptop <| by
    rw [← AffineSubspace.direction_mk' m sub, show AffineSubspace.mk' m sub = H from rfl, htop,
      AffineSubspace.direction_top]
  have hPH0 : P (H : Set (EuclideanSpace ℝ ι)) = 0 :=
    hac (Measure.addHaar_affineSubspace volume H hHtop)
  have hPHc0 : P (H : Set (EuclideanSpace ℝ ι))ᶜ = 0 := mem_ae_iff.mp <|
    hae_zero.mono fun x hx ↦ by
      simp only [sub, vsub_eq_sub, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply]
      exact hx
  exact one_ne_zero <| le_antisymm (by
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P ((H : Set (EuclideanSpace ℝ ι)) ∪ (H : Set (EuclideanSpace ℝ ι))ᶜ) := by
          rw [Set.union_compl_self]
      _ ≤ P (H : Set (EuclideanSpace ℝ ι)) + P (H : Set (EuclideanSpace ℝ ι))ᶜ :=
          measure_union_le _ _
      _ = 0 := by rw [hPH0, hPHc0, add_zero]) bot_le

end UnbalancedGaussianKL

end Papers.arxiv_2605_04246
