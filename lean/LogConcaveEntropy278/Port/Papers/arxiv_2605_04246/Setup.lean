module
-- Adapted from formal-papers-2026 f9d1bd914e88, module Papers.arxiv_2605_04246.Setup.
-- Selected declarations, adjusted imports and simplified the Gaussian entropy proof. See NOTICE.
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
import LogConcaveEntropy278.Port.TauCeti.Data.EReal.Operations
public import LogConcaveEntropy278.Port.PaperLib.InformationTheory.Entropy.Differential
public import LogConcaveEntropy278.Port.Papers.arxiv_2605_04246.Measures
import LogConcaveEntropy278.Port.TauCeti.Probability.Distributions.Gaussian.Density

@[expose] public section

open _root_.MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2605_04246

section MultivariateDiffEntropy

/-- Lebesgue differential entropy `H(μ) = -Ent_volume(μ) ∈ [-∞, +∞]` on `EuclideanSpace ℝ ι`. -/
noncomputable def diffEntropyEuclidean {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) : EReal :=
  relDiffEntropy volume μ

/-- Definitional unfolding of `diffEntropyEuclidean` via `InformationTheory.relDiffEntropy`. -/
theorem diffEntropyEuclidean_def {ι : Type*} [Fintype ι] (μ : Measure (EuclideanSpace ℝ ι)) :
    diffEntropyEuclidean μ = relDiffEntropy volume μ := rfl

/-- Unfolding of `diffEntropyEuclidean` as `-TauCeti.boltzmannEntropy volume μ`. -/
theorem diffEntropyEuclidean_eq_neg_boltzmannEntropy {ι : Type*} [Fintype ι]
    (μ : Measure (EuclideanSpace ℝ ι)) :
    diffEntropyEuclidean μ = -TauCeti.boltzmannEntropy volume μ := rfl

private lemma tilted_volume_eq_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    Integrable (fun x : EuclideanSpace ℝ ι ↦
        Real.exp (-⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫ / 2)) volume ∧
      (∫ x : EuclideanSpace ℝ ι,
          Real.exp (-⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫ / 2) =
        (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * S₀.det ^ ((1 : ℝ) / 2)) ∧
      (volume : Measure (EuclideanSpace ℝ ι)).tilted
          (fun x ↦ -⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫ / 2) =
        multivariateGaussian m₀ S₀ := by
  set Z : ℝ := (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * S₀.det ^ ((1 : ℝ) / 2)
  have hdet : 0 < S₀.det := hS₀.det_pos
  have hZ_pos : 0 < Z := mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos hdet _)
  have hrpow₁ : (2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) *
      (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add (by positivity)]; ring_nf; exact Real.rpow_zero _
  have hrpow₂ : S₀.det ^ ((1 : ℝ) / 2) * S₀.det ^ (-(1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hdet]; ring_nf; exact Real.rpow_zero _
  have hexp_eq : (fun x : EuclideanSpace ℝ ι ↦
      Real.exp (-⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫ / 2)) =
      fun x ↦ Z * TauCeti.Probability.multivariateGaussianPDFReal m₀ S₀ x :=
    funext fun x ↦ by
      rw [TauCeti.Probability.multivariateGaussianPDFReal_def]; dsimp only [Z]
      calc Real.exp (-⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫ / 2)
          = ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) *
              (2 * Real.pi) ^ (-(Fintype.card ι : ℝ) / 2)) *
            (S₀.det ^ ((1 : ℝ) / 2) * S₀.det ^ (-(1 : ℝ) / 2)) *
            Real.exp (-⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫ / 2) := by
              rw [hrpow₁, hrpow₂, one_mul, one_mul]
        _ = _ := by ring
  have hnn_pdf := TauCeti.Probability.multivariateGaussianPDFReal_nonneg m₀ S₀
  have hlint_pdf : ∫⁻ x, ENNReal.ofReal
      (TauCeti.Probability.multivariateGaussianPDFReal m₀ S₀ x) ∂volume = 1 := by
    have huniv : (multivariateGaussian m₀ S₀) Set.univ = 1 := measure_univ
    rw [TauCeti.Probability.multivariateGaussian_eq_withDensity hS₀ m₀,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at huniv
    simpa only [TauCeti.Probability.multivariateGaussianPDF_def] using huniv
  have hint_pdf : Integrable (TauCeti.Probability.multivariateGaussianPDFReal m₀ S₀) volume :=
    ⟨(TauCeti.Probability.measurable_multivariateGaussianPDFReal m₀ S₀).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (.of_forall hnn_pdf)).mpr
        (by rw [hlint_pdf]; exact ENNReal.one_lt_top)⟩
  have hint_pdf_one : ∫ x, TauCeti.Probability.multivariateGaussianPDFReal m₀ S₀ x ∂volume = 1 := by
    have hof := ofReal_integral_eq_lintegral_ofReal hint_pdf (.of_forall hnn_pdf)
    rw [hlint_pdf] at hof
    have := congrArg ENNReal.toReal hof
    rwa [ENNReal.toReal_ofReal (integral_nonneg hnn_pdf), ENNReal.toReal_one] at this
  have hZ_int : ∫ x : EuclideanSpace ℝ ι,
      Real.exp (-⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫ / 2) = Z := by
    rw [hexp_eq, integral_const_mul, hint_pdf_one, mul_one]
  refine ⟨hexp_eq ▸ hint_pdf.const_mul Z, hZ_int, ?_⟩
  rw [Measure.tilted, hZ_int, TauCeti.Probability.multivariateGaussian_eq_withDensity hS₀ m₀]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  rw [TauCeti.Probability.multivariateGaussianPDF_def]
  dsimp only
  rw [congrFun hexp_eq x, mul_div_cancel_left₀ _ hZ_pos.ne']

/-- **Multivariate Gaussian Boltzmann–relative-entropy bridge**: for any Borel probability measure
`P` on `EuclideanSpace ℝ ι` with `MemLp id 2 P` and any nondegenerate Gaussian
`multivariateGaussian m₀ S₀` (`S₀.PosDef`), `(klDiv P (multivariateGaussian m₀ S₀) : EReal)`
splits into `-diffEntropyEuclidean P` plus the quadratic moment and Gaussian log-normalizer. -/
theorem klDiv_multivariateGaussian_eq_neg_diffEntropyEuclidean_add {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (m₀ : EuclideanSpace ℝ ι) {S₀ : Matrix ι ι ℝ} (hS₀ : S₀.PosDef) :
    (klDiv P (multivariateGaussian m₀ S₀) : EReal) =
      -diffEntropyEuclidean P +
        ((2⁻¹ * ∫ x, ⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫ ∂P +
          2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + Real.log S₀.det) : ℝ) :
          EReal) := by
  obtain ⟨hf_exp, hZ, htilt⟩ := tilted_volume_eq_multivariateGaussian m₀ hS₀
  have hfP := (integrable_inner_toEuclideanLin_sub_of_memLp_two hP S₀⁻¹ m₀).neg.div_const 2
  have hbridge := TauCeti.klDiv_tilted_eq_boltzmannEntropy
    (m := (volume : Measure (EuclideanSpace ℝ ι))) (μ := P) hf_exp hfP
  have hint_eq : (∫ x, -⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫ / 2 ∂P) =
      -(2⁻¹ * ∫ x, ⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫ ∂P) := by
    rw [show (fun x : EuclideanSpace ℝ ι ↦ -⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫ / 2) =
      fun x ↦ -(2⁻¹ * ⟪x - m₀, S₀⁻¹.toEuclideanLin (x - m₀)⟫) from funext fun _ ↦ by ring,
      integral_neg, integral_const_mul]
  have hlogZ : Real.log ((2 * Real.pi) ^ ((Fintype.card ι : ℝ) / 2) * S₀.det ^ ((1 : ℝ) / 2)) =
      2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + Real.log S₀.det) := by
    rw [Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne'
      (Real.rpow_pos_of_pos hS₀.det_pos _).ne', Real.log_rpow (by positivity),
      Real.log_rpow hS₀.det_pos]
    ring
  rw [htilt, hZ, hlogZ, hint_eq, probReal_univ, one_mul,
    show (1 : EReal) = ((1 : ℝ) : EReal) from rfl, EReal.add_sub_cancel_right, sub_eq_add_neg,
    ← EReal.coe_neg, neg_neg, add_assoc, ← EReal.coe_add] at hbridge
  rw [diffEntropyEuclidean_eq_neg_boltzmannEntropy, neg_neg, hbridge]

/-- Every square-integrable probability measure `P` on `EuclideanSpace ℝ ι` satisfies
`diffEntropyEuclidean P ≠ ⊤`. -/
theorem diffEntropyEuclidean_ne_top_of_memLp_two {ι : Type*} [Fintype ι]
    {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P] (hP : MemLp id 2 P) :
    diffEntropyEuclidean P ≠ ⊤ := by
  classical
  obtain ⟨hf_exp, _, _⟩ := tilted_volume_eq_multivariateGaussian (0 : EuclideanSpace ℝ ι)
    (Matrix.PosDef.one : (1 : Matrix ι ι ℝ).PosDef)
  have hfP := (integrable_inner_toEuclideanLin_sub_of_memLp_two hP
    (1 : Matrix ι ι ℝ)⁻¹ 0).neg.div_const 2
  have hne := TauCeti.boltzmannEntropy_ne_bot_of_integrable_exp hf_exp hfP
  rw [diffEntropyEuclidean_eq_neg_boltzmannEntropy]
  exact fun htop ↦ hne (EReal.neg_eq_top_iff.mp htop)

/-- **Closed-form differential entropy of a nondegenerate multivariate Gaussian**:
`H(N(m, S)) = (1/2) * (log(det S) + card ι * (1 + log(2π)))`. -/
theorem diffEntropyEuclidean_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    diffEntropyEuclidean (multivariateGaussian m S) =
      ((2⁻¹ * (Real.log S.det + (Fintype.card ι : ℝ) * (1 + Real.log (2 * Real.pi))) : ℝ) :
        EReal) := by
  have hbridge := klDiv_multivariateGaussian_eq_neg_diffEntropyEuclidean_add
    (P := multivariateGaussian m S) IsGaussian.memLp_two_id m hS
  have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
  have hquad : ∫ x, ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ ∂multivariateGaussian m S =
      (Fintype.card ι : ℝ) := by
    rw [integral_inner_toEuclideanLin_sub_eq_trace_add IsGaussian.memLp_two_id hS.inv.isHermitian m,
      integral_id_multivariateGaussian, TauCeti.Probability.covMatrix_multivariateGaussian m
      hS.posSemidef, hinv, Matrix.trace_one, sub_self, map_zero, inner_zero_right, add_zero]
  have hconst : 2⁻¹ * (Fintype.card ι : ℝ) +
      2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + Real.log S.det) =
      2⁻¹ * (Real.log S.det + (Fintype.card ι : ℝ) * (1 + Real.log (2 * Real.pi))) := by ring
  rw [klDiv_self, EReal.coe_ennreal_zero, hquad, hconst] at hbridge
  simpa using
    (congrArg Neg.neg (EReal.sub_coe_eq_iff_eq_add_coe.mpr hbridge)).symm

/-- **Multivariate Gaussian maximum-entropy bound under matching covariance**: for *every* Borel
probability measure `P` on `EuclideanSpace ℝ ι` with `MemLp id 2 P` (without requiring
`(TauCeti.covMatrix P).PosDef`), `diffEntropyEuclidean P` is bounded above by the differential
entropy of any multivariate Gaussian with covariance `TauCeti.covMatrix P`. -/
theorem diffEntropyEuclidean_le_diffEntropyEuclidean_multivariateGaussian {ι : Type*} [Fintype ι]
    [DecidableEq ι] {P : Measure (EuclideanSpace ℝ ι)} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (m' : EuclideanSpace ℝ ι) :
    diffEntropyEuclidean P ≤
      diffEntropyEuclidean (multivariateGaussian m' (TauCeti.covMatrix P)) := by
  set S := TauCeti.covMatrix P
  by_cases hS : S.PosDef
  · set m := ∫ x, x ∂P
    have hbridge := klDiv_multivariateGaussian_eq_neg_diffEntropyEuclidean_add hP m hS
    have hinv : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne')
    have hquad : ∫ x, ⟪x - m, S⁻¹.toEuclideanLin (x - m)⟫ ∂P = (Fintype.card ι : ℝ) := by
      rw [integral_inner_toEuclideanLin_sub_eq_trace_add hP hS.inv.isHermitian m,
        hinv, Matrix.trace_one, sub_self, map_zero, inner_zero_right, add_zero]
    have hconst : 2⁻¹ * (Fintype.card ι : ℝ) +
        2⁻¹ * ((Fintype.card ι : ℝ) * Real.log (2 * Real.pi) + Real.log S.det) =
        2⁻¹ * (Real.log S.det + (Fintype.card ι : ℝ) * (1 + Real.log (2 * Real.pi))) := by ring
    rw [hquad, hconst] at hbridge
    rw [diffEntropyEuclidean_multivariateGaussian m' hS]
    set C : ℝ := 2⁻¹ * (Real.log S.det + (Fintype.card ι : ℝ) * (1 + Real.log (2 * Real.pi)))
    have hnonneg : (0 : EReal) ≤ (klDiv P (multivariateGaussian m S) : EReal) :=
      EReal.coe_ennreal_nonneg _
    rw [hbridge] at hnonneg
    rcases eq_bot_or_bot_lt (diffEntropyEuclidean P) with hbot | hbot_lt
    · rw [hbot]; exact bot_le
    · lift diffEntropyEuclidean P to ℝ
        using ⟨diffEntropyEuclidean_ne_top_of_memLp_two hP, hbot_lt.ne'⟩ with hval
      rw [← EReal.coe_neg, ← EReal.coe_add] at hnonneg
      have hreal : 0 ≤ -hval + C := by exact_mod_cast hnonneg
      exact EReal.coe_le_coe_iff.mpr (by linarith)
  · have hnot_ac : ¬ P ≪ volume := fun hac ↦ hS (posDef_covMatrix_of_absolutelyContinuous_volume
      hP hac)
    rw [diffEntropyEuclidean_def, relDiffEntropy_of_not_absolutelyContinuous hnot_ac]
    exact bot_le

end MultivariateDiffEntropy
end Papers.arxiv_2605_04246
