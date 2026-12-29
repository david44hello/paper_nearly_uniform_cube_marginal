-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Basic

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace LogConcaveEntropy278

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}

/-- The law with density f relative to μ. -/
def densityMeasure (μ : Measure X) (f : X → ℝ) : Measure X :=
  μ.withDensity fun x => ENNReal.ofReal (f x)

theorem Law.prob (hf : Law μ f) : IsProbabilityMeasure (densityMeasure μ f) := by
  constructor
  rw [densityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrable (ae_of_all _ hf.nonneg),
    hf.mass, ENNReal.ofReal_one]

theorem densityMeasure_ac (μ : Measure X) (f : X → ℝ) : densityMeasure μ f ≪ μ :=
  withDensity_absolutelyContinuous _ _

theorem Law.rnDeriv [SigmaFinite μ] (hf : Law μ f) :
    (fun x => ((densityMeasure μ f).rnDeriv μ x).toReal) =ᵐ[μ] f := by
  filter_upwards [Measure.rnDeriv_withDensity₀ μ
    hf.integrable.aemeasurable.ennreal_ofReal] with x hx
  rw [densityMeasure, hx, ENNReal.toReal_ofReal (hf.nonneg x)]

theorem Law.integral (hf : Law μ f) (g : X → ℝ) :
    (∫ x, g x ∂densityMeasure μ f) = ∫ x, g x * f x ∂μ := by
  rw [densityMeasure, integral_withDensity_eq_integral_toReal_smul₀
    hf.integrable.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun x => by
    simp only [ENNReal.toReal_ofReal (hf.nonneg x), smul_eq_mul, mul_comm])

theorem Law.integrable_iff (hf : Law μ f) {g : X → ℝ} :
    Integrable g (densityMeasure μ f) ↔ Integrable (fun x => g x * f x) μ := by
  rw [densityMeasure, integrable_withDensity_iff_integrable_smul₀'
    hf.integrable.aemeasurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hf.nonneg _), smul_eq_mul, mul_comm]

end LogConcaveEntropy278
