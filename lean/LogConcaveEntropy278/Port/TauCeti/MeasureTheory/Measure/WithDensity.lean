/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
-- Adapted from TauCeti 8da081f38942, module TauCeti.MeasureTheory.Measure.WithDensity.
-- Selected declarations and adjusted imports for Lean 4.37.1. See NOTICE.

public import LogConcaveEntropy278.Prerequisites
import LogConcaveEntropy278.Port.TauCeti.MeasureTheory.Measure.Haar.NormedSpace

public section

open _root_.MeasureTheory

open scoped ENNReal NNReal

namespace MeasurableEmbedding

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **A pulled-back weight is pushed forward along a measurable embedding.** Unlike
`MeasureTheory.Measure.map_withDensity_comp`, no measurability of the weight `g` is needed. -/
theorem map_withDensity_comp {μ : Measure α} {f : α → β}
    (hf : MeasurableEmbedding f) (g : β → ℝ≥0∞) :
    (μ.withDensity (g ∘ f)).map f = (μ.map f).withDensity g := by
  ext s hs
  rw [Measure.map_apply hf.measurable hs, withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs, ← lintegral_indicator (hf.measurable hs), ← lintegral_indicator hs,
    hf.lintegral_map]
  exact lintegral_congr fun x ↦ Set.indicator_comp_right f

end MeasurableEmbedding

namespace MeasurableEquiv

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- **A weight travels with the measure it weights.** Pushing `μ.withDensity f` forward along a
measurable equivalence `e` gives the pushforward of `μ` weighted by `f ∘ e.symm`. The weight `f`
is arbitrary; no measurability of it is required. -/
theorem map_withDensity (e : α ≃ᵐ β) (μ : Measure α) (f : α → ℝ≥0∞) :
    (μ.withDensity f).map e = (μ.map e).withDensity fun y => f (e.symm y) := by
  simpa [Function.comp_def] using e.measurableEmbedding.map_withDensity_comp (μ := μ) (f ∘ e.symm)

end MeasurableEquiv

namespace MeasureTheory.Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E]

/-- **Change of variables for a density under an invertible affine map.** The image of
`μ.withDensity g` under `x ↦ c + A x` is `μ` weighted by the substituted density
`y ↦ g (A⁻¹ (y - c))`, scaled by the constant Jacobian factor `|det A|⁻¹`. -/
theorem map_affine_withDensity (μ : Measure E) [μ.IsAddHaarMeasure] (A : E ≃L[ℝ] E) (c : E)
    (g : E → ℝ≥0∞) :
    (μ.withDensity g).map (fun x => c + A x) =
      μ.withDensity fun y =>
        ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| * g (A.symm (y - c)) := by
  let e : E ≃ᵐ E := A.toHomeomorph.toMeasurableEquiv.trans (MeasurableEquiv.addLeft c)
  have he : (e : E → E) = fun x ↦ c + A x := by funext x; simp [e]
  rw [← he, MeasurableEquiv.map_withDensity, he, Measure.map_affine_addHaar_eq_smul,
    withDensity_smul_measure, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext y
  simp [e, neg_add_eq_sub]

end MeasureTheory.Measure

