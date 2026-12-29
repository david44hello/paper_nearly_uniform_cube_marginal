/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
-- Adapted from TauCeti 8da081f38942, module TauCeti.MeasureTheory.Measure.Haar.NormedSpace.
-- Selected declarations and adjusted imports for Lean 4.37.1. See NOTICE.

public import LogConcaveEntropy278.Prerequisites
public import LogConcaveEntropy278.Port.TauCeti.Analysis.SpecialFunctions.Pow.Real

public section

open _root_.MeasureTheory _root_.MeasureTheory.Measure Metric Module

namespace MeasureTheory.Measure

/-- **Image of an additive Haar measure under an invertible affine map.** The image of `μ` under
`x ↦ c + A x` is `μ` scaled by the reciprocal absolute determinant `|det A|⁻¹`. -/
theorem map_affine_addHaar_eq_smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    (A : E ≃L[ℝ] E) (c : E) :
    μ.map (fun x => c + A x) =
      ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| • μ := by
  have hdet : LinearMap.det (A : E →ₗ[ℝ] E) ≠ 0 := ((A : E ≃ₗ[ℝ] E).isUnit_det').ne_zero
  have hmapA : μ.map A = ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| • μ :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar μ hdet
  calc
    μ.map (fun x ↦ c + A x) = (μ.map A).map (fun y : E ↦ c + y) :=
      (Measure.map_map (by fun_prop) (by fun_prop)).symm
    _ = (ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| • μ).map (fun y : E ↦ c + y) := by
      rw [hmapA]
    _ = ENNReal.ofReal |(LinearMap.det (A : E →ₗ[ℝ] E))⁻¹| • μ := by
      rw [Measure.map_smul _ ((by fun_prop : Measurable fun y : E ↦ c + y).aemeasurable),
        map_add_left_eq_self]

end MeasureTheory.Measure

end
