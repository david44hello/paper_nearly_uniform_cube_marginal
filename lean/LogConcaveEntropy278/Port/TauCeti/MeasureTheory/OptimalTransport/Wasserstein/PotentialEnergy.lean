/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
-- Adapted from TauCeti 8da081f38942, module TauCeti.MeasureTheory.OptimalTransport.Wasserstein.PotentialEnergy.
-- Selected declarations and adjusted imports for Lean 4.37.1. See NOTICE.

public import LogConcaveEntropy278.Prerequisites
import LogConcaveEntropy278.Port.TauCeti.Data.EReal.Operations
public import LogConcaveEntropy278.Port.TauCeti.Analysis.SpecialFunctions.Pow.Real

public section

noncomputable section

open _root_.MeasureTheory Set
open scoped ENNReal unitInterval RealInnerProductSpace

namespace TauCeti

section Definition

variable {X : Type*} [MeasurableSpace X] {V W : X → ℝ} {μ : Measure X}

/-- The *potential energy* `∫ V dμ` of a measure `μ` in a potential `V : X → ℝ`, as an extended
real. It is `⊤` when the positive part of `V` has infinite integral against `μ`; otherwise it is the
integral of the positive part minus the integral of the negative part, which is `⊥` when only the
latter is infinite. -/
def potentialEnergy (V : X → ℝ) (μ : Measure X) : EReal :=
  if ∫⁻ x, ENNReal.ofReal (V x) ∂μ = ∞ then ⊤
  else (∫⁻ x, ENNReal.ofReal (V x) ∂μ : EReal) - (∫⁻ x, ENNReal.ofReal (-V x) ∂μ : EReal)

/-- When the positive part of the potential has finite integral, the potential energy is the
integral of the positive part minus that of the negative part. -/
theorem potentialEnergy_of_lintegral_ne_top (h : ∫⁻ x, ENNReal.ofReal (V x) ∂μ ≠ ∞) :
    potentialEnergy V μ =
      (∫⁻ x, ENNReal.ofReal (V x) ∂μ : EReal) - (∫⁻ x, ENNReal.ofReal (-V x) ∂μ : EReal) := by
  simp only [potentialEnergy, h, ite_false]

/-- The potential energy is `⊤` exactly when the positive part of the potential has infinite
integral. -/
theorem potentialEnergy_eq_top_iff :
    potentialEnergy V μ = ⊤ ↔ ∫⁻ x, ENNReal.ofReal (V x) ∂μ = ∞ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp only [potentialEnergy, h, ite_true]⟩
  by_contra hV
  rw [potentialEnergy_of_lintegral_ne_top hV, ← EReal.coe_ennreal_toReal hV] at h
  exact (EReal.sub_le_of_le_add (le_add_of_nonneg_right (EReal.coe_ennreal_nonneg _))).not_gt
    (h ▸ EReal.coe_lt_top _)

/-- The potential energy is `⊥` exactly when the positive part of the potential has finite
integral and its negative part has infinite integral. -/
theorem potentialEnergy_eq_bot_iff :
    potentialEnergy V μ = ⊥ ↔
      ∫⁻ x, ENNReal.ofReal (V x) ∂μ ≠ ∞ ∧ ∫⁻ x, ENNReal.ofReal (-V x) ∂μ = ∞ := by
  by_cases hV : ∫⁻ x, ENNReal.ofReal (V x) ∂μ = ∞
  · simp [potentialEnergy, hV]
  rw [potentialEnergy_of_lintegral_ne_top hV, ← EReal.coe_ennreal_toReal hV]
  refine ⟨fun h ↦ ⟨hV, by_contra fun hV' ↦ ?_⟩, fun h ↦ by simp [h.2]⟩
  rw [← EReal.coe_ennreal_toReal hV', ← EReal.coe_sub] at h
  exact EReal.coe_ne_bot _ h

/-- For an integrable potential, the potential energy is the Bochner integral of the potential. -/
theorem potentialEnergy_of_integrable (h : Integrable V μ) :
    potentialEnergy V μ = ((∫ x, V x ∂μ : ℝ) : EReal) := by
  have h₁ := h.lintegral_lt_top.ne
  have h₂ := h.neg.lintegral_lt_top.ne
  simp only [Pi.neg_apply] at h₂
  rw [potentialEnergy_of_lintegral_ne_top h₁,
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part h, EReal.coe_sub,
    EReal.coe_ennreal_toReal h₁, EReal.coe_ennreal_toReal h₂]

/-- An almost everywhere strongly measurable potential is integrable exactly when its potential
energy is finite. -/
theorem integrable_iff_potentialEnergy_ne_top_and_ne_bot (hV : AEStronglyMeasurable V μ) :
    Integrable V μ ↔ potentialEnergy V μ ≠ ⊤ ∧ potentialEnergy V μ ≠ ⊥ := by
  refine ⟨fun h ↦ by simp [potentialEnergy_of_integrable h], fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [Ne, potentialEnergy_eq_top_iff] at h₁
  rw [Ne, potentialEnergy_eq_bot_iff, not_and] at h₂
  refine ⟨hV, (hasFiniteIntegral_iff_norm V).2 ?_⟩
  calc ∫⁻ x, ENNReal.ofReal ‖V x‖ ∂μ
      ≤ ∫⁻ x, (ENNReal.ofReal (V x) + ENNReal.ofReal (-V x)) ∂μ := lintegral_mono fun x ↦ by
        rw [Real.norm_eq_abs, abs_eq_max_neg, ENNReal.ofReal_max]
        exact max_le le_self_add le_add_self
    _ = ∫⁻ x, ENNReal.ofReal (V x) ∂μ + ∫⁻ x, ENNReal.ofReal (-V x) ∂μ :=
      lintegral_add_left' hV.aemeasurable.ennreal_ofReal _
    _ < ∞ := ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 h₁, lt_top_iff_ne_top.2 (h₂ h₁)⟩

/-- The potential energy is monotone in the potential. -/
theorem potentialEnergy_mono (h : V ≤ᵐ[μ] W) : potentialEnergy V μ ≤ potentialEnergy W μ := by
  by_cases hW : ∫⁻ x, ENNReal.ofReal (W x) ∂μ = ∞
  · rw [potentialEnergy_eq_top_iff.2 hW]
    exact le_top
  have hle : ∫⁻ x, ENNReal.ofReal (V x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (W x) ∂μ :=
    lintegral_mono_ae (h.mono fun x hx ↦ ENNReal.ofReal_le_ofReal hx)
  rw [potentialEnergy_of_lintegral_ne_top (ne_top_of_le_ne_top hW hle),
    potentialEnergy_of_lintegral_ne_top hW]
  exact EReal.sub_le_sub (EReal.coe_ennreal_le_coe_ennreal_iff.2 hle)
    (EReal.coe_ennreal_le_coe_ennreal_iff.2
      (lintegral_mono_ae (h.mono fun x hx ↦ ENNReal.ofReal_le_ofReal (neg_le_neg hx))))

/-- The potential energy depends on the potential only up to `μ`-almost everywhere equality. -/
theorem potentialEnergy_congr_ae (h : V =ᵐ[μ] W) : potentialEnergy V μ = potentialEnergy W μ :=
  le_antisymm (potentialEnergy_mono h.le) (potentialEnergy_mono h.symm.le)

/-- A potential bounded below by an integrable function has potential energy `≠ ⊥`. -/
theorem potentialEnergy_ne_bot_of_le (hW : Integrable W μ) (h : W ≤ᵐ[μ] V) :
    potentialEnergy V μ ≠ ⊥ := fun hV ↦ by
  have := potentialEnergy_mono h
  rw [hV, potentialEnergy_of_integrable hW, le_bot_iff] at this
  exact EReal.coe_ne_bot _ this

/-- Adding an integrable function to a potential adds its integral to the potential energy. The
potential itself need not be integrable: if its energy is `⊤` or `⊥`, then so is the energy of the
sum. -/
theorem potentialEnergy_add_of_integrable (hV : AEStronglyMeasurable V μ) (hW : Integrable W μ) :
    potentialEnergy (fun x ↦ V x + W x) μ = potentialEnergy V μ + ((∫ x, W x ∂μ : ℝ) : EReal) := by
  by_cases hVi : Integrable V μ
  · rw [potentialEnergy_of_integrable (V := fun x ↦ V x + W x) (hVi.add hW),
      potentialEnergy_of_integrable hVi, integral_add hVi hW, EReal.coe_add]
  have hVWi : ¬ Integrable (fun x ↦ V x + W x) μ := fun h ↦
    hVi ((h.sub hW).congr (ae_of_all _ fun x ↦ by simp))
  -- Adding an integrable function changes the integral of the positive part by a finite amount.
  have hpos : ∀ {F G : X → ℝ}, Integrable G μ → ∫⁻ x, ENNReal.ofReal (F x + G x) ∂μ = ∞ →
      ∫⁻ x, ENNReal.ofReal (F x) ∂μ = ∞ := fun {F G} hG h ↦ by
    by_contra hF
    refine (lt_of_le_of_lt (lintegral_mono fun x ↦ ENNReal.ofReal_add_le) ?_).ne h
    rw [lintegral_add_right' _ hG.aemeasurable.ennreal_ofReal]
    exact ENNReal.add_lt_top.2 ⟨lt_top_iff_ne_top.2 hF, hG.lintegral_lt_top⟩
  have htop : potentialEnergy (fun x ↦ V x + W x) μ = ⊤ ↔ potentialEnergy V μ = ⊤ := by
    rw [potentialEnergy_eq_top_iff, potentialEnergy_eq_top_iff]
    refine ⟨hpos hW, fun h ↦ hpos (F := fun x ↦ V x + W x) hW.neg ?_⟩
    simpa using h
  by_cases hT : potentialEnergy V μ = ⊤
  · rw [hT, htop.2 hT, EReal.top_add_coe]
  have hB : potentialEnergy V μ = ⊥ := by
    by_contra hB
    exact hVi ((integrable_iff_potentialEnergy_ne_top_and_ne_bot hV).2 ⟨hT, hB⟩)
  have hB' : potentialEnergy (fun x ↦ V x + W x) μ = ⊥ := by
    by_contra hB'
    exact hVWi ((integrable_iff_potentialEnergy_ne_top_and_ne_bot
      (hV.add hW.aestronglyMeasurable)).2 ⟨mt htop.1 hT, hB'⟩)
  rw [hB, hB', EReal.bot_add]

end Definition

end TauCeti
