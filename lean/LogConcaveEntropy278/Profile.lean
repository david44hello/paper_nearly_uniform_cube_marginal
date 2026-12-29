-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Basic

@[expose] public section
noncomputable section
open MeasureTheory

namespace LogConcaveEntropy278

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z}

/-- On a fiber of mass `g` and height at most `s`, the tangent bound for the logarithm
replaces `g * log s` by an expression linear in `s`. This includes fibers of mass zero. -/
theorem integral_mul_log_le_profile {a : Z → ℝ} {g s R : ℝ}
    (ha : ∀ z, 0 ≤ a z) (hi : Integrable a ν)
    (hl : Integrable (fun z => a z * Real.log (a z)) ν)
    (hg : g = ∫ z, a z ∂ν) (hs : 0 ≤ s) (hdom : ∀ᵐ z ∂ν, a z ≤ s) (hR : 0 < R) :
    (∫ z, a z * Real.log (a z) ∂ν) ≤
      g * Real.log g + g * Real.log R + (s / R - g) := by
  calc
    _ ≤ ∫ z, a z * Real.log s ∂ν := by
      apply integral_mono_ae hl (hi.mul_const _)
      filter_upwards [hdom] with z hz
      rcases (ha z).eq_or_lt with hzero | hpos
      · simp [← hzero]
      · exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hz) hpos.le
    _ = g * Real.log s := by rw [integral_mul_const, hg]
    _ ≤ _ := by
      have hg0 : 0 ≤ g := hg.symm ▸ integral_nonneg ha
      rcases hg0.eq_or_lt with hzero | hpos
      · simpa [← hzero] using div_nonneg hs hR.le
      have hspos : 0 < s := by
        by_contra! hs0
        apply hpos.not_ge
        rw [hg]
        exact integral_nonpos_of_ae (hdom.mono fun _ hz => hz.trans hs0)
      have ht := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (div_pos hspos hR) hpos)) hpos.le
      rw [Real.log_div (div_pos hspos hR).ne' hpos.ne', Real.log_div hspos.ne' hR.ne',
        mul_sub g (s / R / g), mul_div_cancel₀ _ hpos.ne', mul_one] at ht
      linarith only [ht]

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [SFinite μ] [SFinite ν]
  {f : Y × Z → ℝ} {g s : Y → ℝ} {R : ℝ}

/-- A profile dominating the joint density with mass at most `R` bounds the entropy
difference from below. Only the outer terms of the fiber estimate are integrated. -/
theorem neg_log_le_entropy_sub_of_profile (hf : Law (μ.prod ν) f) (hg : Law μ g)
    (hmarg : ∀ᵐ y ∂μ, g y = ∫ z, f (y, z) ∂ν)
    (hdom : ∀ᵐ p ∂μ.prod ν, f p ≤ s p.1)
    (hs : Integrable s μ) (hR : 0 < R) (hbound : (∫ y, s y ∂μ) ≤ R) :
    -Real.log R ≤ entropy (μ.prod ν) f - entropy μ g := by
  have : (ae ν).NeBot := ae_neBot.mpr (by
    intro hν
    have hm := hf.mass
    simp [hν] at hm)
  have hmain : Integrable (fun y => g y * Real.log (g y) + g y * Real.log R) μ :=
    hg.logInt.add (hg.integrable.mul_const _)
  have hrem : Integrable (fun y => s y / R - g y) μ :=
    (hs.div_const _).sub hg.integrable
  have hle : (∫ p, f p * Real.log (f p) ∂μ.prod ν) ≤
      ∫ y, g y * Real.log (g y) + g y * Real.log R + (s y / R - g y) ∂μ := by
    rw [integral_prod _ hf.logInt]
    apply integral_mono_ae hf.logInt.integral_prod_left (hmain.add hrem)
    filter_upwards [hf.integrable.prod_right_ae, hf.logInt.prod_right_ae, hmarg,
      Measure.ae_ae_of_ae_prod hdom] with y hi hl he hd
    obtain ⟨z, hz⟩ := hd.exists
    exact integral_mul_log_le_profile (fun z => hf.nonneg (y, z)) hi hl he
      ((hf.nonneg (y, z)).trans hz) hd hR
  rw [integral_add hmain hrem, integral_add hg.logInt (hg.integrable.mul_const _),
    integral_sub (hs.div_const _) hg.integrable, integral_mul_const, integral_div, hg.mass,
    one_mul] at hle
  unfold entropy
  linarith only [hle, (div_le_one hR).mpr hbound]

/-- The entropy difference is bounded below by minus the log of the profile mass.
Positivity of the real integral already entails integrability of the profile. -/
theorem neg_log_profile_le_entropy_sub (hf : Law (μ.prod ν) f) (hg : Law μ g)
    (hmarg : ∀ᵐ y ∂μ, g y = ∫ z, f (y, z) ∂ν)
    (hdom : ∀ᵐ p ∂μ.prod ν, f p ≤ s p.1)
    (hR : 0 < R) (hmass : (∫ y, s y ∂μ) = R) :
    -Real.log R ≤ entropy (μ.prod ν) f - entropy μ g := by
  have hs : Integrable s μ := by
    by_contra h
    exact hR.ne' (hmass.symm.trans (integral_undef h))
  exact neg_log_le_entropy_sub_of_profile hf hg hmarg hdom hs hR hmass.le

/-- Entropy bound when the profile mass is at most `(C * √(n / k)) ^ k`. -/
theorem entropy_sub_ge_of_profile_bound (hf : Law (μ.prod ν) f) (hg : Law μ g)
    (hmarg : ∀ᵐ y ∂μ, g y = ∫ z, f (y, z) ∂ν)
    (hdom : ∀ᵐ p ∂μ.prod ν, f p ≤ s p.1) (hs : Integrable s μ)
    {C : ℝ} {n k : ℕ} (hC : 0 < C) (hn : 0 < n) (hk : 0 < k)
    (hbound : (∫ y, s y ∂μ) ≤ (C * Real.sqrt ((n : ℝ) / k)) ^ k) :
    -((k : ℝ) / 2 * Real.log ((n : ℝ) / k) + k * Real.log C) ≤
      entropy (μ.prod ν) f - entropy μ g := by
  have hnk : 0 < (n : ℝ) / k := by positivity
  have hp := Real.sqrt_pos_of_pos hnk
  have hle := neg_log_le_entropy_sub_of_profile hf hg hmarg hdom hs
    (pow_pos (mul_pos hC hp) k) hbound
  rw [Real.log_pow, Real.log_mul hC.ne' hp.ne', Real.log_sqrt hnk.le] at hle
  linarith only [hle]

end LogConcaveEntropy278
