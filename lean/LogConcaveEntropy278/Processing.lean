-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Basic
public import LogConcaveEntropy278.Density
public import LogConcaveEntropy278.Gibbs

@[expose] public section
noncomputable section

open MeasureTheory InformationTheory
open scoped ENNReal

namespace LogConcaveEntropy278

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}

/-- A property holds almost surely under a density exactly when it holds almost
everywhere on its positive set. -/
theorem ae_densityMeasure_iff (hf : AEMeasurable f μ) {p : X → Prop} :
    (∀ᵐ x ∂densityMeasure μ f, p x) ↔ ∀ᵐ x ∂μ, 0 < f x → p x := by
  rw [densityMeasure, ae_withDensity_iff' hf.ennreal_ofReal]
  simp only [ENNReal.ofReal_ne_zero_iff]

/-- Reweighting by the density ratio recovers the first law. Where both densities
vanish, the ratio can be taken to be zero. -/
theorem densityMeasure_withDensity_div (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hs : ∀ᵐ x ∂μ, 0 < f x → 0 < g x) :
    (densityMeasure μ g).withDensity (fun x => ENNReal.ofReal (f x / g x)) =
      densityMeasure μ f := by
  have hm : AEMeasurable (fun x => f x / g x) μ := hf.div hg
  rw [densityMeasure, ← withDensity_mul₀ hg.ennreal_ofReal hm.ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards [hs] with x hx
  simp only [Pi.mul_apply]
  by_cases h : 0 < g x
  · rw [← ENNReal.ofReal_mul h.le, mul_div_cancel₀ _ h.ne']
  · rw [ENNReal.ofReal_eq_zero.mpr (le_of_not_gt h), zero_mul,
      ENNReal.ofReal_eq_zero.mpr (le_of_not_gt (mt hx h))]

/-- Absolute continuity of two laws is exactly the support condition on their densities. -/
theorem densityMeasure_ac_iff (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    densityMeasure μ f ≪ densityMeasure μ g ↔ ∀ᵐ x ∂μ, 0 < f x → 0 < g x := by
  constructor
  · intro hac
    apply (ae_densityMeasure_iff hf).mp
    exact hac.ae_le ((ae_densityMeasure_iff hg).mpr (.of_forall fun _ h => h))
  · intro hs
    rw [← densityMeasure_withDensity_div hf hg hs]
    exact withDensity_absolutelyContinuous _ _

/-- Identify the log-likelihood ratio under the first law. The Radon–Nikodym
derivative is taken relative to the second law, so the base measure need
not be sigma-finite. -/
theorem llr_densityMeasure [SigmaFinite (densityMeasure μ g)]
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hs : ∀ᵐ x ∂μ, 0 < f x → 0 < g x) :
    llr (densityMeasure μ f) (densityMeasure μ g) =ᵐ[densityMeasure μ f]
      fun x => Real.log (f x / g x) := by
  have hm : AEMeasurable (fun x => f x / g x) μ := hf.div hg
  have hderiv := Measure.rnDeriv_withDensity₀ (densityMeasure μ g)
    (hm.ennreal_ofReal.mono_ac (densityMeasure_ac μ g))
  rw [densityMeasure_withDensity_div hf hg hs] at hderiv
  apply (ae_densityMeasure_iff hf).mpr
  filter_upwards [hs, (ae_densityMeasure_iff hg).mp hderiv] with x hx hx'
  intro h
  rw [llr, hx' (hx h), ENNReal.toReal_ofReal (div_pos h (hx h)).le]

/-- The weighted integral criterion for finite divergence does not require
the two individual entropies to exist. -/
theorem klDiv_densityMeasure_ne_top_iff_of_aemeasurable [SigmaFinite (densityMeasure μ g)]
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (hn : ∀ᵐ x ∂μ, 0 ≤ f x) :
    klDiv (densityMeasure μ f) (densityMeasure μ g) ≠ ∞ ↔
      (∀ᵐ x ∂μ, 0 < f x → 0 < g x) ∧
      Integrable (fun x => f x * Real.log (f x / g x)) μ := by
  rw [klDiv_ne_top_iff, densityMeasure_ac_iff hf hg]
  refine and_congr_right fun hs => ?_
  rw [integrable_congr (llr_densityMeasure hf hg hs), densityMeasure,
    integrable_withDensity_iff_integrable_smul₀' hf.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integrable_congr
  filter_upwards [hn] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

/-- For probability densities the mass correction in the measure-theoretic
divergence cancels. -/
theorem toReal_klDiv_densityMeasure_of_aemeasurable
    [IsProbabilityMeasure (densityMeasure μ f)] [IsProbabilityMeasure (densityMeasure μ g)]
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) (hn : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hfin : klDiv (densityMeasure μ f) (densityMeasure μ g) ≠ ∞) :
    (klDiv (densityMeasure μ f) (densityMeasure μ g)).toReal = kl μ f g := by
  have hac := (klDiv_ne_top_iff.mp hfin).1
  have hs := (densityMeasure_ac_iff hf hg).mp hac
  rw [toReal_klDiv_of_measure_eq hac (by simp),
    integral_congr_ae (llr_densityMeasure hf hg hs), densityMeasure,
    integral_withDensity_eq_integral_toReal_smul₀ hf.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), kl]
  apply integral_congr_ae
  filter_upwards [hn] with x hx
  rw [ENNReal.toReal_ofReal hx, smul_eq_mul]

/-- Finiteness requires both support inclusion and integrability. This excludes
the default real values of division by zero and of a divergent integral. -/
theorem klDiv_densityMeasure_ne_top_iff (hf : Law μ f) (hg : Law μ g) :
    klDiv (densityMeasure μ f) (densityMeasure μ g) ≠ ∞ ↔
      (∀ᵐ x ∂μ, 0 < f x → 0 < g x) ∧
      Integrable (fun x => f x * Real.log (f x / g x)) μ := by
  have := hg.prob
  exact klDiv_densityMeasure_ne_top_iff_of_aemeasurable hf.integrable.aemeasurable
    hg.integrable.aemeasurable (ae_of_all μ hf.nonneg)

/-- The real-valued relative entropy agrees with the finite measure-theoretic KL. -/
theorem toReal_klDiv_densityMeasure (hf : Law μ f) (hg : Law μ g)
    (hfin : klDiv (densityMeasure μ f) (densityMeasure μ g) ≠ ∞) :
    (klDiv (densityMeasure μ f) (densityMeasure μ g)).toReal = kl μ f g := by
  have := hf.prob
  have := hg.prob
  exact toReal_klDiv_densityMeasure_of_aemeasurable hf.integrable.aemeasurable
    hg.integrable.aemeasurable (ae_of_all μ hf.nonneg) hfin

/-- Express the extended divergence in terms of the real integral under the
two density hypotheses guaranteeing finiteness. -/
theorem klDiv_densityMeasure_eq_ofReal (hf : Law μ f) (hg : Law μ g)
    (hs : ∀ᵐ x ∂μ, 0 < f x → 0 < g x)
    (hi : Integrable (fun x => f x * Real.log (f x / g x)) μ) :
    klDiv (densityMeasure μ f) (densityMeasure μ g) = ENNReal.ofReal (kl μ f g) := by
  have hfin := (klDiv_densityMeasure_ne_top_iff hf hg).mpr ⟨hs, hi⟩
  rw [← toReal_klDiv_densityMeasure hf hg hfin, ENNReal.ofReal_toReal hfin]

/-- Integrability of the weighted log ratio also gives the cross integral
needed for entropy estimates. -/
theorem integrable_mul_log_of_integrable_mul_log_div (hf : Law μ f)
    (hs : ∀ᵐ x ∂μ, 0 < f x → 0 < g x)
    (hi : Integrable (fun x => f x * Real.log (f x / g x)) μ) :
    Integrable (fun x => f x * Real.log (g x)) μ := by
  apply (hf.logInt.sub hi).congr
  have hpos : ∀ᵐ x ∂μ, 0 < f x → 0 < f x := .of_forall fun _ h => h
  filter_upwards [mul_log_div_ae hf hpos hs] with x hx
  simp only [Pi.sub_apply, hx, sub_sub_cancel]

variable {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} {p q : Y → ℝ} {T : X → Y}

/-- Data processing with specified output densities. No output integrability
or support hypotheses are needed, even for the individual log densities.
The map identities normalize p and the positive part of q. Negative values of q
outside the support of p have no effect. For two densities use `kl_map` below. -/
theorem kl_map_of_aemeasurable (hf : Law μ f) (hg : Law μ g)
    (hp : AEMeasurable p ν) (hq : AEMeasurable q ν) (hn : ∀ᵐ y ∂ν, 0 ≤ p y)
    (hT : Measurable T)
    (hfp : (densityMeasure μ f).map T = densityMeasure ν p)
    (hgq : (densityMeasure μ g).map T = densityMeasure ν q)
    (hs : ∀ᵐ x ∂μ, 0 < f x → 0 < g x)
    (hi : Integrable (fun x => f x * Real.log (f x / g x)) μ) :
    (∀ᵐ y ∂ν, 0 < p y → 0 < q y) ∧
      Integrable (fun y => p y * Real.log (p y / q y)) ν ∧ kl ν p q ≤ kl μ f g := by
  have := hf.prob
  have := hg.prob
  have : IsProbabilityMeasure (densityMeasure ν p) := by
    rw [← hfp]
    exact (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr hf.prob
  have : IsProbabilityMeasure (densityMeasure ν q) := by
    rw [← hgq]
    exact (Measure.isProbabilityMeasure_map_iff hT.aemeasurable).mpr hg.prob
  have hle := klDiv_map_le (densityMeasure μ f) (densityMeasure μ g) hT
  rw [hfp, hgq] at hle
  have hfg := (klDiv_densityMeasure_ne_top_iff hf hg).mpr ⟨hs, hi⟩
  have hpq := ne_top_of_le_ne_top hfg hle
  obtain ⟨hs', hi'⟩ := (klDiv_densityMeasure_ne_top_iff_of_aemeasurable hp hq hn).mp hpq
  refine ⟨hs', hi', ?_⟩
  rw [← toReal_klDiv_densityMeasure_of_aemeasurable hp hq hn hpq,
    ← toReal_klDiv_densityMeasure hf hg hfg]
  exact ENNReal.toReal_mono hfg hle

/-- The support and integrability conditions for real KL propagate to the
mapped laws along with the inequality. -/
theorem kl_map (hf : Law μ f) (hg : Law μ g) (hp : Law ν p) (hq : Law ν q)
    (hT : Measurable T)
    (hfp : (densityMeasure μ f).map T = densityMeasure ν p)
    (hgq : (densityMeasure μ g).map T = densityMeasure ν q)
    (hs : ∀ᵐ x ∂μ, 0 < f x → 0 < g x)
    (hi : Integrable (fun x => f x * Real.log (f x / g x)) μ) :
    (∀ᵐ y ∂ν, 0 < p y → 0 < q y) ∧
      Integrable (fun y => p y * Real.log (p y / q y)) ν ∧ kl ν p q ≤ kl μ f g :=
  kl_map_of_aemeasurable hf hg hp.integrable.aemeasurable hq.integrable.aemeasurable
    (ae_of_all ν hp.nonneg) hT hfp hgq hs hi

/-- Relative entropy cannot increase under a common measurable map. -/
theorem kl_map_le (hf : Law μ f) (hg : Law μ g) (hp : Law ν p) (hq : Law ν q)
    (hT : Measurable T)
    (hfp : (densityMeasure μ f).map T = densityMeasure ν p)
    (hgq : (densityMeasure μ g).map T = densityMeasure ν q)
    (hs : ∀ᵐ x ∂μ, 0 < f x → 0 < g x)
    (hi : Integrable (fun x => f x * Real.log (f x / g x)) μ) :
    kl ν p q ≤ kl μ f g :=
  (kl_map hf hg hp hq hT hfp hgq hs hi).2.2

/-- A peak bound on the mapped reference law gives an entropy lower bound
with a penalty measured before applying the map. -/
theorem neg_log_sub_kl_le_entropy_map (hf : Law μ f) (hg : Law μ g)
    (hp : Law ν p) (hq : Law ν q) (hT : Measurable T)
    (hfp : (densityMeasure μ f).map T = densityMeasure ν p)
    (hgq : (densityMeasure μ g).map T = densityMeasure ν q)
    (hs : ∀ᵐ x ∂μ, 0 < f x → 0 < g x)
    (hi : Integrable (fun x => f x * Real.log (f x / g x)) μ)
    {M : ℝ} (hpeak : ∀ᵐ y ∂ν, 0 < p y → q y ≤ M) :
    -Real.log M - kl μ f g ≤ entropy ν p := by
  obtain ⟨hs', hi', hle⟩ := kl_map hf hg hp hq hT hfp hgq hs hi
  have hcross := integrable_mul_log_of_integrable_mul_log_div hp hs' hi'
  exact (sub_le_sub_left hle _).trans (neg_log_sub_kl_le_entropy hp hs' hcross hpeak)

/-- Bound the entropy of a mapped law using only the peak of the mapped
reference and the mean density ratio before applying the map. -/
theorem neg_log_sub_log_integral_ratio_le_entropy_map (hf : Law μ f) (hg : Law μ g)
    (hp : Law ν p) (hq : Law ν q) (hT : Measurable T)
    (hfp : (densityMeasure μ f).map T = densityMeasure ν p)
    (hgq : (densityMeasure μ g).map T = densityMeasure ν q)
    (hs : ∀ᵐ x ∂μ, 0 < f x → 0 < g x)
    (hr : Integrable (fun x => f x * (f x / g x)) μ)
    {M : ℝ} (hpeak : ∀ᵐ y ∂ν, 0 < p y → q y ≤ M) :
    -Real.log M - Real.log (∫ x, f x * (f x / g x) ∂μ) ≤ entropy ν p := by
  have hn := ae_of_all μ hg.nonneg
  have hcross := integrable_mul_log_of_integrable_ratio hf hg.integrable hn hs hr
  have hle := kl_le_log_integral_ratio hf hg.integrable hg.mass hn hs hr
  exact (sub_le_sub_left hle _).trans (neg_log_sub_kl_le_entropy_map hf hg hp hq
    hT hfp hgq hs (integrable_mul_log_div hf hs hcross) hpeak)

end LogConcaveEntropy278
