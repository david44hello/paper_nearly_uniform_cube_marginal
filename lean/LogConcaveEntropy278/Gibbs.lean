-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Basic

@[expose] public section
noncomputable section
open MeasureTheory

namespace LogConcaveEntropy278

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g q : X → ℝ}

/-- Relative entropy in nats for densities with respect to a common measure.
Use when the reference is positive wherever the first density is positive, up to a
null set, and the weighted log ratio is integrable. -/
def kl (μ : Measure X) (f g : X → ℝ) : ℝ :=
  ∫ x, f x * Real.log (f x / g x) ∂μ

/-- The weight makes the logarithm identity valid even off the support of the law. -/
theorem mul_log_div_ae (hf : Law μ f)
    (hq : ∀ᵐ x ∂μ, 0 < f x → 0 < q x) (hg : ∀ᵐ x ∂μ, 0 < f x → 0 < g x) :
    (fun x => f x * Real.log (q x / g x)) =ᵐ[μ]
      fun x => f x * Real.log (q x) - f x * Real.log (g x) := by
  filter_upwards [hq, hg] with x hxq hxg
  rcases (hf.nonneg x).eq_or_lt with hx | hx
  · simp [← hx]
  · rw [Real.log_div (hxq hx).ne' (hxg hx).ne', mul_sub]

/-- Finiteness of the two weighted log integrals implies finiteness of the log ratio. -/
theorem integrable_mul_log_div (hf : Law μ f)
    (hg : ∀ᵐ x ∂μ, 0 < f x → 0 < g x)
    (hcross : Integrable (fun x => f x * Real.log (g x)) μ) :
    Integrable (fun x => f x * Real.log (f x / g x)) μ :=
  (hf.logInt.sub hcross).congr (mul_log_div_ae hf (.of_forall fun _ h => h) hg).symm

/-- Relative entropy expressed using the entropy and the cross integral. -/
theorem kl_eq_neg_entropy_sub_integral (hf : Law μ f)
    (hg : ∀ᵐ x ∂μ, 0 < f x → 0 < g x)
    (hcross : Integrable (fun x => f x * Real.log (g x)) μ) :
    kl μ f g = -entropy μ f - ∫ x, f x * Real.log (g x) ∂μ := by
  have hpos : ∀ᵐ x ∂μ, 0 < f x → 0 < f x := .of_forall fun _ h => h
  rw [kl, integral_congr_ae (mul_log_div_ae hf hpos hg), integral_sub hf.logInt hcross,
    entropy, neg_neg]

/-- Change the reference from `g` to `q` with both cross integrals finite. -/
theorem kl_change_reference (hf : Law μ f)
    (hg : ∀ᵐ x ∂μ, 0 < f x → 0 < g x) (hq : ∀ᵐ x ∂μ, 0 < f x → 0 < q x)
    (hfg : Integrable (fun x => f x * Real.log (g x)) μ)
    (hfq : Integrable (fun x => f x * Real.log (q x)) μ) :
    kl μ f g = kl μ f q + ∫ x, f x * Real.log (q x / g x) ∂μ := by
  rw [kl_eq_neg_entropy_sub_integral hf hg hfg, kl_eq_neg_entropy_sub_integral hf hq hfq,
    integral_congr_ae (mul_log_div_ae hf hq hg), integral_sub hfq hfg]
  ring

/-- Supporting line inequality for the log ratio, including zero weights. -/
theorem gibbs_pointwise {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : 0 < a → 0 < b) :
    a - b ≤ a * Real.log (a / b) ∧ (a * Real.log (a / b) = a - b → a = b) := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simp [hb, eq_comm]
  have hpos := div_pos (hs h) h
  have hlog : a * Real.log (a / b) = -(a * Real.log (b / a)) := by
    rw [Real.log_div h.ne' (hs h).ne', Real.log_div (hs h).ne' h.ne', ← mul_neg, neg_sub]
  have hsub : a - b = -(a * (b / a - 1)) := by
    rw [mul_sub, mul_div_cancel₀ _ h.ne', mul_one, neg_sub]
  rw [hlog, hsub, neg_le_neg_iff, neg_inj]
  refine ⟨mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hpos) h.le, ?_⟩
  intro he
  by_contra hne
  have hdiv : b / a ≠ 1 := mt (div_eq_one_iff_eq h.ne').mp (Ne.symm hne)
  exact (mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos hpos hdiv) h).ne he

/-- Gibbs' inequality. The reference density need not have finite entropy. -/
theorem kl_nonneg (hf : Law μ f) (hg : Integrable g μ) (hmass : (∫ x, g x ∂μ) = 1)
    (hn : ∀ᵐ x ∂μ, 0 ≤ g x) (hs : ∀ᵐ x ∂μ, 0 < f x → 0 < g x)
    (hcross : Integrable (fun x => f x * Real.log (g x)) μ) :
    0 ≤ kl μ f g := by
  calc
    0 = ∫ x, f x - g x ∂μ := by rw [integral_sub hf.integrable hg, hf.mass, hmass, sub_self]
    _ ≤ kl μ f g := by
      apply integral_mono_ae (hf.integrable.sub hg) (integrable_mul_log_div hf hs hcross)
      filter_upwards [hn, hs] with x hnx hsx
      exact (gibbs_pointwise (hf.nonneg x) hnx hsx).1

/-- Equality in Gibbs' inequality characterizes agreement of the two densities. -/
theorem kl_eq_zero_iff (hf : Law μ f) (hg : Integrable g μ) (hmass : (∫ x, g x ∂μ) = 1)
    (hn : ∀ᵐ x ∂μ, 0 ≤ g x) (hs : ∀ᵐ x ∂μ, 0 < f x → 0 < g x)
    (hcross : Integrable (fun x => f x * Real.log (g x)) μ) :
    kl μ f g = 0 ↔ f =ᵐ[μ] g := by
  constructor
  · intro hzero
    have hi := integrable_mul_log_div hf hs hcross
    have hnneg : 0 ≤ᵐ[μ] fun x => f x * Real.log (f x / g x) - (f x - g x) := by
      filter_upwards [hn, hs] with x hnx hsx
      exact sub_nonneg.mpr (gibbs_pointwise (hf.nonneg x) hnx hsx).1
    have hsub : Integrable (fun x => f x - g x) μ := hf.integrable.sub hg
    have heq := (integral_eq_zero_iff_of_nonneg_ae hnneg (hi.sub hsub)).mp (by
      rw [integral_sub hi hsub, integral_sub hf.integrable hg, hf.mass, hmass, sub_self, sub_zero]
      exact hzero)
    filter_upwards [hn, hs, heq] with x hnx hsx hx
    exact (gibbs_pointwise (hf.nonneg x) hnx hsx).2 (sub_eq_zero.mp hx)
  · intro heq
    have hz : (fun x => f x * Real.log (f x / g x)) =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [heq] with x hx
      rw [hx]
      by_cases h : g x = 0
      · simp [h]
      · simp [div_self h]
    rw [kl, integral_congr_ae hz, integral_zero]

/-- Entropy is at most the cross entropy against a probability density. -/
theorem entropy_le_cross_entropy (hf : Law μ f) (hg : Integrable g μ)
    (hmass : (∫ x, g x ∂μ) = 1) (hn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hs : ∀ᵐ x ∂μ, 0 < f x → 0 < g x)
    (hcross : Integrable (fun x => f x * Real.log (g x)) μ) :
    entropy μ f ≤ -(∫ x, f x * Real.log (g x) ∂μ) := by
  have h := kl_nonneg hf hg hmass hn hs hcross
  rw [kl_eq_neg_entropy_sub_integral hf hs hcross, sub_nonneg] at h
  exact le_neg.mpr h

/-- A finite mean density ratio gives a finite cross integral. The log ratio is
bounded below by Gibbs' pointwise inequality and above by the logarithm tangent. -/
theorem integrable_mul_log_of_integrable_ratio (hf : Law μ f) (hg : Integrable g μ)
    (hn : ∀ᵐ x ∂μ, 0 ≤ g x) (hs : ∀ᵐ x ∂μ, 0 < f x → 0 < g x)
    (hr : Integrable (fun x => f x * (f x / g x)) μ) :
    Integrable (fun x => f x * Real.log (g x)) μ := by
  have hi : Integrable (fun x => f x * Real.log (f x / g x)) μ := by
    have hm := hf.integrable.aemeasurable
    refine integrable_of_le_of_le (hm.mul (hm.div hg.aemeasurable).log).aestronglyMeasurable
      ?_ ?_ (hf.integrable.sub hg) (hr.sub hf.integrable)
    · filter_upwards [hn, hs] with x hnx hsx
      exact (gibbs_pointwise (hf.nonneg x) hnx hsx).1
    · filter_upwards [hs] with x hsx
      rcases (hf.nonneg x).eq_or_lt with hx | hx
      · simp [← hx]
      · have h := Real.log_le_sub_one_of_pos (div_pos hx (hsx hx))
        simpa only [Pi.sub_apply, mul_sub, mul_one] using mul_le_mul_of_nonneg_left h hx.le
  apply (hf.logInt.sub hi).congr
  have hpos : ∀ᵐ x ∂μ, 0 < f x → 0 < f x := .of_forall fun _ h => h
  filter_upwards [mul_log_div_ae hf hpos hs] with x hx
  simp only [Pi.sub_apply, hx, sub_sub_cancel]

/-- Relative entropy is bounded by the logarithm of the mean density ratio under
`f`. The tangent at that mean gives the Jensen bound. -/
theorem kl_le_log_integral_ratio (hf : Law μ f) (hg : Integrable g μ)
    (hmass : (∫ x, g x ∂μ) = 1) (hn : ∀ᵐ x ∂μ, 0 ≤ g x)
    (hs : ∀ᵐ x ∂μ, 0 < f x → 0 < g x)
    (hr : Integrable (fun x => f x * (f x / g x)) μ) :
    kl μ f g ≤ Real.log (∫ x, f x * (f x / g x) ∂μ) := by
  have hcross := integrable_mul_log_of_integrable_ratio hf hg hn hs hr
  have hi := integrable_mul_log_div hf hs hcross
  let m := ∫ x, f x * (f x / g x) ∂μ
  have tangent (c : ℝ) (hc : 0 < c) : kl μ f g - Real.log c ≤ m / c - 1 := by
    have h : (∫ x, f x * Real.log (f x / g x) - f x * Real.log c ∂μ) ≤
        ∫ x, f x * (f x / g x) / c - f x ∂μ := by
      refine integral_mono_ae (hi.sub (hf.integrable.mul_const _))
        ((hr.div_const c).sub hf.integrable) ?_
      filter_upwards [hs] with x hsx
      rcases (hf.nonneg x).eq_or_lt with hx | hx
      · simp [← hx]
      have hx' := div_pos hx (hsx hx)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hx' hc)
      rw [Real.log_div hx'.ne' hc.ne'] at hlog
      simpa only [mul_sub, mul_one, ← mul_div_assoc] using mul_le_mul_of_nonneg_left hlog hx.le
    rw [integral_sub hi (hf.integrable.mul_const _), integral_mul_const,
      integral_sub (hr.div_const c) hf.integrable, integral_div, hf.mass, one_mul] at h
    exact h
  have h₁ := tangent 1 one_pos
  rw [Real.log_one, sub_zero, div_one] at h₁
  have hm : 1 ≤ m := sub_nonneg.mp ((kl_nonneg hf hg hmass hn hs hcross).trans h₁)
  have hmpos := lt_of_lt_of_le one_pos hm
  have h := tangent m hmpos
  rwa [div_self hmpos.ne', sub_self, sub_nonpos] at h

/-- A bound on the reference density gives a lower bound for entropy with a
relative entropy penalty. Only the values on the support of `f` matter. -/
theorem neg_log_sub_kl_le_entropy (hf : Law μ f)
    (hs : ∀ᵐ x ∂μ, 0 < f x → 0 < g x)
    (hcross : Integrable (fun x => f x * Real.log (g x)) μ)
    {M : ℝ} (hpeak : ∀ᵐ x ∂μ, 0 < f x → g x ≤ M) :
    -Real.log M - kl μ f g ≤ entropy μ f := by
  have h : (∫ x, f x * Real.log (g x) ∂μ) ≤ ∫ x, f x * Real.log M ∂μ := by
    refine integral_mono_ae hcross (hf.integrable.mul_const _) ?_
    filter_upwards [hs, hpeak] with x hsx hmx
    rcases (hf.nonneg x).eq_or_lt with hx | hx
    · simp [← hx]
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (hsx hx) (hmx hx)) hx.le
  rw [integral_mul_const, hf.mass, one_mul] at h
  rw [kl_eq_neg_entropy_sub_integral hf hs hcross]
  linarith

/-- Comparison with the uniform density on a set of finite positive measure. -/
theorem entropy_le_log_measure (hf : Law μ f) {s : Set X} (hs : MeasurableSet s)
    (hs₀ : μ s ≠ 0) (hsfin : μ s ≠ ⊤) (hsupp : ∀ᵐ x ∂μ, 0 < f x → x ∈ s) :
    entropy μ f ≤ Real.log (μ.real s) := by
  let u := s.indicator (fun _ => (μ.real s)⁻¹)
  have hv : 0 < μ.real s := ENNReal.toReal_pos hs₀ hsfin
  have hu : Integrable u μ := (integrable_indicator_iff hs).mpr (integrableOn_const hsfin)
  have hmass : (∫ x, u x ∂μ) = 1 := by
    unfold u
    rw [integral_indicator hs, setIntegral_const, smul_eq_mul, mul_inv_cancel₀ hv.ne']
  have hn : ∀ᵐ x ∂μ, 0 ≤ u x :=
    .of_forall (Set.indicator_nonneg fun _ _ => (inv_pos.mpr hv).le)
  have hpos : ∀ᵐ x ∂μ, 0 < f x → 0 < u x := by
    filter_upwards [hsupp] with x hx
    intro hfx
    simpa only [u, Set.indicator_of_mem (hx hfx)] using inv_pos.mpr hv
  have heq : (fun x => f x * Real.log (u x)) =ᵐ[μ]
      fun x => f x * Real.log (μ.real s)⁻¹ := by
    filter_upwards [hsupp] with x hx
    rcases (hf.nonneg x).eq_or_lt with hfx | hfx
    · simp [← hfx]
    simp only [u, Set.indicator_of_mem (hx hfx)]
  have h := entropy_le_cross_entropy hf hu hmass hn hpos
    ((hf.integrable.mul_const _).congr heq.symm)
  rwa [integral_congr_ae heq, integral_mul_const, hf.mass, one_mul, Real.log_inv, neg_neg] at h

end LogConcaveEntropy278
