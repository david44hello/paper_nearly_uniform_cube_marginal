-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Box

@[expose] public section
noncomputable section

open MeasureTheory Filter LogConcaveEntropy278.Affine
open scoped Topology

namespace LogConcaveEntropy278.Cube

variable {n k : ℕ} {f : Vec n → ℝ} {M : ℝ}

/-- A finite-entropy density with a positive upper bound. The bound need not
be attained. No symmetry, centering or log-concavity is needed for the limits. -/
structure BoundedLaw (f : Vec n → ℝ) (M : ℝ) : Prop extends Law volume f where
  measurable : Measurable f
  pos : 0 < M
  bound : ∀ x, f x ≤ M

namespace BoundedLaw

theorem roof_measurable (hf : BoundedLaw f M) (k : ℕ) : Measurable (roof f M k) :=
  Measurable.ite (measurableSet_lt measurable_const hf.measurable)
    (measurable_const.sub ((measurable_const.sub hf.measurable.log).div_const _)) measurable_const

theorem weight_measurable (hf : BoundedLaw f M) (k : ℕ) :
    Measurable (weight (roof f M k) k) :=
  ((hf.roof_measurable k).max measurable_const).pow_const _

theorem weight_nonneg (r : Vec n → ℝ) (k : ℕ) (x : Vec n) : 0 ≤ weight r k x :=
  pow_nonneg (le_max_right _ _) _

theorem roof_le_one (hf : BoundedLaw f M) (k : ℕ) (x : Vec n) : roof f M k x ≤ 1 := by
  unfold roof
  split_ifs with hx
  · exact sub_le_self _ (div_nonneg (sub_nonneg.mpr (Real.log_le_log hx (hf.bound x))) (by positivity))
  · norm_num

theorem weight_le (hf : BoundedLaw f M) (hk : 1 ≤ k) (x : Vec n) :
    weight (roof f M k) k x ≤ f x / M := by
  have hk' : (k:ℝ) ≠ 0 := by positivity
  unfold weight roof
  split_ifs with hx
  · have ht : max (1 - (Real.log M - Real.log (f x)) / k) 0 ≤
        Real.exp (-(Real.log M - Real.log (f x)) / k) := by
      refine max_le ?_ (Real.exp_pos _).le
      rw [neg_div]
      linarith [Real.add_one_le_exp (-( (Real.log M - Real.log (f x)) / k))]
    refine (pow_le_pow_left₀ (le_max_right _ _) ht k).trans_eq ?_
    rw [← Real.exp_natCast_mul, mul_div_cancel₀ _ hk', neg_sub, Real.exp_sub,
      Real.exp_log hx, Real.exp_log hf.pos]
  · simp [zero_pow (by omega : k ≠ 0), div_nonneg (hf.nonneg x) hf.pos.le]

theorem eventually_roof_pos {x : Vec n} (hx : 0 < f x) (M : ℝ) :
    ∀ᶠ k : ℕ in atTop, 0 < roof f M k x := by
  have h : ∀ᶠ k : ℕ in atTop, Real.log M - Real.log (f x) < (k:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [h, eventually_ge_atTop 1] with k h hk
  rw [roof, ite_eq_left hx, sub_pos, div_lt_one (by positivity)]
  exact h

theorem tendsto_weight (hf : BoundedLaw f M) (x : Vec n) :
    Tendsto (fun k => weight (roof f M k) k x) atTop (𝓝 (f x / M)) := by
  rcases (hf.nonneg x).eq_or_lt with hx | hx
  · rw [← hx, zero_div]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp [weight, roof, ← hx, zero_pow (by omega : k ≠ 0)]
  have h := Real.tendsto_one_add_div_pow_exp (-(Real.log M - Real.log (f x)))
  rw [neg_sub, Real.exp_sub, Real.exp_log hx, Real.exp_log hf.pos] at h
  refine h.congr' ?_
  filter_upwards [eventually_roof_pos hx M] with k hk
  rw [weight, max_eq_left hk.le, roof, ite_eq_left hx, sub_eq_add_neg (1:ℝ), ← neg_div, neg_sub]

theorem weighted_bound (hf : BoundedLaw f M) (hk : 1 ≤ k) (g : Vec n → ℝ) (x : Vec n) :
    ‖g x * weight (roof f M k) k x‖ ≤ ‖g x * (f x / M)‖ := by
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (weight_nonneg _ _ _),
    Real.norm_of_nonneg (div_nonneg (hf.nonneg x) hf.pos.le)]
  exact mul_le_mul_of_nonneg_left (hf.weight_le hk x) (norm_nonneg _)

theorem integrable_weighted (hf : BoundedLaw f M) (hk : 1 ≤ k) {g : Vec n → ℝ}
    (hm : Measurable g) (hi : Integrable (fun x => g x * f x)) :
    Integrable (fun x => g x * weight (roof f M k) k x) := by
  have hb : Integrable (fun x => g x * (f x / M)) := by
    simp_rw [← mul_div_assoc]
    exact hi.div_const _
  exact hb.mono (hm.mul (hf.weight_measurable k)).aestronglyMeasurable
    (ae_of_all _ (hf.weighted_bound hk g))

theorem tendsto_weighted (hf : BoundedLaw f M) {g : Vec n → ℝ}
    (hm : Measurable g) (hi : Integrable (fun x => g x * f x)) :
    Tendsto (fun k => ∫ x, g x * weight (roof f M k) k x)
      atTop (𝓝 ((∫ x, g x * f x) / M)) := by
  have hb : Integrable (fun x => g x * (f x / M)) := by
    simp_rw [← mul_div_assoc]
    exact hi.div_const _
  rw [← integral_div]
  simp_rw [mul_div_assoc]
  exact tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x * (f x / M)‖)
    (Eventually.of_forall fun k => (hm.mul (hf.weight_measurable k)).aestronglyMeasurable)
    ((eventually_ge_atTop 1).mono fun _ hk => ae_of_all _ (hf.weighted_bound hk g))
    hb.norm (ae_of_all _ fun x => (hf.tendsto_weight x).const_mul (g x))

theorem tendsto_mass (hf : BoundedLaw f M) :
    Tendsto (fun k => mass (roof f M k) k) atTop (𝓝 (1 / M)) := by
  simpa only [mass, one_mul, hf.mass] using
    hf.tendsto_weighted (g := fun _ => 1) measurable_const (by simpa using hf.integrable)

theorem eventually_mass_pos (hf : BoundedLaw f M) :
    ∀ᶠ k : ℕ in atTop, 0 < mass (roof f M k) k :=
  hf.tendsto_mass.eventually (lt_mem_nhds (one_div_pos.mpr hf.pos))

theorem tendsto_horizontal (hf : BoundedLaw f M) {g : Vec n → ℝ}
    (hm : Measurable g) (hi : Integrable (fun x => g x * f x)) :
    Tendsto (fun k => ∫ x, g x * horizontal (roof f M k) k x)
      atTop (𝓝 (∫ x, g x * f x)) := by
  have h := (hf.tendsto_weighted hm hi).div hf.tendsto_mass (one_div_pos.mpr hf.pos).ne'
  rw [div_div_div_cancel_right₀ hf.pos.ne', div_one] at h
  simp_rw [horizontal, ← mul_div_assoc, integral_div]
  exact h

end BoundedLaw
end LogConcaveEntropy278.Cube
