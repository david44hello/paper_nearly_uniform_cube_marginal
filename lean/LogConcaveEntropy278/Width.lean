-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Horizontal

@[expose] public section
noncomputable section
open MeasureTheory Filter LogConcaveEntropy278.Affine
open scoped Topology

namespace LogConcaveEntropy278.Cube

variable {n k : ℕ} {f : Vec n → ℝ} {M : ℝ}

/-- The potential only matters on the positive set. -/
def potential (f : Vec n → ℝ) (M : ℝ) (x : Vec n) := Real.log M - Real.log (f x)

/-- The cost of the k vertical coordinates, measured relative to the unit cube. -/
def cost (f : Vec n → ℝ) (M : ℝ) (k : ℕ) (x : Vec n) :=
  (k:ℝ) * ((max (roof f M k x) 0)^2 - 1) * weight (roof f M k) k x

namespace BoundedLaw

/-- On a nonempty section use 1-w² = (1-w)(1+w). The empty sections have
zero weight. This avoids any second log-moment hypothesis. -/
theorem cost_eq (f : Vec n → ℝ) (M : ℝ) (hk : 1 ≤ k) (x : Vec n) :
    cost f M k x = -(max (roof f M k x) 0 + 1) *
      (potential f M x * weight (roof f M k) k x) := by
  unfold cost
  by_cases h : roof f M k x ≤ 0
  · simp [weight, max_eq_right h, zero_pow (by omega : k ≠ 0)]
  have hx : 0 < f x := by
    by_contra hx
    simp [roof, hx] at h
  have hk' : (k:ℝ) ≠ 0 := by positivity
  rw [max_eq_left (le_of_not_ge h), roof, ite_eq_left hx, potential]
  field_simp
  ring

theorem integrable_potential (hf : BoundedLaw f M) :
    Integrable (fun x => potential f M x * f x) := by
  simp only [potential, sub_mul, mul_comm (Real.log (f _))]
  exact (hf.integrable.const_mul _).sub' hf.logInt

theorem cost_measurable (hf : BoundedLaw f M) (k : ℕ) : Measurable (cost f M k) :=
  (measurable_const.mul ((((hf.roof_measurable k).max measurable_const).pow_const 2).sub
    measurable_const)).mul (hf.weight_measurable k)

theorem cost_bound (hf : BoundedLaw f M) (hk : 1 ≤ k) (x : Vec n) :
    ‖cost f M k x‖ ≤ 2 * ‖potential f M x * (f x / M)‖ := by
  rw [cost_eq f M hk, norm_mul, norm_neg,
    Real.norm_of_nonneg (add_nonneg (le_max_right _ _) zero_le_one)]
  refine mul_le_mul ?_ (hf.weighted_bound hk (potential f M) x) (norm_nonneg _) (by norm_num)
  linarith [max_le (hf.roof_le_one k x) zero_le_one]

theorem tendsto_cost (hf : BoundedLaw f M) (x : Vec n) :
    Tendsto (fun k => cost f M k x) atTop (𝓝 (-2 * (potential f M x * (f x / M)))) := by
  rcases (hf.nonneg x).eq_or_lt with hx | hx
  · rw [← hx, zero_div, mul_zero, mul_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    simp [cost, weight, roof, ← hx, zero_pow (by omega : k ≠ 0)]
  have hr : Tendsto (fun k : ℕ => max (roof f M k x) 0) atTop (𝓝 1) := by
    have h := tendsto_const_nhds (x := (1:ℝ)) |>.sub
      (tendsto_const_nhds (x := potential f M x) |>.div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_roof_pos hx M] with k hk
    rw [max_eq_left hk.le, roof, ite_eq_left hx, potential]
  have h := (hr.add_const 1).neg.mul ((hf.tendsto_weight x).const_mul (potential f M x))
  rw [one_add_one_eq_two] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (cost_eq f M hk x).symm

theorem tendsto_integral_cost (hf : BoundedLaw f M) :
    Tendsto (fun k => ∫ x, cost f M k x) atTop
      (𝓝 (-2 * ((Real.log M + entropy volume f) / M))) := by
  have hb : Integrable (fun x => potential f M x * (f x / M)) := by
    simp_rw [← mul_div_assoc]
    exact hf.integrable_potential.div_const _
  have h := tendsto_integral_filter_of_dominated_convergence
    (fun x => 2 * ‖potential f M x * (f x / M)‖)
    (Eventually.of_forall fun k => (hf.cost_measurable k).aestronglyMeasurable)
    ((eventually_ge_atTop 1).mono fun _ hk => ae_of_all _ (hf.cost_bound hk))
    (hb.norm.const_mul 2) (ae_of_all _ hf.tendsto_cost)
  have he : (∫ x, potential f M x * f x) = Real.log M + entropy volume f := by
    simp only [potential, sub_mul, mul_comm (Real.log (f _))]
    rw [integral_sub (hf.integrable.const_mul _) hf.logInt, integral_const_mul, hf.mass,
      mul_one, entropy, sub_eq_add_neg]
  simp_rw [integral_const_mul, ← mul_div_assoc, integral_div, he] at h
  exact h

theorem cost_width (hf : BoundedLaw f M) (hk : 1 ≤ k) (hm : 0 < mass (roof f M k) k) :
    (∫ x, cost f M k x) / mass (roof f M k) k =
      (k : ℝ) * (widthSq (roof f M k) k - 1) := by
  let r := roof f M k
  have hi : Integrable (weight r k) := by
    simpa only [one_mul] using hf.integrable_weighted hk (g := fun _ => 1)
      measurable_const (by simpa using hf.integrable)
  have hw : Integrable (fun x => max (r x) 0 ^ 2 * weight r k x) := by
    refine hi.mono' ((((hf.roof_measurable k).max measurable_const).pow_const 2).mul
      (hf.weight_measurable k)).aestronglyMeasurable ?_
    refine ae_of_all _ fun x => ?_
    have hw0 := weight_nonneg r k x
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hw0)]
    exact mul_le_of_le_one_left hw0
      (pow_le_one₀ (le_max_right _ _) (max_le (hf.roof_le_one k x) zero_le_one))
  unfold cost widthSq horizontal
  simp_rw [mul_assoc (k:ℝ), sub_mul, one_mul, ← mul_div_assoc]
  rw [integral_const_mul, integral_sub hw hi, integral_div, mul_div_assoc, sub_div]
  rw [show (∫ x, weight r k x) / mass r k = 1 from div_self hm.ne']

theorem tendsto_widthSq_pow (hf : BoundedLaw f M) :
    Tendsto (fun k => widthSq (roof f M k) k ^ k) atTop
      (𝓝 (Real.exp (-2 * (Real.log M + entropy volume f)))) := by
  have h := hf.tendsto_integral_cost.div hf.tendsto_mass (one_div_pos.mpr hf.pos).ne'
  rw [← mul_div_assoc, div_div_div_cancel_right₀ hf.pos.ne', div_one] at h
  have hs : Tendsto (fun k : ℕ => (k:ℝ) * (widthSq (roof f M k) k - 1))
      atTop (𝓝 (-2 * (Real.log M + entropy volume f))) := by
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hf.eventually_mass_pos] with k hk hm
    exact hf.cost_width hk hm
  simpa only [add_sub_cancel] using Real.tendsto_one_add_pow_exp_of_tendsto hs

end BoundedLaw
end LogConcaveEntropy278.Cube
