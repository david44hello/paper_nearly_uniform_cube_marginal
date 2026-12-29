-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Basic
public import LogConcaveEntropy278.Affine

@[expose] public section
noncomputable section

open MeasureTheory

namespace LogConcaveEntropy278

variable {n : ℕ} {f : Affine.Vec n → ℝ} {x z : Affine.Vec n}

/-- The log-density drop from the mode contracts along each segment from it. -/
private theorem log_drop_segment
    (hc : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x)))
    (hz : 0 < f z) (hx : 0 < f x) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    0 < f (r • x + (1 - r) • z) ∧
      Real.log (f z) - r * (Real.log (f z) - Real.log (f x)) ≤
        Real.log (f (r • x + (1 - r) • z)) := by
  have hs : r + (1 - r) = 1 := by ring
  refine ⟨hc.1 hx hz hr (sub_nonneg.mpr hr') hs, ?_⟩
  calc
    _ = r * Real.log (f x) + (1 - r) * Real.log (f z) := by ring
    _ ≤ _ := hc.2 hx hz hr (sub_nonneg.mpr hr') hs

/-- Contract towards the mode until the point lies in the bounded superlevel set. -/
private theorem norm_le_of_log_drop
    (hc : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x)))
    (hz : 0 < f z) (hx : 0 < f x) (hbound : f x ≤ f z)
    {C : ℝ} (hC : ∀ y, f z / Real.exp 1 ≤ f y → ‖y‖ ≤ C) :
    ‖x‖ ≤ (C + ‖z‖) * (1 + (Real.log (f z) - Real.log (f x))) := by
  let t := Real.log (f z) - Real.log (f x)
  have ht : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log hx hbound)
  have ht' : 0 < 1 + t := by positivity
  let r := (1 + t)⁻¹
  have hr : 0 ≤ r := (inv_pos.mpr ht').le
  have hr' : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hrt : r * t ≤ 1 := by
    change (1 + t)⁻¹ * t ≤ 1
    rw [← div_eq_inv_mul, div_le_iff₀ ht']
    linarith
  obtain ⟨hy, hlog⟩ := log_drop_segment hc hz hx hr hr'
  have hlevel := Real.exp_le_exp.mpr ((sub_le_sub_left hrt (Real.log (f z))).trans hlog)
  rw [Real.exp_sub, Real.exp_log hz, Real.exp_log hy] at hlevel
  have hz' : ‖(1 - r) • z‖ ≤ ‖z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr')]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hr)
  have hnorm := norm_sub_le (r • x + (1 - r) • z) ((1 - r) • z)
  rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr] at hnorm
  apply (div_le_iff₀ ht').mp
  rw [div_eq_inv_mul]
  exact hnorm.trans (add_le_add (hC _ hlevel) hz')

/-- The density at the midpoint absorbs the square of the log-density drop. -/
private theorem sq_log_drop_mul_le
    (hc : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x)))
    (hz : 0 < f z) (hx : 0 < f x) (hbound : f x ≤ f z) :
    (1 + (Real.log (f z) - Real.log (f x))) ^ 2 * f x ≤
      4 ^ 2 * f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • z) := by
  let t := Real.log (f z) - Real.log (f x)
  have ht : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log hx hbound)
  have hpoly : (1 + t) ^ 2 ≤ 4 ^ 2 * Real.exp (t / 2) := by
    have h : 1 + t ≤ 4 * Real.exp (t / 4) := by linarith [Real.add_one_le_exp (t / 4)]
    have he : Real.exp (t / 4) ^ 2 = Real.exp (t / 2) := by
      rw [sq, ← Real.exp_add, show t / 4 + t / 4 = t / 2 by ring]
    rw [← he, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h 2
  obtain ⟨hy, hlog⟩ := log_drop_segment hc hz hx (r := 1 / 2) (by norm_num) (by norm_num)
  norm_num only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hy hlog
  have hmid : Real.exp (t / 2) * f x ≤ f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • z) := by
    have he : t / 2 + Real.log (f x) ≤ Real.log (f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • z)) := by
      dsimp only [t]
      linarith only [hlog]
    have h := Real.exp_le_exp.mpr he
    rwa [Real.exp_add, Real.exp_log hx, Real.exp_log hy] at h
  exact (mul_le_mul_of_nonneg_right hpoly hx.le).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmid (sq_nonneg _))

/-- A log-concave density with a mode and a compact superlevel set at the mode
height divided by `exp 1` has finite second moments in every coordinate. -/
theorem finiteSecondMoments_of_mode {n : ℕ} {f : Affine.Vec n → ℝ} {z : Affine.Vec n}
    (hn : ∀ x, 0 ≤ f x) (hm : (∫ x, f x) = 1) (hu : UpperSemicontinuous f)
    (hc : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x)))
    (hz : 0 < f z) (hbound : ∀ x, f x ≤ f z)
    (hcompact : IsCompact {x | f z / Real.exp 1 ≤ f x}) :
    Affine.FiniteSecondMoments f := by
  have hf : Integrable f := by
    by_contra h
    exact one_ne_zero (hm.symm.trans (integral_undef h))
  have hmid := (hf.comp_add_right ((1 / 2 : ℝ) • z)).comp_smul (by norm_num : (1 / 2 : ℝ) ≠ 0)
  obtain ⟨C, hC⟩ := hcompact.isBounded.exists_norm_le
  intro i
  have hi : Continuous (fun x : Affine.Vec n => x i ^ 2) := by fun_prop
  refine (hmid.const_mul ((C + ‖z‖) ^ 2 * 4 ^ 2)).mono'
    (hi.measurable.mul hu.measurable).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hn x))]
  rcases (hn x).eq_or_lt with hx | hx
  · rw [← hx, mul_zero]
    exact mul_nonneg (by positivity) (hn _)
  have hxi : |x i| ≤ (C + ‖z‖) * (1 + (Real.log (f z) - Real.log (f x))) :=
    (norm_le_pi_norm x i).trans (norm_le_of_log_drop hc hz hx (hbound x) hC)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hxi 2
  rw [sq_abs, mul_pow] at hsq
  refine (mul_le_mul_of_nonneg_right hsq hx.le).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (sq_log_drop_mul_le hc hz hx (hbound x)) (sq_nonneg _)

end LogConcaveEntropy278
