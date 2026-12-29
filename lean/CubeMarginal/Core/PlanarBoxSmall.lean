-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.BodyTools
public import CubeMarginal.Core.BoxZero
public import CubeMarginal.Core.PlanarNearTools
public import CubeMarginal.Core.PlanarSymmetric
public import CubeMarginal.Core.PlanarOdd
public import CubeMarginal.Core.NearSquareDefs
public import CubeMarginal.Core.GapProduct
public import CubeMarginal.Core.MatrixLogFirst

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

local notation "Tₚ" => (2 * Real.pi)

/-! ### The odd part of the support function -/

/-- The odd part of the support function. -/
private def planarBoxSmall_odd (A : Set (Vec 2)) (t : ℝ) : ℝ :=
  (planarSupport A t - planarSupport A (t + Real.pi)) / 2

private lemma planarBoxSmall_support_shift {B : Set (Vec 2)} (hB : ConvexBody B) (w : Vec 2)
    (t : ℝ) :
    planarSupport ((fun y => LinearEquiv.refl ℝ (Vec 2) y + w) '' B) t =
      planarSupport B t + (w 0 * Real.cos t + w 1 * Real.sin t) := by
  have hA : ConvexBody ((fun y => LinearEquiv.refl ℝ (Vec 2) y + w) '' B) := hB.affine_image _ _
  obtain ⟨ha, a, ha', ea⟩ := planarOdd_support hA t
  obtain ⟨hb, b, hb', eb⟩ := planarOdd_support hB t
  have hd (y : Vec 2) : planarOdd_dot (planarOdd_dir t) (LinearEquiv.refl ℝ (Vec 2) y + w) =
      planarOdd_dot (planarOdd_dir t) y + (w 0 * Real.cos t + w 1 * Real.sin t) := by
    simp only [planarOdd_dot, planarOdd_dir, Fin.sum_univ_two, LinearEquiv.refl_apply,
      Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  apply le_antisymm
  · obtain ⟨y, hy, rfl⟩ := ha'
    have h1 := hb y hy
    have h2 := (hd y).symm.trans ea
    linarith
  · have h1 := ha _ ⟨b, hb', rfl⟩
    have h2 := hd b
    have h3 : planarOdd_dot (planarOdd_dir t) (LinearEquiv.refl ℝ (Vec 2) b + w) ≤
      planarSupport ((fun y => LinearEquiv.refl ℝ (Vec 2) y + w) '' B) t := h1
    linarith

private lemma planarBoxSmall_odd_shift {B : Set (Vec 2)} (hB : ConvexBody B) (w : Vec 2) (t : ℝ) :
    planarBoxSmall_odd ((fun y => LinearEquiv.refl ℝ (Vec 2) y + w) '' B) t =
      planarBoxSmall_odd B t + (w 0 * Real.cos t + w 1 * Real.sin t) := by
  unfold planarBoxSmall_odd
  rw [planarBoxSmall_support_shift hB, planarBoxSmall_support_shift hB, Real.cos_add_pi,
    Real.sin_add_pi]
  ring

private lemma planarBoxSmall_odd_lip {A : Set (Vec 2)} (hA : ConvexBody A) :
    ∃ C : NNReal, LipschitzWith C (planarBoxSmall_odd A) := by
  obtain ⟨C, hC⟩ := (planar_area hA).1
  refine ⟨C, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have h1 := hC.dist_le_mul x y
  have h2 := hC.dist_le_mul (x + Real.pi) (y + Real.pi)
  rw [dist_add_right] at h2
  rw [Real.dist_eq (planarSupport A x)] at h1
  rw [Real.dist_eq (planarSupport A (x + Real.pi))] at h2
  rw [Real.dist_eq (planarBoxSmall_odd A x)]
  have e : planarBoxSmall_odd A x - planarBoxSmall_odd A y =
      ((planarSupport A x - planarSupport A y) -
        (planarSupport A (x + Real.pi) - planarSupport A (y + Real.pi))) / 2 := by
    unfold planarBoxSmall_odd; ring
  obtain ⟨h3, h4⟩ := abs_le.mp h1
  obtain ⟨h5, h6⟩ := abs_le.mp h2
  rw [e, abs_le]
  constructor <;> linarith

private lemma planarBoxSmall_odd_cont {A : Set (Vec 2)} (hA : ConvexBody A) :
    Continuous (planarBoxSmall_odd A) := by
  obtain ⟨C, hC⟩ := planarBoxSmall_odd_lip hA
  exact hC.continuous

private lemma planarBoxSmall_odd_anti (A : Set (Vec 2)) (t : ℝ) :
    planarBoxSmall_odd A (t + Real.pi) = -planarBoxSmall_odd A t := by
  have h := planarOdd_periodic A t
  have e : t + Real.pi + Real.pi = t + Tₚ := by ring
  unfold planarBoxSmall_odd
  rw [e, h]
  ring

/-! ### The normal form -/

private lemma planarBoxSmall_normal {B : Set (Vec 2)} (hB : ConvexBody B) :
    ∃ A : Set (Vec 2), ConvexBody A ∧ bodyGap A = bodyGap B ∧ skew A = skew B ∧
      boxDist A = boxDist B ∧ cov (unif A) = 1 ∧
      (∫ t in (0 : ℝ)..Tₚ, Real.cos t * planarBoxSmall_odd A t) = 0 ∧
      (∫ t in (0 : ℝ)..Tₚ, Real.sin t * planarBoxSmall_odd A t) = 0 := by
  obtain ⟨T, c, hD, -, hcov⟩ := planarNear_whiten hB
  obtain ⟨D, hDe⟩ : ∃ D, D = (fun y => T y + c) '' B := ⟨_, rfl⟩
  rw [← hDe] at hD hcov
  have hu := planarBoxSmall_odd_cont hD
  obtain ⟨a, ha⟩ : ∃ a, a = ∫ t in (0 : ℝ)..Tₚ, Real.cos t * planarBoxSmall_odd D t := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = ∫ t in (0 : ℝ)..Tₚ, Real.sin t * planarBoxSmall_odd D t := ⟨_, rfl⟩
  obtain ⟨w, hw0, hw1⟩ : ∃ w : Vec 2, w 0 = -a / Real.pi ∧ w 1 = -b / Real.pi :=
    ⟨![-a / Real.pi, -b / Real.pi], rfl, rfl⟩
  have i1 : IntervalIntegrable (fun t => Real.cos t * planarBoxSmall_odd D t) volume 0 Tₚ :=
    (Real.continuous_cos.mul hu).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun t => Real.sin t * planarBoxSmall_odd D t) volume 0 Tₚ :=
    (Real.continuous_sin.mul hu).intervalIntegrable _ _
  have j1 : IntervalIntegrable (fun t => w 0 * Real.cos t ^ 2) volume 0 Tₚ :=
    (continuous_const.mul (Real.continuous_cos.pow 2)).intervalIntegrable _ _
  have j2 : IntervalIntegrable (fun t => w 1 * Real.sin t ^ 2) volume 0 Tₚ :=
    (continuous_const.mul (Real.continuous_sin.pow 2)).intervalIntegrable _ _
  have j3 : IntervalIntegrable (fun t => w 0 * (Real.sin t * Real.cos t)) volume 0 Tₚ :=
    (continuous_const.mul (Real.continuous_sin.mul Real.continuous_cos)).intervalIntegrable _ _
  have j4 : IntervalIntegrable (fun t => w 1 * (Real.sin t * Real.cos t)) volume 0 Tₚ :=
    (continuous_const.mul (Real.continuous_sin.mul Real.continuous_cos)).intervalIntegrable _ _
  have k1 : (∫ t in (0 : ℝ)..Tₚ, Real.cos t ^ 2) = Real.pi := by
    rw [integral_cos_sq]; simp
  have k2 : (∫ t in (0 : ℝ)..Tₚ, Real.sin t ^ 2) = Real.pi := by
    rw [integral_sin_sq]; simp
  have k3 : (∫ t in (0 : ℝ)..Tₚ, Real.sin t * Real.cos t) = 0 := by
    rw [integral_sin_mul_cos₁]; simp
  refine ⟨(fun y => LinearEquiv.refl ℝ (Vec 2) y + w) '' D, hD.affine_image _ _, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · rw [bodyGap_image _ _ hD, hDe, bodyGap_image _ _ hB]
  · rw [skew_image, hDe, skew_image]
  · rw [boxDist_image _ _ hD, hDe, boxDist_image _ _ hB]
  · have hL := planarNear_logLaw_unif hD
    change LogConcaveEntropy278.Affine.cov
      (unif ((fun y => LinearEquiv.refl ℝ (Vec 2) y + w) '' D)) = 1
    rw [planarNear_unif_affine, LogConcaveEntropy278.Affine.cov_transform _ _ hL.law hL.moments,
      LogConcaveEntropy278.Affine.mat_refl, Matrix.transpose_one, mul_one, one_mul]
    exact hcov
  · have e : (fun t => Real.cos t *
        planarBoxSmall_odd ((fun y => LinearEquiv.refl ℝ (Vec 2) y + w) '' D) t) =
        fun t => Real.cos t * planarBoxSmall_odd D t +
          (w 0 * Real.cos t ^ 2 + w 1 * (Real.sin t * Real.cos t)) := by
      funext t
      rw [planarBoxSmall_odd_shift hD]
      ring
    rw [e, intervalIntegral.integral_add i1 (j1.add j4), intervalIntegral.integral_add j1 j4,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, k1, k3, ← ha, hw0]
    field_simp
    ring
  · have e : (fun t => Real.sin t *
        planarBoxSmall_odd ((fun y => LinearEquiv.refl ℝ (Vec 2) y + w) '' D) t) =
        fun t => Real.sin t * planarBoxSmall_odd D t +
          (w 0 * (Real.sin t * Real.cos t) + w 1 * Real.sin t ^ 2) := by
      funext t
      rw [planarBoxSmall_odd_shift hD]
      ring
    rw [e, intervalIntegral.integral_add i2 (j3.add j2), intervalIntegral.integral_add j3 j2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, k2, k3, ← hb, hw1]
    field_simp
    ring

/-! ### The energy of the odd part -/

private lemma planarBoxSmall_coeff {A : Set (Vec 2)} (hA : ConvexBody A)
    (n : ℤ) (L : ℂ →L[ℝ] ℝ) :
    planarOdd_coeff (planarBoxSmall_odd A) n L =
      (planarOdd_coeff (planarSupport A) n L - planarOdd_coeff (planarSupport (-A)) n L) / 2 := by
  have hN := planarOdd_neg_body hA
  have hc : Continuous (fun t => L (planarOdd_kernel n t)) :=
    L.continuous.comp (planarOdd_kernel_cont n)
  have ha : IntervalIntegrable (fun t => L (planarOdd_kernel n t) * planarSupport A t)
      volume 0 Tₚ := (hc.mul (planarOdd_support_cont hA)).intervalIntegrable (μ := volume) 0 Tₚ
  have hb : IntervalIntegrable (fun t => L (planarOdd_kernel n t) * planarSupport (-A) t)
      volume 0 Tₚ := (hc.mul (planarOdd_support_cont hN)).intervalIntegrable (μ := volume) 0 Tₚ
  have he : (fun t => L (planarOdd_kernel n t) * planarBoxSmall_odd A t) =
      fun t => (L (planarOdd_kernel n t) * planarSupport A t -
        L (planarOdd_kernel n t) * planarSupport (-A) t) / 2 := by
    funext t
    rw [planarOdd_support_neg, planarBoxSmall_odd]
    ring
  unfold planarOdd_coeff
  rw [he, intervalIntegral.integral_div, intervalIntegral.integral_sub ha hb]
  ring

private lemma planarBoxSmall_volume_mid {A : Set (Vec 2)} (hA : ConvexBody A) :
    volume.real (planarOdd_mid A (-A)) = (1 + skew A) * volume.real A := by
  have hv := planarOdd_volume hA
  rw [planarOdd_symm_mid, skew]
  field_simp
  ring

private lemma planarBoxSmall_sum {A : Set (Vec 2)} (hA : ConvexBody A) :
    HasSum (fun n : ℤ => Real.pi * ((n : ℝ) ^ 2 * planarOdd_mode (planarBoxSmall_odd A) n -
      planarOdd_mode (planarBoxSmall_odd A) n)) (volume.real A * skew A) := by
  have hN := planarOdd_neg_body hA
  have hS := planarOdd_mid_body hA hN
  have h1 := planarOdd_area_modes hA
  have h2 := planarOdd_area_modes hN
  have h3 := planarOdd_area_modes hS
  have h := ((h1.add h2).div_const 2).sub h3
  rw [planarOdd_p_neg, planarOdd_neg_volume, planarOdd_p_symm hA,
    planarBoxSmall_volume_mid hA] at h
  have e : (planarOdd_p A ^ 2 - volume.real A + (planarOdd_p A ^ 2 - volume.real A)) / 2 -
      (planarOdd_p A ^ 2 - (1 + skew A) * volume.real A) = volume.real A * skew A := by ring
  rw [e] at h
  refine h.congr_fun fun n => ?_
  simp only [planarOdd_mode_weight, planarOdd_p_neg, planarOdd_p_symm hA]
  simp only [planarOdd_mode, planarBoxSmall_coeff hA, planarOdd_coeff_mid hA hN]
  ring

private lemma planarBoxSmall_kernel (n : ℤ) (t : ℝ) :
    planarOdd_kernel n t = Complex.exp (((-((n : ℝ) * t) : ℝ) : ℂ) * Complex.I) := by
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  refine (AddCircle.fourier_coe_apply (T := Tₚ) (n := -n) (x := t)).trans ?_
  congr 1
  push_cast
  field_simp

private lemma planarBoxSmall_mode_one {A : Set (Vec 2)}
    (hc : (∫ t in (0 : ℝ)..Tₚ, Real.cos t * planarBoxSmall_odd A t) = 0)
    (hs : (∫ t in (0 : ℝ)..Tₚ, Real.sin t * planarBoxSmall_odd A t) = 0)
    {n : ℤ} (hn : n = 1 ∨ n = -1) : planarOdd_mode (planarBoxSmall_odd A) n = 0 := by
  have h1 : planarOdd_coeff (planarBoxSmall_odd A) n Complex.reCLM = 0 := by
    have e : (fun t => Complex.reCLM (planarOdd_kernel n t) * planarBoxSmall_odd A t) =
        fun t => Real.cos t * planarBoxSmall_odd A t := by
      funext t
      rw [planarBoxSmall_kernel, Complex.reCLM_apply, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
      rcases hn with rfl | rfl <;> simp
    rw [planarOdd_coeff, e, hc, mul_zero]
  have h2 : planarOdd_coeff (planarBoxSmall_odd A) n Complex.imCLM = 0 := by
    have e : (fun t => Complex.imCLM (planarOdd_kernel n t) * planarBoxSmall_odd A t) =
        fun t => -(n : ℝ) * (Real.sin t * planarBoxSmall_odd A t) := by
      funext t
      rw [planarBoxSmall_kernel, Complex.imCLM_apply, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
      rcases hn with rfl | rfl <;> simp
    rw [planarOdd_coeff, e, intervalIntegral.integral_const_mul, hs, mul_zero, mul_zero]
  rw [planarOdd_mode, h1, h2]
  ring

private lemma planarBoxSmall_mode_zero {A : Set (Vec 2)} (hA : ConvexBody A) :
    planarOdd_mode (planarBoxSmall_odd A) 0 = 0 := by
  have h := planarOdd_p_neg A
  unfold planarOdd_p at h
  have h' := mul_left_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne' h
  rw [planarOdd_mode, planarOdd_coeff_im_zero, planarBoxSmall_coeff hA, h']
  ring

private lemma planarBoxSmall_energy {A : Set (Vec 2)} (hA : ConvexBody A)
    (hc : (∫ t in (0 : ℝ)..Tₚ, Real.cos t * planarBoxSmall_odd A t) = 0)
    (hs : (∫ t in (0 : ℝ)..Tₚ, Real.sin t * planarBoxSmall_odd A t) = 0) :
    (∫ t in (0 : ℝ)..Tₚ, deriv (planarBoxSmall_odd A) t ^ 2) ≤
      3 * (volume.real A * skew A) := by
  have hp := Real.pi_pos
  obtain ⟨C, hC⟩ := planarBoxSmall_odd_lip hA
  have he : planarBoxSmall_odd A Tₚ = planarBoxSmall_odd A 0 := by
    have h1 := planarBoxSmall_odd_anti A 0
    have h2 := planarBoxSmall_odd_anti A (0 + Real.pi)
    have e : (0 : ℝ) + Real.pi + Real.pi = Tₚ := by ring
    rw [e, h1, neg_neg] at h2
    exact h2
  have h1 := planarOdd_deriv_parseval hC he
  have h2 := (planarBoxSmall_sum hA).mul_left (4 / (3 * Real.pi))
  have h := hasSum_le (fun n : ℤ => ?_) h1 h2
  · have hn : 0 ≤ volume.real A * skew A :=
      mul_nonneg (planarOdd_volume hA).le (planarOdd_skew_nonneg hA)
    have h' := mul_le_mul_of_nonneg_left h planarOdd_period_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ planarOdd_period_pos.ne', one_mul] at h'
    have e : Tₚ * (4 / (3 * Real.pi) * (volume.real A * skew A)) =
        8 / 3 * (volume.real A * skew A) := by
      field_simp
      ring
    rw [e] at h'
    linarith
  · obtain ⟨m, hm⟩ : ∃ m, m = planarOdd_mode (planarBoxSmall_odd A) n := ⟨_, rfl⟩
    have hm0 : 0 ≤ m := by
      rw [hm, planarOdd_mode]
      positivity
    have e : 4 / (3 * Real.pi) * (Real.pi * ((n : ℝ) ^ 2 * m - m)) =
        4 / 3 * ((n : ℝ) ^ 2 * m - m) := by
      field_simp
    rw [← hm, e]
    by_cases hz : n = 0 ∨ n = 1 ∨ n = -1
    · have hm1 : m = 0 := by
        rcases hz with h0 | h0
        · rw [hm, h0, planarBoxSmall_mode_zero hA]
        · rw [hm, planarBoxSmall_mode_one hc hs h0]
      rw [hm1]
      simp
    · have h4 : (4 : ℤ) ≤ n ^ 2 := by
        have h5 : n ≤ -2 ∨ 2 ≤ n := by omega
        rcases h5 with h5 | h5 <;> nlinarith
      have h4' : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast h4
      nlinarith

private lemma planarBoxSmall_sup {u : ℝ → ℝ} {C : NNReal} (hC : LipschitzWith C u)
    (hp : ∀ t, u (t + Real.pi) = -u t) {δ : ℝ} (hδ : 0 < δ)
    (hE : (∫ t in (0 : ℝ)..Tₚ, deriv u t ^ 2) ≤ δ ^ 2) (t : ℝ) : |u t| ≤ 2 * δ := by
  have hpi := Real.pi_pos
  have hper : Function.Periodic (fun t => |u t|) Real.pi := fun t => by
    simp only [hp, abs_neg]
  obtain ⟨s, hs, he⟩ := hper.exists_mem_Ico₀ hpi t
  have he' : |u t| = |u s| := he
  rw [he']
  have hle : s ≤ s + Real.pi := by linarith
  have hend : s + Real.pi ≤ Tₚ := by linarith [hs.2]
  have hf : AbsolutelyContinuousOnInterval u s (s + Real.pi) :=
    hC.lipschitzOnWith.absolutelyContinuousOnInterval
  have h1 : (∫ x in s..(s + Real.pi), deriv u x) = u (s + Real.pi) - u s :=
    hf.integral_deriv_eq_sub
  rw [hp] at h1
  have i1 : IntervalIntegrable (deriv u) volume s (s + Real.pi) := hf.intervalIntegrable_deriv
  have i0 : IntervalIntegrable (fun x => deriv u x ^ 2) volume 0 Tₚ := planarOdd_deriv_sq hC
  have i2 : IntervalIntegrable (fun x => deriv u x ^ 2) volume s (s + Real.pi) := by
    refine i0.mono_set ?_
    rw [uIcc_of_le hle, uIcc_of_le planarOdd_period_pos.le]
    exact Icc_subset_Icc hs.1 hend
  have i4 : IntervalIntegrable (fun x => deriv u x ^ 2 / (2 * δ)) volume s (s + Real.pi) :=
    i2.div_const _
  have i5 : IntervalIntegrable (fun _ : ℝ => δ / 2) volume s (s + Real.pi) :=
    intervalIntegrable_const
  have i3 : IntervalIntegrable (fun x => deriv u x ^ 2 / (2 * δ) + δ / 2) volume
      s (s + Real.pi) := i4.add i5
  have h2 : (∫ x in s..(s + Real.pi), (deriv u x ^ 2 / (2 * δ) + δ / 2)) =
      (∫ x in s..(s + Real.pi), deriv u x ^ 2) / (2 * δ) + Real.pi * (δ / 2) := by
    rw [intervalIntegral.integral_add i4 i5, intervalIntegral.integral_div,
      intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left]
  have ham (x : ℝ) : |x| ≤ x ^ 2 / (2 * δ) + δ / 2 := by
    have h : 0 ≤ (|x| - δ) ^ 2 / (2 * δ) := by positivity
    have e : (|x| - δ) ^ 2 / (2 * δ) = x ^ 2 / (2 * δ) + δ / 2 - |x| := by
      rw [sub_sq, sq_abs]
      field_simp
      ring
    linarith
  have h3 : |∫ x in s..(s + Real.pi), deriv u x| ≤
      ∫ x in s..(s + Real.pi), (deriv u x ^ 2 / (2 * δ) + δ / 2) :=
    (intervalIntegral.abs_integral_le_integral_abs hle).trans
      (intervalIntegral.integral_mono_on hle i1.abs i3 fun x _ => ham _)
  have h4 : (∫ x in s..(s + Real.pi), deriv u x ^ 2) ≤ ∫ x in (0 : ℝ)..Tₚ, deriv u x ^ 2 :=
    intervalIntegral.integral_mono_interval hs.1 hle hend
      (ae_of_all _ fun x => sq_nonneg _) i0
  have h5 : (∫ x in s..(s + Real.pi), deriv u x ^ 2) / (2 * δ) ≤ δ / 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have e : |(-u s) - u s| = 2 * |u s| := by
    rw [show (-u s) - u s = -(2 * u s) by ring, abs_neg, abs_mul, abs_two]
  rw [h1, h2, e] at h3
  have h6 : Real.pi * (δ / 2) ≤ 4 * (δ / 2) :=
    mul_le_mul_of_nonneg_right Real.pi_le_four (by positivity)
  linarith

/-! ### Inclusions and volumes -/

private lemma planarBoxSmall_polar (v : Vec 2) : ∃ r t : ℝ, 0 ≤ r ∧
    ∀ x, planarOdd_dot v x = r * planarOdd_dot (planarOdd_dir t) x := by
  obtain ⟨z, hz0, hz1⟩ : ∃ z : ℂ, z.re = v 0 ∧ z.im = v 1 := ⟨⟨v 0, v 1⟩, rfl, rfl⟩
  refine ⟨‖z‖, z.arg, norm_nonneg _, fun x => ?_⟩
  have h0 : ‖z‖ * Real.cos z.arg = v 0 := (Complex.norm_mul_cos_arg z).trans hz0
  have h1 : ‖z‖ * Real.sin z.arg = v 1 := (Complex.norm_mul_sin_arg z).trans hz1
  simp only [planarOdd_dot, Fin.sum_univ_two, planarOdd_dir, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linear_combination (-(x 0)) * h0 - x 1 * h1

private lemma planarBoxSmall_smul_body {S : Set (Vec 2)} (hS : ConvexBody S) {r : ℝ}
    (hr : 0 < r) : ConvexBody (r • S) :=
  ⟨hS.compact.smul r, hS.convex.smul r, by
    rw [interior_smul₀ hr.ne']; exact hS.interior_nonempty.smul_set⟩

private lemma planarBoxSmall_finrank : Module.finrank ℝ (Vec 2) = 2 := by
  simp [Vec]

private lemma planarBoxSmall_smul_volume (S : Set (Vec 2)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (r • S) = r ^ 2 * volume.real S := by
  rw [Measure.real_def, Measure.addHaar_smul_of_nonneg _ hr, planarBoxSmall_finrank,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), Measure.real_def]

private lemma planarBoxSmall_dot_smul (v x : Vec 2) (r : ℝ) :
    planarOdd_dot v (r • x) = r * planarOdd_dot v x := by
  simp only [planarOdd_dot, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
  ring

private lemma planarBoxSmall_incl {A : Set (Vec 2)} (hA : ConvexBody A) {ε : ℝ} (hε : 0 ≤ ε)
    (hb : Metric.ball (0 : Vec 2) (1 / 1000 : ℝ) ⊆ planarOdd_mid A (-A))
    (hu : ∀ t, |planarBoxSmall_odd A t| ≤ ε) :
    A ⊆ (1 + 2000 * ε) • planarOdd_mid A (-A) := by
  have hN := planarOdd_neg_body hA
  have hS := planarOdd_mid_body hA hN
  intro y hy
  apply planarOdd_mem (planarBoxSmall_smul_body hS (by positivity))
  intro v
  obtain ⟨r, t, hr, hv⟩ := planarBoxSmall_polar v
  obtain ⟨hs, x, hx, ex⟩ := planarOdd_support hS t
  refine ⟨(1 + 2000 * ε) • x, Set.smul_mem_smul_set hx, ?_⟩
  rw [hv, hv]
  apply mul_le_mul_of_nonneg_left _ hr
  rw [planarBoxSmall_dot_smul, ex]
  have h1 := (planarOdd_support hA t).1 y hy
  have h2 : planarSupport (planarOdd_mid A (-A)) t =
      (planarSupport A t + planarSupport A (t + Real.pi)) / 2 := by
    rw [planarOdd_support_mid hA hN, planarOdd_support_neg]
  have h3 := (abs_le.mp (hu t)).2
  have h3' : (planarSupport A t - planarSupport A (t + Real.pi)) / 2 ≤ ε := h3
  have hin : (1 / 2000 : ℝ) • planarOdd_dir t ∈ Metric.ball (0 : Vec 2) (1 / 1000 : ℝ) := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
    intro i
    have hco := Real.abs_cos_le_one t
    have hsi := Real.abs_sin_le_one t
    rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2000)]
    have hi : |planarOdd_dir t i| ≤ 1 := by
      fin_cases i
      · exact hco
      · exact hsi
    linarith
  have h4 := hs _ (hb hin)
  have h5 : planarOdd_dot (planarOdd_dir t) (planarOdd_dir t) = 1 := by
    have h := planarOdd_dir_sq t
    simp only [sqNorm, Fin.sum_univ_two] at h
    simp only [planarOdd_dot, Fin.sum_univ_two]
    linarith
  rw [planarBoxSmall_dot_smul, h5] at h4
  have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ 2000 * ε)
  linarith

private lemma planarBoxSmall_sub_smul {S : Set (Vec 2)} (hS : Convex ℝ S)
    (hz : (0 : Vec 2) ∈ S) {τ : ℝ} (hτ : 0 ≤ τ) : S ⊆ (1 + τ) • S := by
  intro y hy
  rw [hS.add_smul zero_le_one hτ, one_smul]
  exact ⟨y, hy, 0, ⟨0, hz, smul_zero _⟩, add_zero _⟩

private lemma planarBoxSmall_ratio {X Y s : ℝ} (hY : 0 < Y) (hs : 0 ≤ s) (hXY : X ≤ Y)
    (h : Y ≤ (1 + s) * X) : 1 - X / Y ≤ s := by
  have h1 : X / Y * Y = X := div_mul_cancel₀ _ hY.ne'
  have h2 : (1 - X / Y) * Y ≤ s * Y := by nlinarith
  exact le_of_mul_le_mul_right h2 hY

private lemma planarBoxSmall_tv {A S : Set (Vec 2)} (hA : ConvexBody A) (hS : ConvexBody S)
    {τ σ : ℝ} (hτ : 0 ≤ τ) (hτ1 : τ ≤ 1) (hσ : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hsub : A ⊆ (1 + τ) • S) (hz : (0 : Vec 2) ∈ S)
    (hv : volume.real S ≤ (1 + σ) * volume.real A) :
    tv (unif A) (unif S) ≤ 12 * τ + 2 * σ := by
  have hD : ConvexBody ((1 + τ) • S) := planarBoxSmall_smul_body hS (by positivity)
  have hSD := planarBoxSmall_sub_smul hS.convex hz hτ
  have vA := planarOdd_volume hA
  have vS := planarOdd_volume hS
  have vD := planarOdd_volume hD
  have eD : volume.real ((1 + τ) • S) = (1 + τ) ^ 2 * volume.real S :=
    planarBoxSmall_smul_volume S (by positivity)
  have m1 : volume.real A ≤ volume.real ((1 + τ) • S) :=
    measureReal_mono hsub hD.compact.measure_ne_top
  have m2 : volume.real S ≤ volume.real ((1 + τ) • S) :=
    measureReal_mono hSD hD.compact.measure_ne_top
  have q1 : (1 + τ) ^ 2 ≤ 1 + 3 * τ := by nlinarith
  have q2 : (1 + τ) ^ 2 * (1 + σ) ≤ 1 + (6 * τ + σ) := by nlinarith [mul_nonneg hτ hσ]
  have t1 : tv (unif ((1 + τ) • S)) (unif A) ≤ 6 * τ + σ := by
    rw [planarNear_tv_subset hsub hA hD]
    refine planarBoxSmall_ratio vD (by positivity) m1 ?_
    calc volume.real ((1 + τ) • S) = (1 + τ) ^ 2 * volume.real S := eD
      _ ≤ (1 + τ) ^ 2 * ((1 + σ) * volume.real A) :=
        mul_le_mul_of_nonneg_left hv (by positivity)
      _ = (1 + τ) ^ 2 * (1 + σ) * volume.real A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right q2 vA.le
  have t2 : tv (unif ((1 + τ) • S)) (unif S) ≤ 3 * τ := by
    rw [planarNear_tv_subset hSD hS hD]
    refine planarBoxSmall_ratio vD (by positivity) m2 ?_
    rw [eD]
    exact mul_le_mul_of_nonneg_right q1 vS.le
  have t3 := tv_triangle (unif_facts hA).2.2.1 (unif_facts hD).2.2.1 (unif_facts hS).2.2.1
  rw [tv_comm (unif A) (unif ((1 + τ) • S))] at t3
  linarith

/-! ### Second moments and the gap -/

private lemma planarBoxSmall_moment {A S : Set (Vec 2)} (hA : ConvexBody A) (hS : ConvexBody S)
    (hm : mean (unif S) = 0) {r : ℝ} (hr : 0 < r) (hsub : A ⊆ r • S) (v : Vec 2) :
    volume.real A * quad (cov (unif A)) v ≤
      r ^ 4 * (volume.real S * quad (cov (unif S)) v) := by
  have hD : ConvexBody (r • S) := planarBoxSmall_smul_body hS hr
  rw [← planarOdd_variance hA, ← planarOdd_variance hS]
  have p0 (x : Vec 2) : planarOdd_proj S v x = planarOdd_dot v x := by
    rw [planarOdd_proj, hm, sub_zero]
  simp only [p0]
  have hc : Continuous (fun x => planarOdd_dot v x ^ 2) := (planarOdd_dot_cont v).pow 2
  have iD : IntegrableOn (fun x => planarOdd_dot v x ^ 2) (r • S) :=
    hc.continuousOn.integrableOn_compact hD.compact
  have iA : IntegrableOn (fun x => planarOdd_dot v x ^ 2) A := iD.mono_set hsub
  have i1 : IntegrableOn (fun x => planarOdd_proj A v x ^ 2) A :=
    ((planarOdd_proj_cont A v).pow 2).continuousOn.integrableOn_compact hA.compact
  obtain ⟨m, hme⟩ : ∃ m, m = planarOdd_dot v (mean (unif A)) := ⟨_, rfl⟩
  have i2 : IntegrableOn (fun x => 2 * m * planarOdd_proj A v x) A :=
    (continuous_const.mul (planarOdd_proj_cont A v)).continuousOn.integrableOn_compact hA.compact
  have i3 : IntegrableOn (fun x => planarOdd_proj A v x ^ 2 + 2 * m * planarOdd_proj A v x) A :=
    i1.add i2
  have hp (x : Vec 2) : planarOdd_proj A v x = planarOdd_dot v x - m := by
    rw [hme]
    simp only [planarOdd_proj, planarOdd_dot, Fin.sum_univ_two, Pi.sub_apply]
    ring
  have s1 : (∫ x in A, planarOdd_proj A v x ^ 2) ≤ ∫ x in A, planarOdd_dot v x ^ 2 := by
    have h1 : (∫ x in A, (planarOdd_proj A v x ^ 2 + 2 * m * planarOdd_proj A v x)) =
        ∫ x in A, planarOdd_proj A v x ^ 2 := by
      rw [integral_add i1 i2, integral_const_mul, planarOdd_center hA v, mul_zero, add_zero]
    rw [← h1]
    refine setIntegral_mono_on i3 iA hA.compact.measurableSet fun x _ => ?_
    rw [hp]
    nlinarith [sq_nonneg m]
  have s2 : (∫ x in A, planarOdd_dot v x ^ 2) ≤ ∫ x in r • S, planarOdd_dot v x ^ 2 :=
    setIntegral_mono_set iD (ae_of_all _ fun x => sq_nonneg _)
      (Filter.Eventually.of_forall fun _ hx => hsub hx)
  have s3 : (∫ x in r • S, planarOdd_dot v x ^ 2) = r ^ 4 * ∫ x in S, planarOdd_dot v x ^ 2 := by
    have h := Measure.setIntegral_comp_smul_of_pos (volume : Measure (Vec 2))
      (fun x => planarOdd_dot v x ^ 2) S hr
    simp only [planarBoxSmall_dot_smul, mul_pow] at h
    rw [integral_const_mul, planarBoxSmall_finrank, smul_eq_mul] at h
    have hr2 : r ^ 2 ≠ 0 := by positivity
    calc (∫ x in r • S, planarOdd_dot v x ^ 2)
        = r ^ 2 * ((r ^ 2)⁻¹ * ∫ x in r • S, planarOdd_dot v x ^ 2) := by
          rw [← mul_assoc, mul_inv_cancel₀ hr2, one_mul]
      _ = r ^ 2 * (r ^ 2 * ∫ x in S, planarOdd_dot v x ^ 2) := by rw [h]
      _ = _ := by ring
  linarith

private lemma planarBoxSmall_det {M : Mat 2} (hsym : M 1 0 = M 0 1) {l : ℝ} (hl : 0 < l)
    (h : ∀ v, sqNorm v ≤ l * quad M v) : 1 ≤ l ^ 2 * M.det := by
  have h1 : (1 : ℝ) ≤ l * M 0 0 := by
    have h' := h ![1, 0]
    simpa [sqNorm, quad, Fin.sum_univ_two] using h'
  have h2 : M 0 1 ^ 2 + M 0 0 ^ 2 ≤ l * (M 0 0 * M.det) := by
    have h' := h ![-M 0 1, M 0 0]
    simp only [sqNorm, quad, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h'
    rw [Matrix.det_fin_two]
    rw [hsym] at h' ⊢
    nlinarith
  have h0 : 0 < M 0 0 := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos hl.le (not_lt.mp hn)
    linarith
  have h3 : M 0 0 ≤ l * M.det := by
    have h4 : M 0 0 * M 0 0 ≤ M 0 0 * (l * M.det) := by nlinarith [sq_nonneg (M 0 1)]
    exact le_of_mul_le_mul_left h4 h0
  calc (1 : ℝ) ≤ l * M 0 0 := h1
    _ ≤ l * (l * M.det) := mul_le_mul_of_nonneg_left h3 hl.le
    _ = _ := by ring

private lemma planarBoxSmall_gap {A S : Set (Vec 2)} (hA : ConvexBody A) (hS : ConvexBody S)
    (hcov : cov (unif A) = 1) (hm : mean (unif S) = 0) {τ σ : ℝ} (hτ : 0 ≤ τ) (hσ : 0 ≤ σ)
    (hsub : A ⊆ (1 + τ) • S) (hv : volume.real S = (1 + σ) * volume.real A) :
    bodyGap S ≤ bodyGap A + 4 * σ + 8 * τ := by
  have vA := planarOdd_volume hA
  have hr : 0 < 1 + τ := by positivity
  have hs : 0 < 1 + σ := by positivity
  obtain ⟨l, hl⟩ : ∃ l, l = (1 + τ) ^ 4 * (1 + σ) := ⟨_, rfl⟩
  have hl0 : 0 < l := by rw [hl]; positivity
  have hq (v : Vec 2) : sqNorm v ≤ l * quad (cov (unif S)) v := by
    have h := planarBoxSmall_moment hA hS hm hr hsub v
    have e : quad (1 : Mat 2) v = sqNorm v := by
      simp [quad, sqNorm, Fin.sum_univ_two, Matrix.one_apply]
      ring
    rw [hcov, e, hv] at h
    have h' : volume.real A * sqNorm v ≤ volume.real A * (l * quad (cov (unif S)) v) := by
      rw [hl]
      linarith
    exact le_of_mul_le_mul_left h' vA
  have hsym : cov (unif S) 1 0 = cov (unif S) 0 1 := by
    simp only [cov, Matrix.of_apply]
    congr 1
    funext x
    ring
  have hd := planarBoxSmall_det hsym hl0 hq
  have hd0 : 0 < (cov (unif S)).det := by
    by_contra hn
    have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg l) (not_lt.mp hn)
    linarith
  have h1 := Real.log_nonneg hd
  rw [Real.log_mul (by positivity) hd0.ne', Real.log_pow, hl,
    Real.log_mul (by positivity) hs.ne', Real.log_pow] at h1
  have h2 := Real.log_le_sub_one_of_pos hr
  have h3 := Real.log_le_sub_one_of_pos hs
  rw [planarNear_bodyGap_eq hS, planarNear_bodyGap_eq hA, hcov, Matrix.det_one, Real.log_one, hv,
    Real.log_mul hs.ne' vA.ne']
  push_cast at h1
  linarith

/-! ### Means -/

private lemma planarBoxSmall_centered {S : Set (Vec 2)} (hs : ∀ y ∈ S, -y ∈ S) :
    mean (unif S) = 0 := by
  have he (y : Vec 2) : unif S (-y) = unif S y := by
    have hiff : -y ∈ S ↔ y ∈ S := ⟨fun h => by simpa using hs _ h, hs y⟩
    by_cases h : y ∈ S
    · simp only [unif, indicator_of_mem h, indicator_of_mem (hiff.mpr h)]
    · simp only [unif, indicator_of_notMem h, indicator_of_notMem (mt hiff.mp h)]
  funext i
  have h1 := integral_neg_eq_self (fun y : Vec 2 => y i * unif S y) volume
  simp only [he, Pi.neg_apply, neg_mul, integral_neg] at h1
  change (∫ y, y i * unif S y) = 0
  linarith

private lemma planarBoxSmall_mean {A S : Set (Vec 2)} (hA : ConvexBody A) (hS : ConvexBody S)
    (hm : mean (unif S) = 0) (i : Fin 2) {R : ℝ} (hAR : ∀ x ∈ A, |x i| ≤ R)
    (hSR : ∀ x ∈ S, |x i| ≤ R) :
    |mean (unif A) i| ≤ 2 * R * tv (unif A) (unif S) := by
  have lA := planarNear_logLaw_unif hA
  have lS := planarNear_logLaw_unif hS
  have iA : Integrable (fun x : Vec 2 => x i * unif A x) :=
    LogConcaveEntropy278.Affine.integrable_coord lA.law lA.moments i
  have iS : Integrable (fun x : Vec 2 => x i * unif S x) :=
    LogConcaveEntropy278.Affine.integrable_coord lS.law lS.moments i
  have h0 : (∫ x : Vec 2, x i * unif S x) = 0 := congr_fun hm i
  have e : mean (unif A) i = ∫ x : Vec 2, (x i * unif A x - x i * unif S x) := by
    rw [integral_sub iA iS, h0, sub_zero]
    rfl
  have iD : Integrable (fun x : Vec 2 => R * |unif A x - unif S x|) :=
    (((unif_facts hA).2.2.1.sub' (unif_facts hS).2.2.1).abs).const_mul R
  have h := norm_integral_le_of_norm_le iD
    (ae_of_all _ fun x : Vec 2 => (by
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      by_cases hx : x ∈ A
      · exact mul_le_mul_of_nonneg_right (hAR x hx) (abs_nonneg _)
      · by_cases hx' : x ∈ S
        · exact mul_le_mul_of_nonneg_right (hSR x hx') (abs_nonneg _)
        · simp [unif, hx, hx'] :
      ‖x i * unif A x - x i * unif S x‖ ≤ R * |unif A x - unif S x|))
  rw [e, ← Real.norm_eq_abs]
  refine h.trans (le_of_eq ?_)
  rw [integral_const_mul, tv]
  ring

private lemma planarBoxSmall_shift {S : Set (Vec 2)} (hS : ConvexBody S)
    (hb : Metric.ball (0 : Vec 2) (1 / 1000 : ℝ) ⊆ S) (m : Vec 2) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) (hm : ‖m‖ ≤ ρ / 2000) :
    tv (unif S) (unif ((fun y => LinearEquiv.refl ℝ (Vec 2) y + m) '' S)) ≤ 12 * ρ := by
  have hz : (0 : Vec 2) ∈ S := hb (Metric.mem_ball_self (by norm_num))
  have hS' : ConvexBody ((fun y => LinearEquiv.refl ℝ (Vec 2) y + m) '' S) :=
    hS.affine_image _ _
  have hsub : (fun y => LinearEquiv.refl ℝ (Vec 2) y + m) '' S ⊆ (1 + ρ) • S := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hS.convex.add_smul zero_le_one hρ.le, one_smul]
    refine ⟨y, hy, m, ⟨ρ⁻¹ • m, hb ?_, smul_inv_smul₀ hρ.ne' m⟩, rfl⟩
    rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ.le,
      inv_mul_lt_iff₀ hρ]
    linarith
  have hv : volume.real ((fun y => LinearEquiv.refl ℝ (Vec 2) y + m) '' S) = volume.real S :=
    planarOdd_translate_volume S m
  have h := planarBoxSmall_tv hS' hS hρ.le hρ1 le_rfl zero_le_one hsub hz
    (by rw [hv]; linarith)
  rw [tv_comm]
  linarith

/-! ### The estimate for a normalized body -/

private lemma planarBoxSmall_triangle {A S : Set (Vec 2)} (hA : ConvexBody A)
    (hS : ConvexBody S) (hm : mean (unif S) = 0) {e : ℝ} (he : 0 < e) :
    boxDist A ≤ tv (unif A) (unif S) +
      tv (unif S) (unif ((fun y => LinearEquiv.refl ℝ (Vec 2) y + mean (unif A)) '' S)) +
        boxDist S + e := by
  obtain ⟨T, hT⟩ : ∃ T : Vec 2 ≃ₗ[ℝ] Vec 2,
      tv (unif S) (unif ((fun x => T x + mean (unif S)) '' cube 2)) < boxDist S + e :=
    exists_lt_of_ciInf_lt (lt_add_of_pos_right _ he)
  have hb : BddBelow (range fun T : Vec 2 ≃ₗ[ℝ] Vec 2 =>
      tv (unif A) (unif ((fun x => T x + mean (unif A)) '' cube 2))) :=
    ⟨0, by rintro _ ⟨T, rfl⟩; exact tv_nonneg _ _⟩
  have h1 : boxDist A ≤ tv (unif A) (unif ((fun x => T x + mean (unif A)) '' cube 2)) :=
    ciInf_le hb T
  obtain ⟨S', hS'⟩ : ∃ S', S' =
      (fun y => LinearEquiv.refl ℝ (Vec 2) y + mean (unif A)) '' S := ⟨_, rfl⟩
  have bS' : ConvexBody S' := by rw [hS']; exact hS.affine_image _ _
  have bQ : ConvexBody ((fun x => T x + mean (unif A)) '' cube 2) :=
    (convexBody_cube 2).affine_image _ _
  have e1 : (fun x => T x + mean (unif A)) '' cube 2 =
      (fun y => LinearEquiv.refl ℝ (Vec 2) y + mean (unif A)) ''
        ((fun x => T x + mean (unif S)) '' cube 2) := by
    rw [image_image, hm]
    simp only [add_zero, LinearEquiv.refl_apply]
  have h2 : tv (unif S') (unif ((fun x => T x + mean (unif A)) '' cube 2)) < boxDist S + e := by
    rw [hS', e1, tv_unif_image]
    exact hT
  have iA := (unif_facts hA).2.2.1
  have iS := (unif_facts hS).2.2.1
  have iS' := (unif_facts bS').2.2.1
  have iQ := (unif_facts bQ).2.2.1
  have h3 := tv_triangle iA iS iQ
  have h4 := tv_triangle iS iS' iQ
  rw [← hS']
  linarith

private lemma planarBoxSmall_mid_symm {A : Set (Vec 2)} :
    ∀ y ∈ planarOdd_mid A (-A), -y ∈ planarOdd_mid A (-A) := by
  rw [planarOdd_symm_mid]
  rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
  refine ⟨b - a, ⟨b, hb, a, ha, rfl⟩, ?_⟩
  change (1 / 2 : ℝ) • (b - a) = -((1 / 2 : ℝ) • (a - b))
  rw [← smul_neg, neg_sub]

private lemma planarBoxSmall_mid_ball {A : Set (Vec 2)} (hA : ConvexBody A)
    (hl : frobSq (matLog (cov (unif A))) ≤ 1) :
    Metric.ball (0 : Vec 2) (1 / 1000 : ℝ) ⊆ planarOdd_mid A (-A) := by
  intro x hx
  have hx' : -x ∈ Metric.ball (0 : Vec 2) (1 / 1000 : ℝ) := by
    rw [mem_ball_zero_iff] at hx ⊢
    rwa [norm_neg]
  have h1 : x + mean (unif A) ∈ A := planarOdd_ball_subset hA hl ⟨x, hx, rfl⟩
  have h2 : -x + mean (unif A) ∈ A := planarOdd_ball_subset hA hl ⟨-x, hx', rfl⟩
  rw [planarOdd_symm_mid]
  refine ⟨(x + mean (unif A)) - (-x + mean (unif A)), ⟨_, h1, _, h2, rfl⟩, ?_⟩
  change (1 / 2 : ℝ) • ((x + mean (unif A)) - (-x + mean (unif A))) = x
  module

private lemma planarBoxSmall_mid_coord {A : Set (Vec 2)} (hA : ConvexBody A)
    (hl : frobSq (matLog (cov (unif A))) ≤ 1) (i : Fin 2) :
    ∀ x ∈ planarOdd_mid A (-A), |x i| ≤ 16 := by
  have hS := planarOdd_mid_body hA (planarOdd_neg_body hA)
  have hup (t : ℝ) (x : Vec 2) (hx : x ∈ planarOdd_mid A (-A)) :
      planarOdd_dot (planarOdd_dir t) x ≤ 16 :=
    ((planarOdd_support hS t).1 x hx).trans (planarOdd_symm_support_upper hA hl t)
  obtain ⟨t, ht⟩ : ∃ t : ℝ, ∀ x : Vec 2, planarOdd_dot (planarOdd_dir t) x = x i := by
    fin_cases i
    · exact ⟨0, fun x => by simp [planarOdd_dot, planarOdd_dir, Fin.sum_univ_two]⟩
    · exact ⟨Real.pi / 2, fun x => by simp [planarOdd_dot, planarOdd_dir, Fin.sum_univ_two]⟩
  intro x hx
  have h1 := hup t x hx
  have h2 := hup t (-x) (planarBoxSmall_mid_symm x hx)
  rw [ht] at h1 h2
  rw [Pi.neg_apply] at h2
  exact abs_le.mpr ⟨by linarith, h1⟩

private lemma planarBoxSmall_main {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hsymm : ∀ B : Set (Vec 2), ConvexBody B → (∀ y ∈ B, -y ∈ B) → c₀ * boxDist B ≤ bodyGap B)
    {A : Set (Vec 2)} (hA : ConvexBody A) (hcov : cov (unif A) = 1)
    (hc : (∫ t in (0 : ℝ)..Tₚ, Real.cos t * planarBoxSmall_odd A t) = 0)
    (hs : (∫ t in (0 : ℝ)..Tₚ, Real.sin t * planarBoxSmall_odd A t) = 0)
    {δ e : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10 ^ 10) (he : 0 < e)
    (hg : bodyGap A ≤ δ) (hσ : skew A ≤ δ) (hσ2 : 3072 * skew A ≤ δ ^ 2) :
    boxDist A ≤ 10 ^ 11 * δ + 40000 * δ / c₀ + e := by
  have hl : frobSq (matLog (cov (unif A))) ≤ 1 := by
    rw [hcov, matLog_one]
    simp [frobSq]
  have hσ0 := planarOdd_skew_nonneg hA
  have hN := planarOdd_neg_body hA
  have hS := planarOdd_mid_body hA hN
  have hball := planarBoxSmall_mid_ball hA hl
  have hcoord := planarBoxSmall_mid_coord hA hl
  have hsy := planarBoxSmall_mid_symm (A := A)
  have hvol := planarBoxSmall_volume_mid hA
  obtain ⟨S, hSe⟩ : ∃ S, S = planarOdd_mid A (-A) := ⟨_, rfl⟩
  have hV : volume.real A ≤ 1024 := by
    have h1 := planarOdd_area_le hA
    have h2 := planarOdd_p_upper hA hl
    have h3 := Real.pi_le_four
    linarith
  have hE : (∫ t in (0 : ℝ)..Tₚ, deriv (planarBoxSmall_odd A) t ^ 2) ≤ δ ^ 2 := by
    have h1 := planarBoxSmall_energy hA hc hs
    have h2 := mul_le_mul_of_nonneg_right hV hσ0
    linarith
  obtain ⟨C, hC⟩ := planarBoxSmall_odd_lip hA
  have hsup := planarBoxSmall_sup hC (planarBoxSmall_odd_anti A) hδ hE
  have hincl := planarBoxSmall_incl hA (by positivity) hball hsup
  rw [← hSe] at hS hball hcoord hsy hvol hincl
  have hz : (0 : Vec 2) ∈ S := hball (Metric.mem_ball_self (by norm_num))
  have hm := planarBoxSmall_centered hsy
  have hτ0 : (0 : ℝ) ≤ 2000 * (2 * δ) := by positivity
  have hτ1 : 2000 * (2 * δ) ≤ 1 := by linarith
  have hσ1 : skew A ≤ 1 := by linarith
  have t1 : tv (unif A) (unif S) ≤ 50000 * δ := by
    have h := planarBoxSmall_tv hA hS hτ0 hτ1 hσ0 hσ1 hincl hz hvol.le
    linarith
  have hAR (i : Fin 2) : ∀ x ∈ A, |x i| ≤ 32 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hincl hx
    have h1 := hcoord i y hy
    change |(1 + 2000 * (2 * δ)) * y i| ≤ 32
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + 2000 * (2 * δ))]
    nlinarith [abs_nonneg (y i)]
  have hmean : ‖mean (unif A)‖ ≤ (6400000000 * δ) / 2000 := by
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h := planarBoxSmall_mean hA hS hm i (hAR i)
      (fun x hx => (hcoord i x hx).trans (by norm_num))
    rw [Real.norm_eq_abs]
    linarith
  have t2 := planarBoxSmall_shift hS hball (mean (unif A)) (by positivity : 0 < 6400000000 * δ)
    (by linarith) hmean
  have hgap := planarBoxSmall_gap hA hS hcov hm hτ0 hσ0 hincl hvol
  have t3 : boxDist S ≤ 40000 * δ / c₀ := by
    rw [le_div_iff₀ hc₀]
    have h := hsymm S hS hsy
    linarith
  have h := planarBoxSmall_triangle hA hS hm he
  linarith

/-- A planar body with small gap and small skewness is close to a parallelogram. -/
theorem planar_box_small : ∀ η : ℝ, 0 < η → ∃ κ : ℝ, 0 < κ ∧ ∀ B : Set (Vec 2), ConvexBody B →
    bodyGap B ≤ κ → skew B ≤ κ → boxDist B ≤ η := by
  intro η hη
  obtain ⟨c₀, hc₀, hsymm⟩ := planar_symmetric
  obtain ⟨δ, hδe⟩ : ∃ δ, δ = min (1 / 10 ^ 10) (min (η / (4 * 10 ^ 11)) (c₀ * η / 160000)) :=
    ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδe]; positivity
  have d1 : δ ≤ 1 / 10 ^ 10 := by rw [hδe]; exact min_le_left _ _
  have d2 : δ ≤ η / (4 * 10 ^ 11) := by
    rw [hδe]; exact (min_le_right _ _).trans (min_le_left _ _)
  have d3 : δ ≤ c₀ * η / 160000 := by
    rw [hδe]; exact (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨min δ (δ ^ 2 / 3072), by positivity, fun B hB hg hs => ?_⟩
  obtain ⟨A, hA, eg, es, eb, hcov, hc, hsi⟩ := planarBoxSmall_normal hB
  rw [← eg] at hg
  rw [← es] at hs
  rw [← eb]
  have s2 : 3072 * skew A ≤ δ ^ 2 := by
    have h := hs.trans (min_le_right _ _)
    rw [le_div_iff₀ (by norm_num)] at h
    linarith
  have h := planarBoxSmall_main hc₀ hsymm hA hcov hc hsi hδ d1 (by positivity : 0 < η / 4)
    (hg.trans (min_le_left _ _)) (hs.trans (min_le_left _ _)) s2
  have h1 : 10 ^ 11 * δ ≤ η / 4 := by
    rw [le_div_iff₀ (by positivity)] at d2
    linarith
  have h2 : 40000 * δ / c₀ ≤ η / 4 := by
    rw [div_le_iff₀ hc₀]
    linarith
  linarith

end CubeMarginal
