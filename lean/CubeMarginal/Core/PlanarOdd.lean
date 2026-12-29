-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.PlanarArea
public import CubeMarginal.Core.MovingRegular

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

local notation "Tₚ" => (2 * Real.pi)

variable {A B O : Set (Vec 2)}

lemma planarOdd_period_pos : 0 < Tₚ := by
  positivity

lemma planarOdd_volume (hB : ConvexBody B) : 0 < volume.real B := by
  rw [Measure.real_def]
  exact ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior volume hB.interior_nonempty).ne'
    hB.compact.measure_ne_top

lemma planarOdd_nonempty (hB : ConvexBody B) : B.Nonempty :=
  hB.interior_nonempty.mono interior_subset

lemma planarOdd_neg_body (hB : ConvexBody B) : ConvexBody (-B) := by
  refine ⟨hB.compact.neg, hB.convex.neg, ?_⟩
  rw [← Set.image_neg_eq_neg]
  change (interior ((Homeomorph.neg (Vec 2)) '' B)).Nonempty
  rw [← Homeomorph.image_interior]
  exact hB.interior_nonempty.image _

lemma planarOdd_neg_volume (B : Set (Vec 2)) :
    volume.real (-B) = volume.real B := by
  simp only [Measure.real_def, Measure.measure_neg]

def planarOdd_mid (A B : Set (Vec 2)) : Set (Vec 2) :=
  (1 / 2 : ℝ) • (A + B)

lemma planarOdd_mid_body (hA : ConvexBody A) (hB : ConvexBody B) :
    ConvexBody (planarOdd_mid A B) := by
  refine ⟨(hA.compact.add hB.compact).smul _,
    (hA.convex.add hB.convex).smul _, ?_⟩
  unfold planarOdd_mid
  rw [interior_smul₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)]
  obtain ⟨a, ha⟩ := hA.interior_nonempty
  obtain ⟨b, hb⟩ := hB.interior_nonempty
  exact ⟨_, Set.smul_mem_smul_set
    (subset_interior_add (show a + b ∈ interior A + interior B from
      ⟨a, ha, b, hb, rfl⟩))⟩

lemma planarOdd_mid_sub
    (hm : ∀ y ∈ A, ∀ z ∈ B, (1 / 2 : ℝ) • (y + z) ∈ O) :
    planarOdd_mid A B ⊆ O := by
  rintro _ ⟨_, ⟨y, hy, z, hz, rfl⟩, rfl⟩
  exact hm y hy z hz

lemma planarOdd_symm_mid (B : Set (Vec 2)) :
    planarOdd_mid B (-B) = (1 / 2 : ℝ) • (B - B) := by
  rw [planarOdd_mid, sub_eq_add_neg]

def planarOdd_dot (v x : Vec 2) : ℝ :=
  ∑ i, v i * x i

def planarOdd_dir (t : ℝ) : Vec 2 :=
  ![Real.cos t, Real.sin t]

lemma planarOdd_dot_cont (v : Vec 2) :
    Continuous (planarOdd_dot v) := by
  unfold planarOdd_dot
  fun_prop

lemma planarOdd_dot_combo (v x y : Vec 2) (a b : ℝ) :
    planarOdd_dot v (a • x + b • y) =
      a * planarOdd_dot v x + b * planarOdd_dot v y := by
  simp only [planarOdd_dot, Fin.sum_univ_two, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

lemma planarOdd_dot_mid (v x y : Vec 2) :
    planarOdd_dot v ((1 / 2 : ℝ) • (x + y)) =
      (planarOdd_dot v x + planarOdd_dot v y) / 2 := by
  simp only [planarOdd_dot, Fin.sum_univ_two, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

lemma planarOdd_support (hB : ConvexBody B) (t : ℝ) :
    (∀ y ∈ B, planarOdd_dot (planarOdd_dir t) y ≤ planarSupport B t) ∧
      ∃ y ∈ B, planarOdd_dot (planarOdd_dir t) y = planarSupport B t := by
  let f := planarOdd_dot (planarOdd_dir t)
  obtain ⟨y, hy, hmax⟩ := hB.compact.exists_isMaxOn
    (planarOdd_nonempty hB) (planarOdd_dot_cont (planarOdd_dir t)).continuousOn
  have he : (fun z : Vec 2 => z 0 * Real.cos t + z 1 * Real.sin t) = f := by
    funext z
    simp [f, planarOdd_dot, planarOdd_dir, Fin.sum_univ_two, mul_comm]
  have hs : IsGreatest (f '' B) (f y) := by
    refine ⟨⟨y, hy, rfl⟩, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact isMaxOn_iff.mp hmax z hz
  rw [planarSupport, he, hs.csSup_eq]
  exact ⟨fun z hz => isMaxOn_iff.mp hmax z hz, y, hy, rfl⟩

lemma planarOdd_support_cont (hB : ConvexBody B) :
    Continuous (planarSupport B) := by
  obtain ⟨C, hC⟩ := (planar_area hB).1
  exact hC.continuous

lemma planarOdd_support_mid (hA : ConvexBody A) (hB : ConvexBody B)
    (t : ℝ) :
    planarSupport (planarOdd_mid A B) t =
      (planarSupport A t + planarSupport B t) / 2 := by
  obtain ⟨ha, a, ha', ea⟩ := planarOdd_support hA t
  obtain ⟨hb, b, hb', eb⟩ := planarOdd_support hB t
  obtain ⟨hm, m, hm', em⟩ :=
    planarOdd_support (planarOdd_mid_body hA hB) t
  apply le_antisymm
  · rcases hm' with ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    rw [← em, planarOdd_dot_mid]
    exact div_le_div_of_nonneg_right (add_le_add (ha x hx) (hb y hy)) (by norm_num)
  · have h := hm ((1 / 2 : ℝ) • (a + b))
      ⟨a + b, ⟨a, ha', b, hb', rfl⟩, rfl⟩
    rwa [planarOdd_dot_mid, ea, eb] at h

lemma planarOdd_support_neg (B : Set (Vec 2)) :
    planarSupport (-B) = fun t => planarSupport B (t + Real.pi) := by
  funext t
  simp only [planarSupport, ← Set.image_neg_eq_neg, image_image,
    Pi.neg_apply, Real.cos_add_pi, Real.sin_add_pi, neg_mul, mul_neg]

lemma planarOdd_periodic (B : Set (Vec 2)) :
    Function.Periodic (planarSupport B) Tₚ := by
  intro t
  simp only [planarSupport, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma planarOdd_support_endpoint (B : Set (Vec 2)) :
    planarSupport B Tₚ = planarSupport B 0 := by
  simpa only [zero_add] using planarOdd_periodic B 0

/-! ### Fourier coefficients on the interval -/

def planarOdd_kernel (n : ℤ) (t : ℝ) : ℂ :=
  fourier (-n) (t : AddCircle Tₚ)

lemma planarOdd_kernel_deriv (n : ℤ) (t : ℝ) :
    HasDerivAt (planarOdd_kernel n)
      (-(Complex.I * (n : ℂ)) * planarOdd_kernel n t) t := by
  have he : -2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / ((Tₚ : ℝ) : ℂ) =
      -(Complex.I * (n : ℂ)) := by
    have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
    <;> ring
  have h := hasDerivAt_fourier_neg Tₚ n t
  rw [he] at h
  exact h

lemma planarOdd_kernel_cont (n : ℤ) :
    Continuous (planarOdd_kernel n) :=
  continuous_iff_continuousAt.mpr fun t =>
    (planarOdd_kernel_deriv n t).continuousAt

lemma planarOdd_kernel_endpoint (n : ℤ) :
    planarOdd_kernel n Tₚ = planarOdd_kernel n 0 := by
  unfold planarOdd_kernel
  rw [AddCircle.coe_period, AddCircle.coe_zero]

def planarOdd_coeff (f : ℝ → ℝ) (n : ℤ) (L : ℂ →L[ℝ] ℝ) : ℝ :=
  Tₚ⁻¹ * ∫ t in (0 : ℝ)..Tₚ, L (planarOdd_kernel n t) * f t

def planarOdd_mode (f : ℝ → ℝ) (n : ℤ) : ℝ :=
  planarOdd_coeff f n Complex.reCLM ^ 2 +
    planarOdd_coeff f n Complex.imCLM ^ 2

lemma planarOdd_kernel_zero (t : ℝ) : planarOdd_kernel 0 t = 1 := by
  unfold planarOdd_kernel
  rw [neg_zero]
  exact fourier_zero

lemma planarOdd_coeff_re_zero (f : ℝ → ℝ) :
    planarOdd_coeff f 0 Complex.reCLM = Tₚ⁻¹ * ∫ t in (0 : ℝ)..Tₚ, f t := by
  simp only [planarOdd_coeff, planarOdd_kernel_zero,
    Complex.reCLM_apply, Complex.one_re, one_mul]

lemma planarOdd_coeff_im_zero (f : ℝ → ℝ) :
    planarOdd_coeff f 0 Complex.imCLM = 0 := by
  simp only [planarOdd_coeff, planarOdd_kernel_zero,
    Complex.imCLM_apply, Complex.one_im, zero_mul, intervalIntegral.integral_zero,
    mul_zero]

lemma planarOdd_coeff_complex {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 Tₚ) (n : ℤ) (L : ℂ →L[ℝ] ℝ) :
    L (AddCircle.fourierCoeffOn planarOdd_period_pos (fun t => (f t : ℂ)) n) =
      planarOdd_coeff f n L := by
  have hi : IntervalIntegrable (fun t => f t • planarOdd_kernel n t)
      volume 0 Tₚ :=
    hf.smul_continuousOn (planarOdd_kernel_cont n).continuousOn
  have he (t : ℝ) :
      fourier (-n) (t : AddCircle Tₚ) • (f t : ℂ) =
        f t • planarOdd_kernel n t := by
    rw [smul_eq_mul, Complex.real_smul, mul_comm]
    rfl
  rw [fourierCoeffOn_eq_integral, sub_zero, one_div, map_smul, smul_eq_mul]
  have hh : (∫ t in (0 : ℝ)..Tₚ, fourier (-n) (t : AddCircle Tₚ) • (f t : ℂ)) =
      ∫ t in (0 : ℝ)..Tₚ, f t • planarOdd_kernel n t :=
    intervalIntegral.integral_congr fun t _ => he t
  refine (congrArg (fun z : ℂ => Tₚ⁻¹ * L z) hh).trans ?_
  change Tₚ⁻¹ * L (∫ t in (0 : ℝ)..Tₚ, f t • planarOdd_kernel n t) = _
  rw [← L.intervalIntegral_comp_comm hi]
  unfold planarOdd_coeff
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  change L (f t • planarOdd_kernel n t) = L (planarOdd_kernel n t) * f t
  rw [map_smul, smul_eq_mul, mul_comm]

lemma planarOdd_parseval {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume 0 Tₚ)
    (hm : Measurable f)
    (h₂ : IntervalIntegrable (fun t => f t ^ 2) volume 0 Tₚ) :
    HasSum (planarOdd_mode f)
      (Tₚ⁻¹ * ∫ t in (0 : ℝ)..Tₚ, f t ^ 2) := by
  have hm' : Measurable (fun t => (f t : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hm
  have hl : MemLp (fun t => (f t : ℂ)) 2 (volume.restrict (Ioc 0 Tₚ)) := by
    rw [memLp_two_iff_integrable_sq_norm hm'.aestronglyMeasurable]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le
      planarOdd_period_pos.le).mp h₂
  have hs := hasSum_sq_fourierCoeffOn planarOdd_period_pos hl
  simp only [sub_zero, smul_eq_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs] at hs
  refine hs.congr_fun fun n => ?_
  unfold planarOdd_mode
  rw [← planarOdd_coeff_complex hf n Complex.reCLM,
    ← planarOdd_coeff_complex hf n Complex.imCLM,
    Complex.reCLM_apply, Complex.imCLM_apply,
    Complex.sq_norm, Complex.normSq_apply]
  ring

lemma planarOdd_parts {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 Tₚ)
    (he : f Tₚ = f 0) (n : ℤ)
    (L J : ℂ →L[ℝ] ℝ) (k : ℝ)
    (hL : ∀ z : ℂ, L (-(Complex.I * (n : ℂ)) * z) = k * J z) :
    planarOdd_coeff (deriv f) n L = -k * planarOdd_coeff f n J := by
  let u : ℝ → ℝ := fun t => L (planarOdd_kernel n t)
  have hd (t : ℝ) :
      HasDerivAt u (k * J (planarOdd_kernel n t)) t := by
    rw [← hL]
    exact L.hasFDerivAt.comp_hasDerivAt t (planarOdd_kernel_deriv n t)
  have hd' : deriv u = fun t => k * J (planarOdd_kernel n t) :=
    funext fun t => (hd t).deriv
  have hu : ContDiff ℝ 1 u := by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun t => (hd t).differentiableAt, ?_⟩
    rw [hd']
    exact continuous_const.mul (J.continuous.comp (planarOdd_kernel_cont n))
  have hua : AbsolutelyContinuousOnInterval u 0 Tₚ :=
    hu.contDiffOn.absolutelyContinuousOnInterval
  have hends : u Tₚ = u 0 := by
    dsimp only [u]
    rw [planarOdd_kernel_endpoint]
  have hp := hua.integral_mul_deriv_eq_deriv_mul hf
  rw [hends, he, sub_self, hd'] at hp
  have hi : (∫ t in (0 : ℝ)..Tₚ, k * J (planarOdd_kernel n t) * f t) =
      k * ∫ t in (0 : ℝ)..Tₚ, J (planarOdd_kernel n t) * f t := by
    simp_rw [mul_assoc k]
    exact intervalIntegral.integral_const_mul _ _
  rw [hi] at hp
  change Tₚ⁻¹ * (∫ t in (0 : ℝ)..Tₚ, u t * deriv f t) = _
  rw [hp]
  unfold planarOdd_coeff
  ring

lemma planarOdd_mode_deriv {f : ℝ → ℝ}
    (hf : AbsolutelyContinuousOnInterval f 0 Tₚ)
    (he : f Tₚ = f 0) (n : ℤ) :
    planarOdd_mode (deriv f) n = (n : ℝ) ^ 2 * planarOdd_mode f n := by
  have hre := planarOdd_parts hf he n Complex.reCLM Complex.imCLM (n : ℝ)
    (by
      intro z
      simp [Complex.mul_re, Complex.mul_im]
      <;> ring)
  have him := planarOdd_parts hf he n Complex.imCLM Complex.reCLM (-(n : ℝ))
    (by
      intro z
      simp [Complex.mul_re, Complex.mul_im]
      <;> ring)
  unfold planarOdd_mode
  rw [hre, him]
  ring

lemma planarOdd_deriv_sq {f : ℝ → ℝ} {C : NNReal}
    (hf : LipschitzWith C f) :
    IntervalIntegrable (fun t => deriv f t ^ 2) volume 0 Tₚ := by
  have hm : MemLp (deriv f) 2 (volume.restrict (Ioc 0 Tₚ)) := by
    refine MemLp.of_bound (measurable_deriv f).aestronglyMeasurable (C : ℝ) ?_
    exact ae_of_all _ fun t => norm_deriv_le_of_lipschitz hf
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le
    planarOdd_period_pos.le).mpr hm.integrable_sq

lemma planarOdd_deriv_parseval {f : ℝ → ℝ} {C : NNReal}
    (hf : LipschitzWith C f) (he : f Tₚ = f 0) :
    HasSum (fun n : ℤ => (n : ℝ) ^ 2 * planarOdd_mode f n)
      (Tₚ⁻¹ * ∫ t in (0 : ℝ)..Tₚ, deriv f t ^ 2) := by
  have ha : AbsolutelyContinuousOnInterval f 0 Tₚ :=
    hf.lipschitzOnWith.absolutelyContinuousOnInterval
  refine (planarOdd_parseval ha.intervalIntegrable_deriv
    (measurable_deriv f) (planarOdd_deriv_sq hf)).congr_fun fun n => ?_
  exact (planarOdd_mode_deriv ha he n).symm

/-! ### The quadratic area identity

The scalar coordinate includes the factor `√π`. The two real coordinates
of every complex coefficient are retained, with both signs of the frequency.
-/

def planarOdd_p (B : Set (Vec 2)) : ℝ :=
  Real.sqrt Real.pi * planarOdd_coeff (planarSupport B) 0 Complex.reCLM

def planarOdd_G (B : Set (Vec 2)) (i : ℤ × Fin 2) : ℝ :=
  Real.sqrt (Real.pi * ((i.1 : ℝ) ^ 2 - 1)) *
    planarOdd_coeff (planarSupport B) i.1
      (if i.2 = 0 then Complex.reCLM else Complex.imCLM)

lemma planarOdd_p_integral (B : Set (Vec 2)) :
    planarOdd_p B =
      Real.sqrt Real.pi * (Tₚ⁻¹ * ∫ t in (0 : ℝ)..Tₚ, planarSupport B t) := by
  rw [planarOdd_p, planarOdd_coeff_re_zero]

lemma planarOdd_p_neg (B : Set (Vec 2)) :
    planarOdd_p (-B) = planarOdd_p B := by
  have h := (planarOdd_periodic B).intervalIntegral_add_eq Real.pi 0
  simp only [zero_add] at h
  rw [planarOdd_p_integral, planarOdd_p_integral, planarOdd_support_neg,
    intervalIntegral.integral_comp_add_right, zero_add, add_comm Tₚ Real.pi, h]

lemma planarOdd_coeff_mid (hA : ConvexBody A) (hB : ConvexBody B)
    (n : ℤ) (L : ℂ →L[ℝ] ℝ) :
    planarOdd_coeff (planarSupport (planarOdd_mid A B)) n L =
      (planarOdd_coeff (planarSupport A) n L +
        planarOdd_coeff (planarSupport B) n L) / 2 := by
  have hc : Continuous (fun t => L (planarOdd_kernel n t)) :=
    L.continuous.comp (planarOdd_kernel_cont n)
  have ha : IntervalIntegrable (fun t => L (planarOdd_kernel n t) * planarSupport A t) volume 0 Tₚ :=
    (hc.mul (planarOdd_support_cont hA)).intervalIntegrable (μ := volume) 0 Tₚ
  have hb : IntervalIntegrable (fun t => L (planarOdd_kernel n t) * planarSupport B t) volume 0 Tₚ :=
    (hc.mul (planarOdd_support_cont hB)).intervalIntegrable (μ := volume) 0 Tₚ
  have he : (fun t => L (planarOdd_kernel n t) *
      planarSupport (planarOdd_mid A B) t) =
      fun t => (L (planarOdd_kernel n t) * planarSupport A t +
        L (planarOdd_kernel n t) * planarSupport B t) / 2 := by
    funext t
    rw [planarOdd_support_mid hA hB]
    ring
  unfold planarOdd_coeff
  rw [he, intervalIntegral.integral_div, intervalIntegral.integral_add ha hb]
  ring

lemma planarOdd_p_mid (hA : ConvexBody A) (hB : ConvexBody B) :
    planarOdd_p (planarOdd_mid A B) = (planarOdd_p A + planarOdd_p B) / 2 := by
  unfold planarOdd_p
  rw [planarOdd_coeff_mid hA hB]
  ring

lemma planarOdd_G_mid (hA : ConvexBody A) (hB : ConvexBody B)
    (i : ℤ × Fin 2) :
    planarOdd_G (planarOdd_mid A B) i = (planarOdd_G A i + planarOdd_G B i) / 2 := by
  unfold planarOdd_G
  rw [planarOdd_coeff_mid hA hB]
  ring

lemma planarOdd_mode_weight (B : Set (Vec 2)) (n : ℤ) :
    (∑' j : Fin 2, planarOdd_G B (n, j) ^ 2) =
      (if n = 0 then planarOdd_p B ^ 2 else 0) +
        Real.pi * ((n : ℝ) ^ 2 * planarOdd_mode (planarSupport B) n -
          planarOdd_mode (planarSupport B) n) := by
  rw [tsum_fintype, Fin.sum_univ_two]
  simp only [planarOdd_G, if_true, show (1 : Fin 2) ≠ 0 by decide, if_false]
  by_cases hn : n = 0
  · subst n
    have hz : Real.sqrt (Real.pi * (((0 : ℤ) : ℝ) ^ 2 - 1)) = 0 := by
      apply Real.sqrt_eq_zero_of_nonpos
      norm_num
      <;> linarith [Real.pi_pos]
    rw [if_pos rfl, hz]
    simp only [planarOdd_mode, planarOdd_coeff_im_zero, planarOdd_p,
      mul_pow, Real.sq_sqrt Real.pi_pos.le, Int.cast_zero]
    ring
  · have hsq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
      exact_mod_cast (one_le_sq_iff_one_le_abs n).mpr (Int.one_le_abs hn)
    have hpos : 0 ≤ Real.pi * ((n : ℝ) ^ 2 - 1) :=
      mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hsq)
    rw [if_neg hn]
    simp only [mul_pow, Real.sq_sqrt hpos, planarOdd_mode]
    ring

lemma planarOdd_area_modes (hB : ConvexBody B) :
    HasSum (fun n : ℤ => ∑' j : Fin 2, planarOdd_G B (n, j) ^ 2)
      (planarOdd_p B ^ 2 - volume.real B) := by
  obtain ⟨⟨C, hc⟩, ha⟩ := planar_area hB
  have hi := hc.continuous.intervalIntegrable (μ := volume) 0 Tₚ
  have hi₂ : IntervalIntegrable (fun t => planarSupport B t ^ 2) volume 0 Tₚ :=
    (hc.continuous.pow 2).intervalIntegrable (μ := volume) 0 Tₚ
  have hd₂ := planarOdd_deriv_sq hc
  have hs := planarOdd_parseval hi hc.continuous.measurable hi₂
  have hd := planarOdd_deriv_parseval hc (planarOdd_support_endpoint B)
  have h := (hasSum_ite_eq (0 : ℤ) (planarOdd_p B ^ 2)).add
    ((hd.sub hs).mul_left Real.pi)
  have he : planarOdd_p B ^ 2 +
      Real.pi * (Tₚ⁻¹ * (∫ t in (0 : ℝ)..Tₚ, deriv (planarSupport B) t ^ 2) -
        Tₚ⁻¹ * (∫ t in (0 : ℝ)..Tₚ, planarSupport B t ^ 2)) =
      planarOdd_p B ^ 2 - volume.real B := by
    rw [ha, intervalIntegral.integral_sub hi₂ hd₂]
    field_simp [Real.pi_ne_zero]
    <;> ring
  rw [he] at h
  exact h.congr_fun (planarOdd_mode_weight B)

lemma planarOdd_area_sum (hB : ConvexBody B) :
    HasSum (fun i => planarOdd_G B i ^ 2)
      (planarOdd_p B ^ 2 - volume.real B) := by
  have hs := planarOdd_area_modes hB
  have ht : Summable (fun i => planarOdd_G B i ^ 2) := by
    apply (summable_prod_of_nonneg
      (f := fun i => planarOdd_G B i ^ 2) (fun i => sq_nonneg _)).mpr
    exact ⟨fun _ => (hasSum_fintype _).summable, hs.summable⟩
  have h := ht.hasSum
  rw [ht.tsum_prod, hs.tsum_eq] at h
  exact h

lemma planarOdd_area_le (hB : ConvexBody B) :
    volume.real B ≤ planarOdd_p B ^ 2 := by
  have h : 0 ≤ ∑' i, planarOdd_G B i ^ 2 :=
    tsum_nonneg fun _ => sq_nonneg _
  rw [(planarOdd_area_sum hB).tsum_eq] at h
  linarith

lemma planarOdd_p_symm (hB : ConvexBody B) :
    planarOdd_p (planarOdd_mid B (-B)) = planarOdd_p B := by
  rw [planarOdd_p_mid hB (planarOdd_neg_body hB), planarOdd_p_neg]
  ring

lemma planarOdd_p_nonneg (hB : ConvexBody B) :
    0 ≤ planarOdd_p B := by
  let D := planarOdd_mid B (-B)
  have hD : ConvexBody D := planarOdd_mid_body hB (planarOdd_neg_body hB)
  have hz : (0 : Vec 2) ∈ D := by
    obtain ⟨x, hx⟩ := planarOdd_nonempty hB
    exact ⟨x + -x, ⟨x, hx, -x, Set.neg_mem_neg.mpr hx, rfl⟩, by simp⟩
  have hn (t : ℝ) : 0 ≤ planarSupport D t := by
    have h := (planarOdd_support hD t).1 0 hz
    simpa [planarOdd_dot] using h
  rw [← planarOdd_p_symm hB, planarOdd_p_integral]
  exact mul_nonneg (Real.sqrt_nonneg _)
    (mul_nonneg (inv_nonneg.mpr planarOdd_period_pos.le)
      (intervalIntegral.integral_nonneg_of_forall planarOdd_period_pos.le hn))

lemma planarOdd_p_pos (hB : ConvexBody B) :
    0 < planarOdd_p B := by
  have h := (planarOdd_volume hB).trans_le (planarOdd_area_le hB)
  have hn := planarOdd_p_nonneg hB
  by_contra! hp
  rw [le_antisymm hp hn] at h
  norm_num at h

/-! ### Normalization and the chord identity -/

def planarOdd_U (B : Set (Vec 2)) (i : ℤ × Fin 2) : ℝ :=
  planarOdd_G B i / planarOdd_p B

def planarOdd_Phi (B : Set (Vec 2)) (i : ℤ × Fin 2) : ℝ :=
  (planarOdd_U B i - planarOdd_U (-B) i) / 2

lemma planarOdd_U_sum (hB : ConvexBody B) :
    HasSum (fun i => planarOdd_U B i ^ 2)
      ((planarOdd_p B ^ 2 - volume.real B) / planarOdd_p B ^ 2) := by
  refine ((planarOdd_area_sum hB).div_const (planarOdd_p B ^ 2)).congr_fun
    fun i => ?_
  rw [planarOdd_U, div_pow]

lemma planarOdd_U_norm (hB : ConvexBody B) :
    Summable (fun i => planarOdd_U B i ^ 2) ∧
      (∑' i, planarOdd_U B i ^ 2) ≤ 1 := by
  have hs := planarOdd_U_sum hB
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  exact (div_le_one (pow_pos (planarOdd_p_pos hB) 2)).mpr
    (sub_le_self _ (planarOdd_volume hB).le)

lemma planarOdd_diff {ι : Type} {f g : ι → ℝ}
    (hf : Summable (fun i => f i ^ 2))
    (hg : Summable (fun i => g i ^ 2)) :
    Summable (fun i => (f i - g i) ^ 2) ∧
      (∑' i, (f i - g i) ^ 2) ≤
        2 * ((∑' i, f i ^ 2) + ∑' i, g i ^ 2) := by
  have hs := (hf.hasSum.add hg.hasSum).mul_left 2
  have hle (i : ι) : (f i - g i) ^ 2 ≤ 2 * (f i ^ 2 + g i ^ 2) := by
    linarith only [sq_nonneg (f i + g i)]
  have ht := Summable.of_nonneg_of_le (fun i => sq_nonneg (f i - g i))
    hle hs.summable
  exact ⟨ht, hasSum_le hle ht.hasSum hs⟩

lemma planarOdd_U_diff (hA : ConvexBody A) (hB : ConvexBody B) :
    Summable (fun i => (planarOdd_U A i - planarOdd_U B i) ^ 2) ∧
      (∑' i, (planarOdd_U A i - planarOdd_U B i) ^ 2) ≤ 4 := by
  obtain ⟨ha, ha'⟩ := planarOdd_U_norm hA
  obtain ⟨hb, hb'⟩ := planarOdd_U_norm hB
  obtain ⟨hs, ht⟩ := planarOdd_diff ha hb
  exact ⟨hs, by linarith⟩

lemma planarOdd_Phi_sum (hB : ConvexBody B) :
    HasSum (fun i => planarOdd_Phi B i ^ 2)
      ((∑' i, (planarOdd_U B i - planarOdd_U (-B) i) ^ 2) / 4) := by
  have hs := (planarOdd_U_diff hB (planarOdd_neg_body hB)).1
  refine (hs.hasSum.div_const 4).congr_fun fun i => ?_
  unfold planarOdd_Phi
  ring

lemma planarOdd_Phi_norm (hB : ConvexBody B) :
    Summable (fun i => planarOdd_Phi B i ^ 2) ∧
      (∑' i, planarOdd_Phi B i ^ 2) ≤ 1 := by
  have hs := planarOdd_Phi_sum hB
  refine ⟨hs.summable, ?_⟩
  rw [hs.tsum_eq]
  linarith only [(planarOdd_U_diff hB (planarOdd_neg_body hB)).2]

lemma planarOdd_Phi_neg (B : Set (Vec 2)) (i : ℤ × Fin 2) :
    planarOdd_Phi (-B) i = -planarOdd_Phi B i := by
  unfold planarOdd_Phi
  rw [neg_neg]
  ring

lemma planarOdd_quadratic {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x y : ℝ) :
    (a * b) ^ 2 * (x / a - y / b) ^ 2 =
      b * (a + b) * x ^ 2 + a * (a + b) * y ^ 2 -
        4 * a * b * ((x + y) / 2) ^ 2 := by
  field_simp
  <;> ring

set_option maxHeartbeats 800000 in
lemma planarOdd_identity (hA : ConvexBody A) (hB : ConvexBody B) :
    (planarOdd_p A * planarOdd_p B) ^ 2 *
        (∑' i, (planarOdd_U A i - planarOdd_U B i) ^ 2) =
      4 * planarOdd_p A * planarOdd_p B * volume.real (planarOdd_mid A B) -
        planarOdd_p B * (planarOdd_p A + planarOdd_p B) * volume.real A -
        planarOdd_p A * (planarOdd_p A + planarOdd_p B) * volume.real B := by
  let a := planarOdd_p A
  let b := planarOdd_p B
  let M := planarOdd_mid A B
  have ha : 0 < a := planarOdd_p_pos hA
  have hb : 0 < b := planarOdd_p_pos hB
  have hM : ConvexBody M := planarOdd_mid_body hA hB
  have h₁ := (planarOdd_area_sum hA).mul_left (b * (a + b))
  have h₂ := (planarOdd_area_sum hB).mul_left (a * (a + b))
  have h₃ := (planarOdd_area_sum hM).mul_left (4 * a * b)
  have hs := (h₁.add h₂).sub h₃
  have ht := (planarOdd_U_diff hA hB).1.hasSum.mul_left ((a * b) ^ 2)
  have he : (a * b) ^ 2 *
      (∑' i, (planarOdd_U A i - planarOdd_U B i) ^ 2) =
      b * (a + b) * (planarOdd_p A ^ 2 - volume.real A) +
        a * (a + b) * (planarOdd_p B ^ 2 - volume.real B) -
        4 * a * b * (planarOdd_p M ^ 2 - volume.real M) := by
    apply ht.unique
    refine hs.congr_fun fun i => ?_
    change (a * b) ^ 2 * (planarOdd_G A i / a - planarOdd_G B i / b) ^ 2 =
      b * (a + b) * planarOdd_G A i ^ 2 + a * (a + b) * planarOdd_G B i ^ 2 -
        4 * a * b * planarOdd_G (planarOdd_mid A B) i ^ 2
    rw [planarOdd_G_mid hA hB]
    exact planarOdd_quadratic ha hb _ _
  dsimp only [a, b, M] at he
  rw [planarOdd_p_mid hA hB] at he
  rw [he]
  ring

lemma planarOdd_skew_identity (hB : ConvexBody B) :
    volume.real B * skew B =
      planarOdd_p B ^ 2 * ∑' i, planarOdd_Phi B i ^ 2 := by
  have hp := planarOdd_p_pos hB
  have hv := planarOdd_volume hB
  have he := planarOdd_identity hB (planarOdd_neg_body hB)
  rw [planarOdd_p_neg, planarOdd_neg_volume, planarOdd_symm_mid] at he
  rw [(planarOdd_Phi_sum hB).tsum_eq, skew, mul_sub,
    mul_div_cancel₀ _ hv.ne', mul_one]
  apply mul_left_cancel₀ (pow_ne_zero 2 hp.ne')
  linarith only [he]

lemma planarOdd_skew_nonneg (hB : ConvexBody B) : 0 ≤ skew B := by
  apply (mul_le_mul_iff_right₀ (planarOdd_volume hB)).mp
  rw [mul_zero, planarOdd_skew_identity hB]
  exact mul_nonneg (sq_nonneg _) (tsum_nonneg fun _ => sq_nonneg _)

lemma planarOdd_amgm {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 < x) (hy : 0 < y) :
    4 * a * b * (Real.sqrt x * Real.sqrt y) ≤
      b * (a + b) * x + a * (a + b) * y := by
  have h₁ := sq_nonneg (b * Real.sqrt x - a * Real.sqrt y)
  have h₂ := mul_nonneg (mul_pos ha hb).le
    (sq_nonneg (Real.sqrt x - Real.sqrt y))
  rw [sub_sq, mul_pow, mul_pow, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le] at h₁
  rw [sub_sq, Real.sq_sqrt hx.le, Real.sq_sqrt hy.le] at h₂
  linarith only [h₁, h₂]

lemma planarOdd_log_bound {x y z D : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hD : 0 ≤ D) (hD' : D ≤ 4)
    (h : Real.sqrt x * Real.sqrt y * D ≤ 4 * (z - Real.sqrt x * Real.sqrt y)) :
    D ≤ 8 * (Real.log z - (Real.log x + Real.log y) / 2) := by
  let R := Real.sqrt x * Real.sqrt y
  have hR : 0 < R := by unfold R; positivity
  have hr : R ≤ z := by
    have hh := mul_nonneg hR.le hD
    change R * D ≤ 4 * (z - R) at h
    linarith
  have h₁ : z * D ≤ 8 * (z - R) := by
    have ht := mul_le_mul_of_nonneg_left hD' (sub_nonneg.mpr hr)
    change R * D ≤ 4 * (z - R) at h
    linarith only [h, ht]
  have hlog : Real.log R = (Real.log x + Real.log y) / 2 := by
    unfold R
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_sqrt hx.le, Real.log_sqrt hy.le]
    ring
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hR hz)
  rw [Real.log_div hR.ne' hz.ne', hlog] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₂ hz.le
  rw [mul_sub z (R / z), mul_div_cancel₀ _ hz.ne'] at h₃
  apply (mul_le_mul_iff_right₀ hz).mp
  linarith only [h₁, h₃]

set_option maxHeartbeats 800000 in
lemma planarOdd_full_chord (hA : ConvexBody A) (hB : ConvexBody B)
    (hO : ConvexBody O)
    (hm : ∀ y ∈ A, ∀ z ∈ B, (1 / 2 : ℝ) • (y + z) ∈ O) :
    (∑' i, (planarOdd_U A i - planarOdd_U B i) ^ 2) ≤
      8 * (Real.log (volume.real O) -
        (Real.log (volume.real A) + Real.log (volume.real B)) / 2) := by
  let D := ∑' i, (planarOdd_U A i - planarOdd_U B i) ^ 2
  let R := Real.sqrt (volume.real A) * Real.sqrt (volume.real B)
  have ha := planarOdd_p_pos hA
  have hb := planarOdd_p_pos hB
  have va := planarOdd_volume hA
  have vb := planarOdd_volume hB
  have vo := planarOdd_volume hO
  have hab := mul_pos ha hb
  have hD : 0 ≤ D := tsum_nonneg fun _ => sq_nonneg _
  have hD' : D ≤ 4 := (planarOdd_U_diff hA hB).2
  have hR : R ≤ planarOdd_p A * planarOdd_p B :=
    mul_le_mul (Real.sqrt_le_iff.mpr ⟨ha.le, planarOdd_area_le hA⟩)
      (Real.sqrt_le_iff.mpr ⟨hb.le, planarOdd_area_le hB⟩)
      (Real.sqrt_nonneg _) ha.le
  have hM : volume.real (planarOdd_mid A B) ≤ volume.real O :=
    measureReal_mono (planarOdd_mid_sub hm) hO.compact.measure_ne_top
  have h₁ : planarOdd_p A * planarOdd_p B * D ≤
      4 * (volume.real (planarOdd_mid A B) - R) := by
    apply (mul_le_mul_iff_right₀ hab).mp
    have he := planarOdd_identity hA hB
    have hg := planarOdd_amgm ha hb va vb
    dsimp only [D, R]
    linarith only [he, hg]
  apply planarOdd_log_bound va vb vo hD hD'
  change R * D ≤ 4 * (volume.real O - R)
  exact (mul_le_mul_of_nonneg_right hR hD).trans
    (h₁.trans (by linarith))

lemma planarOdd_neg_chord
    (hm : ∀ y ∈ A, ∀ z ∈ B, (1 / 2 : ℝ) • (y + z) ∈ O) :
    ∀ y ∈ -A, ∀ z ∈ -B, (1 / 2 : ℝ) • (y + z) ∈ -O := by
  intro y hy z hz
  change -((1 / 2 : ℝ) • (y + z)) ∈ O
  rw [show -((1 / 2 : ℝ) • (y + z)) = (1 / 2 : ℝ) • (-y + -z) by module]
  exact hm (-y) hy (-z) hz

lemma planarOdd_odd_chord (hA : ConvexBody A) (hB : ConvexBody B)
    (hO : ConvexBody O)
    (hm : ∀ y ∈ A, ∀ z ∈ B, (1 / 2 : ℝ) • (y + z) ∈ O) :
    (∑' i, (planarOdd_Phi A i - planarOdd_Phi B i) ^ 2) ≤
      8 * (Real.log (volume.real O) -
        (Real.log (volume.real A) + Real.log (volume.real B)) / 2) := by
  have h₁ := planarOdd_full_chord hA hB hO hm
  have h₂ := planarOdd_full_chord (planarOdd_neg_body hA)
    (planarOdd_neg_body hB) (planarOdd_neg_body hO) (planarOdd_neg_chord hm)
  rw [planarOdd_neg_volume, planarOdd_neg_volume, planarOdd_neg_volume] at h₂
  have hs := (planarOdd_diff (planarOdd_Phi_norm hA).1
    (planarOdd_Phi_norm hB).1).1
  have ht := ((planarOdd_U_diff hA hB).1.hasSum.add
    (planarOdd_U_diff (planarOdd_neg_body hA) (planarOdd_neg_body hB)).1.hasSum).div_const 2
  refine (hasSum_le ?_ hs.hasSum ht).trans (by linarith only [h₁, h₂])
  intro i
  unfold planarOdd_Phi
  linarith only [sq_nonneg ((planarOdd_U A i - planarOdd_U B i) +
    (planarOdd_U (-A) i - planarOdd_U (-B) i))]

/-! ### Centered projections of a convex body -/

def planarOdd_proj (B : Set (Vec 2)) (v x : Vec 2) : ℝ :=
  planarOdd_dot v (x - mean (unif B))

lemma planarOdd_proj_cont (B : Set (Vec 2)) (v : Vec 2) :
    Continuous (planarOdd_proj B v) := by
  unfold planarOdd_proj planarOdd_dot
  fun_prop

lemma planarOdd_proj_combo (B : Set (Vec 2)) (v x y : Vec 2) (t : ℝ) :
    planarOdd_proj B v ((1 - t) • x + t • y) =
      (1 - t) * planarOdd_proj B v x + t * planarOdd_proj B v y := by
  simp only [planarOdd_proj, planarOdd_dot, Fin.sum_univ_two,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma planarOdd_integral (hB : ConvexBody B) (f : Vec 2 → ℝ) :
    (∫ x in B, f x) = volume.real B * ∫ x, f x * unif B x := by
  have he : (fun x => f x * unif B x) =
      fun x => B.indicator f x * (volume.real B)⁻¹ := by
    funext x
    by_cases hx : x ∈ B <;> simp [unif, hx]
  rw [he, integral_mul_const, integral_indicator hB.compact.measurableSet,
    mul_comm (∫ x in B, f x) _, ← mul_assoc,
    mul_inv_cancel₀ (planarOdd_volume hB).ne', one_mul]

lemma planarOdd_center (hB : ConvexBody B) (v : Vec 2) :
    (∫ x in B, planarOdd_proj B v x) = 0 := by
  let g (i : Fin 2) (x : Vec 2) := v i * (x i - mean (unif B) i)
  have hi (i : Fin 2) : Integrable (g i) (volume.restrict B) := by
    have hc : Continuous (g i) := by
      unfold g
      fun_prop
    exact hc.continuousOn.integrableOn_compact hB.compact
  change (∫ x in B, ∑ i, g i x) = 0
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hcoord : Integrable (fun x : Vec 2 => x i) (volume.restrict B) :=
    (continuous_apply i).continuousOn.integrableOn_compact hB.compact
  have hconst : Integrable (fun _ : Vec 2 => mean (unif B) i) (volume.restrict B) :=
    integrableOn_const hB.compact.measure_ne_top
  dsimp only [g]
  rw [integral_const_mul, integral_sub hcoord hconst, setIntegral_const,
    smul_eq_mul, planarOdd_integral hB (fun x => x i)]
  simp [mean]

lemma planarOdd_variance (hB : ConvexBody B) (v : Vec 2) :
    (∫ x in B, planarOdd_proj B v x ^ 2) =
      volume.real B * quad (cov (unif B)) v := by
  let g (i j : Fin 2) (x : Vec 2) :=
    v i * ((x i - mean (unif B) i) * (x j - mean (unif B) j)) * v j
  have hi (i j : Fin 2) : Integrable (g i j) (volume.restrict B) := by
    have hc : Continuous (g i j) := by
      unfold g
      fun_prop
    exact hc.continuousOn.integrableOn_compact hB.compact
  have he (x : Vec 2) :
      planarOdd_proj B v x ^ 2 = ∑ i, ∑ j, g i j x := by
    change (∑ i, v i * (x i - mean (unif B) i)) ^ 2 = _
    rw [sq, Fintype.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [g]
    ring
  simp_rw [he]
  rw [integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hi i j]
  unfold quad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [g]
  rw [integral_mul_const, integral_const_mul,
    planarOdd_integral hB
      (fun x => (x i - mean (unif B) i) * (x j - mean (unif B) j))]
  simp only [cov, Matrix.of_apply]
  ring

lemma planarOdd_cap (hB : ConvexBody B) {x : Vec 2} (hx : x ∈ B)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {f : Vec 2 → ℝ} (hf : Continuous f)
    (hn : ∀ y ∈ B, 0 ≤ f y) {a : ℝ}
    (ha : ∀ y ∈ B, a ≤ f ((1 - t) • x + t • y)) :
    a * (t ^ 2 * volume.real B) ≤ ∫ y in B, f y := by
  let S := AffineMap.homothety x t '' B
  have hS : IsCompact S :=
    hB.compact.image (AffineMap.homothety_continuous x t)
  have hsub : S ⊆ B := by
    rintro _ ⟨y, hy, rfl⟩
    rw [AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module]
    exact hB.convex hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have hlow : ∀ z ∈ S, a ≤ f z := by
    rintro _ ⟨y, hy, rfl⟩
    rw [AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module]
    exact ha y hy
  have hdim : Module.finrank ℝ (Vec 2) = 2 := by
    simp [Vec, Module.finrank_pi]
  have hvol : volume.real S = t ^ 2 * volume.real B := by
    simp only [S, Measure.real_def, Measure.addHaar_image_homothety, hdim,
      ENNReal.toReal_mul, abs_of_nonneg (sq_nonneg t),
      ENNReal.toReal_ofReal (sq_nonneg t)]
  have hi : IntegrableOn f B := hf.continuousOn.integrableOn_compact hB.compact
  have hn' : 0 ≤ᵐ[volume.restrict B] f := by
    filter_upwards [ae_restrict_mem hB.compact.measurableSet] with y hy
    exact hn y hy
  rw [← hvol]
  exact (setIntegral_ge_of_const_le_real hS.measurableSet hS.measure_ne_top
    hlow (hi.mono_set hsub)).trans
      (setIntegral_mono_set hi hn' (Eventually.of_forall fun _ h => hsub h))

lemma planarOdd_one_sided (hB : ConvexBody B) (v : Vec 2) :
    ∃ x ∈ B, 0 ≤ planarOdd_proj B v x ∧
      ∀ y ∈ B, |planarOdd_proj B v y| ≤ 8 * planarOdd_proj B v x := by
  let f := planarOdd_proj B v
  have hc : Continuous f := planarOdd_proj_cont B v
  obtain ⟨x, hx, hm⟩ := hB.compact.exists_isMaxOn
    (planarOdd_nonempty hB) hc.continuousOn
  have hmax : ∀ y ∈ B, f y ≤ f x := isMaxOn_iff.mp hm
  have hi : IntegrableOn f B := hc.continuousOn.integrableOn_compact hB.compact
  have hk : IntegrableOn (fun _ : Vec 2 => f x) B :=
    integrableOn_const hB.compact.measure_ne_top
  have hzero : (∫ y in B, f y) = 0 := planarOdd_center hB v
  have hpos : 0 ≤ f x := by
    have h := setIntegral_mono_on hi hk hB.compact.measurableSet hmax
    rw [hzero, setIntegral_const, smul_eq_mul] at h
    exact nonneg_of_mul_nonneg_right h (planarOdd_volume hB)
  refine ⟨x, hx, hpos, ?_⟩
  intro y hy
  have hn : ∀ z ∈ B, 0 ≤ f x - f z :=
    fun z hz => sub_nonneg.mpr (hmax z hz)
  have hlow (z : Vec 2) (hz : z ∈ B) :
      (f x - f y) / 2 ≤ f x - f ((1 - (1 / 2 : ℝ)) • y + (1 / 2 : ℝ) • z) := by
    have he : f ((1 - (1 / 2 : ℝ)) • y + (1 / 2 : ℝ) • z) =
        (1 - 1 / 2 : ℝ) * f y + (1 / 2 : ℝ) * f z :=
      planarOdd_proj_combo B v y z _
    rw [he]
    linarith only [hmax z hz]
  have h : (f x - f y) / 2 * ((1 / 2) ^ 2 * volume.real B) ≤ ∫ z in B, (f x - f z) :=
    planarOdd_cap hB hy
    (show (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)
    (continuous_const.sub hc) hn hlow
  rw [integral_sub hk hi, setIntegral_const, smul_eq_mul, hzero] at h
  have h' : (f x - f y) / 8 ≤ f x := by
    apply (mul_le_mul_iff_right₀ (planarOdd_volume hB)).mp
    linarith only [h]
  change |f y| ≤ 8 * f x
  exact abs_le.mpr ⟨by linarith, by linarith [hmax y hy]⟩

lemma planarOdd_radius (hB : ConvexBody B) (v : Vec 2) :
    ∀ y ∈ B, planarOdd_proj B v y ^ 2 ≤ 64 * quad (cov (unif B)) v := by
  let f := planarOdd_proj B v
  have hc : Continuous f := planarOdd_proj_cont B v
  obtain ⟨x, hx, hm⟩ := hB.compact.exists_isMaxOn
    (planarOdd_nonempty hB) hc.abs.continuousOn
  have hmax : ∀ y ∈ B, |f y| ≤ |f x| := isMaxOn_iff.mp hm
  have hlow (y : Vec 2) (hy : y ∈ B) :
      f x ^ 2 / 4 ≤ f ((1 - (1 / 4 : ℝ)) • x + (1 / 4 : ℝ) • y) ^ 2 := by
    have he : f ((1 - (1 / 4 : ℝ)) • x + (1 / 4 : ℝ) • y) =
        (1 - 1 / 4 : ℝ) * f x + (1 / 4 : ℝ) * f y :=
      planarOdd_proj_combo B v x y _
    rw [he]
    have hy' : f y ^ 2 ≤ f x ^ 2 := sq_le_sq.mpr (hmax y hy)
    linarith only [hy', sq_nonneg (f x + f y)]
  have h : f x ^ 2 / 4 * ((1 / 4) ^ 2 * volume.real B) ≤ ∫ z in B, f z ^ 2 :=
    planarOdd_cap hB hx
    (show (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 by constructor <;> norm_num)
    (hc.pow 2) (fun _ _ => sq_nonneg _) hlow
  have hv : (∫ y in B, f y ^ 2) = volume.real B * quad (cov (unif B)) v :=
    planarOdd_variance hB v
  rw [hv] at h
  have h' : f x ^ 2 ≤ 64 * quad (cov (unif B)) v := by
    apply (mul_le_mul_iff_right₀ (planarOdd_volume hB)).mp
    linarith only [h]
  exact fun y hy => (sq_le_sq.mpr (hmax y hy)).trans h'

lemma planarOdd_variance_upper (hB : ConvexBody B) (v : Vec 2)
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ y ∈ B, |planarOdd_proj B v y| ≤ c) :
    quad (cov (unif B)) v ≤ c ^ 2 := by
  have hi : IntegrableOn (fun x => planarOdd_proj B v x ^ 2) B :=
    ((planarOdd_proj_cont B v).pow 2).continuousOn.integrableOn_compact hB.compact
  have hk : IntegrableOn (fun _ : Vec 2 => c ^ 2) B :=
    integrableOn_const hB.compact.measure_ne_top
  have hh := setIntegral_mono_on hi hk hB.compact.measurableSet
    (fun y hy => sq_le_sq.mpr ((h y hy).trans (le_abs_self c)))
  rw [planarOdd_variance hB v, setIntegral_const, smul_eq_mul] at hh
  exact (mul_le_mul_iff_right₀ (planarOdd_volume hB)).mp hh

lemma planarOdd_mem (hB : ConvexBody B) {z : Vec 2}
    (hz : ∀ v : Vec 2, ∃ x ∈ B, planarOdd_dot v z ≤ planarOdd_dot v x) :
    z ∈ B := by
  by_contra hn
  obtain ⟨L, a, hL, ha⟩ :=
    geometric_hahn_banach_closed_point hB.convex hB.compact.isClosed hn
  let e₀ : Vec 2 := ![1, 0]
  let e₁ : Vec 2 := ![0, 1]
  let v : Vec 2 := ![L e₀, L e₁]
  have he (y : Vec 2) : L y = planarOdd_dot v y := by
    have hy : y 0 • e₀ + y 1 • e₁ = y := by
      funext i
      fin_cases i <;> simp [e₀, e₁]
    calc
      L y = L (y 0 • e₀ + y 1 • e₁) := congrArg L hy.symm
      _ = planarOdd_dot v y := by
        rw [map_add, map_smul, map_smul]
        simp [planarOdd_dot, Fin.sum_univ_two, v, smul_eq_mul, mul_comm]
  obtain ⟨x, hx, hzx⟩ := hz v
  rw [← he, ← he] at hzx
  exact (not_lt_of_ge hzx) ((hL x hx).trans ha)

lemma planarOdd_translate_volume (S : Set (Vec 2)) (c : Vec 2) :
    volume.real ((fun x => x + c) '' S) = volume.real S := by
  rw [image_add_right, Measure.real, measure_preimage_add_right, Measure.real]

lemma planarOdd_difference_inclusion (hB : ConvexBody B) :
    (1 / 2 : ℝ) • (B - B) ⊆
      (fun x => x + -((8 : ℝ) • mean (unif B))) '' ((8 : ℝ) • B) := by
  rintro _ ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
  let c := mean (unif B)
  let z := c + (1 / 8 : ℝ) • ((1 / 2 : ℝ) • (a - b))
  have hz : z ∈ B := by
    apply planarOdd_mem hB
    intro v
    obtain ⟨x, hx, hp, hs⟩ := planarOdd_one_sided hB v
    refine ⟨x, hx, ?_⟩
    have h₁ := (abs_le.mp (hs a ha)).2
    have h₂ := (abs_le.mp (hs b hb)).1
    have he : planarOdd_dot v z - planarOdd_dot v x =
        (planarOdd_proj B v a - planarOdd_proj B v b) / 16 -
          planarOdd_proj B v x := by
      simp only [z, c, planarOdd_proj, planarOdd_dot, Fin.sum_univ_two,
        Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
    linarith only [he, h₁, h₂]
  refine ⟨(8 : ℝ) • z, ⟨z, hz, rfl⟩, ?_⟩
  dsimp only [z, c]
  module

lemma planarOdd_skew_bound (hB : ConvexBody B) : skew B ≤ 64 := by
  let c := -((8 : ℝ) • mean (unif B))
  have hc : IsCompact ((fun x => x + c) '' ((8 : ℝ) • B)) :=
    (hB.compact.smul (8 : ℝ)).image (continuous_id.add continuous_const)
  have hm := measureReal_mono (μ := volume)
    (planarOdd_difference_inclusion hB) hc.measure_ne_top
  rw [planarOdd_translate_volume] at hm
  have hdim : Module.finrank ℝ (Vec 2) = 2 := by
    simp [Vec, Module.finrank_pi]
  have hv : volume.real ((8 : ℝ) • B) = 64 * volume.real B := by
    rw [Measure.real_def, Measure.addHaar_smul_of_nonneg _ (by norm_num : (0 : ℝ) ≤ 8),
      hdim, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 8 ^ 2)]
    norm_num [Measure.real_def]
  rw [hv] at hm
  have hd := (div_le_iff₀ (planarOdd_volume hB)).mpr hm
  unfold skew
  linarith

/-! ### Covariance control -/

lemma planarOdd_cov_pos (hB : ConvexBody B) :
    (cov (unif B)).PosDef := by
  have hv := planarOdd_volume hB
  have hn : ∀ x, 0 ≤ unif B x :=
    fun x => Set.indicator_nonneg (fun _ _ => (inv_pos.mpr hv).le) x
  have hm : (∫ x, unif B x) = 1 := by
    rw [unif, integral_indicator_const _ hB.compact.measurableSet, smul_eq_mul,
      mul_inv_cancel₀ hv.ne']
  have hu : UpperSemicontinuous (unif B) :=
    hB.compact.isClosed.upperSemicontinuous_indicator (inv_pos.mpr hv).le
  have hs : {x | 0 < unif B x} = B := by
    ext x
    by_cases hx : x ∈ B
    · simp [unif, hx, hv]
    · simp [unif, hx]
  have hl : LogConcaveEntropy278.LogLaw (unif B) := by
    refine ⟨hn, hm, hu, ?_⟩
    rw [hs]
    refine ⟨hB.convex, ?_⟩
    intro x hx y hy a b ha hb hab
    have hz := hB.convex hx hy ha hb hab
    simp only [unif, indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hz]
    rw [← add_smul, hab, one_smul]
  exact hl.positive_covariance

lemma planarOdd_sq_nonneg (v : Vec 2) : 0 ≤ sqNorm v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma planarOdd_quad_upper {S : Mat 2} (hS : S.PosDef)
    (hl : frobSq (matLog S) ≤ 1) (v : Vec 2) :
    quad S v ≤ 3 * sqNorm v := by
  have h := quad_le_exp hS (show (0 : ℝ) ≤ 1 by norm_num)
    (by simpa only [one_pow] using hl) v
  exact h.trans (mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le
    (planarOdd_sq_nonneg v))

lemma planarOdd_trace_upper {S : Mat 2} (hS : S.PosDef)
    (hl : frobSq (matLog S) ≤ 1) : S.trace ≤ 6 := by
  have h₀ := planarOdd_quad_upper hS hl ![1, 0]
  have h₁ := planarOdd_quad_upper hS hl ![0, 1]
  norm_num [quad, sqNorm, Fin.sum_univ_two] at h₀ h₁
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]
  linarith

lemma planarOdd_det_lower {S : Mat 2} (hS : S.PosDef)
    (hl : frobSq (matLog S) ≤ 1) : (1 / 243 : ℝ) ≤ S.det := by
  have h := trace_sub_logdet_le hS (show (1 : ℝ) ≤ 3 by norm_num)
    (planarOdd_quad_upper hS hl)
  have ht : (1 : Mat 2).trace = 2 := by
    simp [Matrix.trace_one]
  rw [Matrix.trace_sub, ht] at h
  have hlog : -5 ≤ Real.log S.det := by
    linarith only [h, hS.trace_pos, hl]
  have hex : Real.exp 5 ≤ 243 := by
    calc
      Real.exp 5 = Real.exp 1 ^ 5 := by
        rw [← Real.exp_nat_mul]
        norm_num
      _ ≤ (3 : ℝ) ^ 5 :=
        pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
      _ = 243 := by norm_num
  have hdet := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log hS.det_pos, Real.exp_neg] at hdet
  exact (by
    rw [one_div]
    exact inv_anti₀ (Real.exp_pos 5) hex : (1 / 243 : ℝ) ≤ (Real.exp 5)⁻¹).trans hdet

lemma planarOdd_trace_quad {S : Mat 2} (hS : S.PosDef) (v : Vec 2) :
    S.det * sqNorm v ≤ S.trace * quad S v := by
  have he : S 1 0 = S 0 1 := by
    simpa using hS.isHermitian.apply 0 1
  simp only [Matrix.det_fin_two, Matrix.trace, Matrix.diag_apply,
    sqNorm, quad, Fin.sum_univ_two, he]
  linarith only [sq_nonneg (S 0 0 * v 0 + S 0 1 * v 1),
    sq_nonneg (S 0 1 * v 0 + S 1 1 * v 1)]

lemma planarOdd_quad_lower {S : Mat 2} (hS : S.PosDef)
    (hl : frobSq (matLog S) ≤ 1) (v : Vec 2) :
    sqNorm v / 2000 ≤ quad S v := by
  have hn := planarOdd_sq_nonneg v
  have hh := planarOdd_trace_quad hS v
  have hq : 0 ≤ quad S v :=
    nonneg_of_mul_nonneg_right
      ((mul_nonneg hS.det_pos.le hn).trans hh) hS.trace_pos
  have ht := mul_le_mul_of_nonneg_right (planarOdd_trace_upper hS hl) hq
  have hd := mul_le_mul_of_nonneg_right (planarOdd_det_lower hS hl) hn
  linarith only [hh, ht, hd, hn]

lemma planarOdd_small_dot {x : Vec 2}
    (hx : x ∈ Metric.ball (0 : Vec 2) (1 / 1000 : ℝ)) (v : Vec 2) :
    planarOdd_dot v x ^ 2 ≤ sqNorm v / 500000 := by
  have hx' : ‖x‖ < (1 / 1000 : ℝ) := mem_ball_zero_iff.mp hx
  have hcoord (i : Fin 2) : x i ^ 2 ≤ (1 / 1000 : ℝ) ^ 2 := by
    have h : |x i| ≤ (1 / 1000 : ℝ) :=
      (norm_le_pi_norm x i).trans hx'.le
    exact sq_le_sq.mpr (h.trans (le_abs_self _))
  have h₀ := mul_le_mul_of_nonneg_left (hcoord 0) (sq_nonneg (v 0))
  have h₁ := mul_le_mul_of_nonneg_left (hcoord 1) (sq_nonneg (v 1))
  simp only [planarOdd_dot, sqNorm, Fin.sum_univ_two]
  linarith only [h₀, h₁, sq_nonneg (v 0 * x 0 - v 1 * x 1)]

lemma planarOdd_ball_subset (hB : ConvexBody B)
    (hl : frobSq (matLog (cov (unif B))) ≤ 1) :
    (fun x => x + mean (unif B)) ''
      Metric.ball (0 : Vec 2) (1 / 1000 : ℝ) ⊆ B := by
  rintro _ ⟨x, hx, rfl⟩
  apply planarOdd_mem hB
  intro v
  obtain ⟨y, hy, hp, hs⟩ := planarOdd_one_sided hB v
  have hv := planarOdd_variance_upper hB v
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) hp) hs
  have hq := planarOdd_quad_lower (planarOdd_cov_pos hB) hl v
  have hd := planarOdd_small_dot hx v
  have hxy : planarOdd_dot v x ≤ planarOdd_proj B v y := by
    apply le_of_sq_le_sq _ hp
    linarith only [hv, hq, hd, planarOdd_sq_nonneg v]
  refine ⟨y, hy, ?_⟩
  have he : planarOdd_dot v (x + mean (unif B)) - planarOdd_dot v y =
      planarOdd_dot v x - planarOdd_proj B v y := by
    simp only [planarOdd_proj, planarOdd_dot, Fin.sum_univ_two,
      Pi.add_apply, Pi.sub_apply]
    ring
  linarith only [he, hxy]

def planarOdd_base : ℝ :=
  volume.real (Metric.ball (0 : Vec 2) (1 / 1000 : ℝ))

lemma planarOdd_base_pos : 0 < planarOdd_base := by
  unfold planarOdd_base
  rw [Measure.real_def]
  exact ENNReal.toReal_pos
    (Metric.measure_ball_pos volume 0 (by norm_num : (0 : ℝ) < 1 / 1000)).ne'
    measure_ball_ne_top

lemma planarOdd_volume_lower (hB : ConvexBody B)
    (hl : frobSq (matLog (cov (unif B))) ≤ 1) :
    planarOdd_base ≤ volume.real B := by
  have h := measureReal_mono (μ := volume) (planarOdd_ball_subset hB hl)
    hB.compact.measure_ne_top
  rw [planarOdd_translate_volume] at h
  exact h

lemma planarOdd_dir_sq (t : ℝ) : sqNorm (planarOdd_dir t) = 1 := by
  simp only [sqNorm, Fin.sum_univ_two, planarOdd_dir, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  linarith only [Real.sin_sq_add_cos_sq t]

lemma planarOdd_dir_radius (hB : ConvexBody B)
    (hl : frobSq (matLog (cov (unif B))) ≤ 1) (t : ℝ) :
    ∀ x ∈ B, |planarOdd_proj B (planarOdd_dir t) x| ≤ 16 := by
  have hq := planarOdd_quad_upper (planarOdd_cov_pos hB) hl (planarOdd_dir t)
  rw [planarOdd_dir_sq] at hq
  intro x hx
  apply abs_le_of_sq_le_sq _ (by norm_num : (0 : ℝ) ≤ 16)
  linarith only [hq, planarOdd_radius hB (planarOdd_dir t) x hx]

lemma planarOdd_symm_support_upper (hB : ConvexBody B)
    (hl : frobSq (matLog (cov (unif B))) ≤ 1) (t : ℝ) :
    planarSupport (planarOdd_mid B (-B)) t ≤ 16 := by
  obtain ⟨_, z, hz, he⟩ :=
    planarOdd_support (planarOdd_mid_body hB (planarOdd_neg_body hB)) t
  rw [planarOdd_symm_mid] at hz
  rcases hz with ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
  have h₁ := (abs_le.mp (planarOdd_dir_radius hB hl t a ha)).2
  have h₂ := (abs_le.mp (planarOdd_dir_radius hB hl t b hb)).1
  have hd : planarOdd_dot (planarOdd_dir t) ((1 / 2 : ℝ) • (a - b)) =
      (planarOdd_proj B (planarOdd_dir t) a -
        planarOdd_proj B (planarOdd_dir t) b) / 2 := by
    simp only [planarOdd_proj, planarOdd_dot, Fin.sum_univ_two,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [← he, hd]
  linarith only [h₁, h₂]

lemma planarOdd_p_upper (hB : ConvexBody B)
    (hl : frobSq (matLog (cov (unif B))) ≤ 1) :
    planarOdd_p B ^ 2 ≤ 256 * Real.pi := by
  let D := planarOdd_mid B (-B)
  have hD : ConvexBody D := planarOdd_mid_body hB (planarOdd_neg_body hB)
  have hi := (planarOdd_support_cont hD).intervalIntegrable (μ := volume) 0 Tₚ
  have hk : IntervalIntegrable (fun _ : ℝ => (16 : ℝ)) volume 0 Tₚ :=
    continuous_const.intervalIntegrable (μ := volume) _ _
  have h := intervalIntegral.integral_mono_on planarOdd_period_pos.le hi hk
    (fun t _ => planarOdd_symm_support_upper hB hl t)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
  have hu : Tₚ⁻¹ * (∫ t in (0 : ℝ)..Tₚ, planarSupport D t) ≤ 16 := by
    have h' := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr planarOdd_period_pos.le)
    rwa [inv_mul_cancel_left₀ planarOdd_period_pos.ne'] at h'
  have hp : planarOdd_p B ≤ Real.sqrt Real.pi * 16 := by
    rw [← planarOdd_p_symm hB, planarOdd_p_integral]
    exact mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)
  calc
    planarOdd_p B ^ 2 ≤ (Real.sqrt Real.pi * 16) ^ 2 :=
      pow_le_pow_left₀ (planarOdd_p_nonneg hB) hp 2
    _ = 256 * Real.pi := by
      rw [mul_pow, Real.sq_sqrt Real.pi_pos.le]
      ring

def planarOdd_constant : ℝ :=
  64 + 256 * Real.pi / planarOdd_base

lemma planarOdd_constant_lower : 64 ≤ planarOdd_constant := by
  have hb := planarOdd_base_pos
  unfold planarOdd_constant
  exact le_add_of_nonneg_right (by positivity)

lemma planarOdd_calibrated (hB : ConvexBody B)
    (hl : frobSq (matLog (cov (unif B))) ≤ 1) :
    skew B ≤ planarOdd_constant * ∑' i, planarOdd_Phi B i ^ 2 := by
  have hv := planarOdd_volume hB
  have hb := planarOdd_base_pos
  have hbase := planarOdd_volume_lower hB hl
  have hp := planarOdd_p_upper hB hl
  have hc : planarOdd_p B ^ 2 ≤ planarOdd_constant * volume.real B := by
    have h₁ : 256 * Real.pi / planarOdd_base ≤ planarOdd_constant := by
      unfold planarOdd_constant
      linarith
    have h₂ : 256 * Real.pi ≤ planarOdd_constant * planarOdd_base :=
      (div_le_iff₀ hb).mp h₁
    have hn : 0 ≤ planarOdd_constant := by linarith [planarOdd_constant_lower]
    exact hp.trans (h₂.trans (mul_le_mul_of_nonneg_left hbase hn))
  apply (mul_le_mul_iff_right₀ hv).mp
  rw [planarOdd_skew_identity hB]
  calc
    _ ≤ (planarOdd_constant * volume.real B) *
        ∑' i, planarOdd_Phi B i ^ 2 :=
      mul_le_mul_of_nonneg_right hc (tsum_nonneg fun _ => sq_nonneg _)
    _ = _ := by ring

/-! ### Continuity of the scalar coordinates -/

variable {d : ℕ} {r : ℝ} {F : Vec d → Set (Vec 2)}

lemma planarOdd_box (hr : 1 < r) :
    box d r = Metric.ball (0 : Vec d) r := by
  ext x
  simp only [box, mem_setOf_eq, mem_ball_zero_iff,
    pi_norm_lt_iff (zero_lt_one.trans hr), Real.norm_eq_abs]

lemma planarOdd_open (hr : 1 < r) : IsOpen (box d r) := by
  rw [planarOdd_box hr]
  exact Metric.isOpen_ball

lemma planarOdd_support_concave (hr : 1 < r) (h : MovingBody r F)
    (t : ℝ) :
    ConcaveOn ℝ (box d r) (fun x => planarSupport (F x) t) := by
  have hc : Convex ℝ (box d r) := by
    rw [planarOdd_box hr]
    exact convex_ball _ _
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  obtain ⟨_, u, hu, eu⟩ := planarOdd_support (h.body x hx) t
  obtain ⟨_, v, hv, ev⟩ := planarOdd_support (h.body y hy) t
  have hm := h.moving x hx y hy b ⟨hb, by linarith⟩ u hu v hv
  rw [show (1 : ℝ) - b = a by linarith] at hm
  have hz := (planarOdd_support
    (h.body _ (hc hx hy ha hb hab)) t).1 _ hm
  rw [planarOdd_dot_combo, eu, ev] at hz
  simpa only [smul_eq_mul] using hz

lemma planarOdd_weight_concave (hr : 1 < r) (h : MovingBody r F)
    {w : ℝ → ℝ} (hw : Continuous w) (hn : ∀ t, 0 ≤ w t) :
    ConcaveOn ℝ (box d r)
      (fun x => ∫ t in (0 : ℝ)..Tₚ, w t * planarSupport (F x) t) := by
  have hc : Convex ℝ (box d r) := by
    rw [planarOdd_box hr]
    exact convex_ball _ _
  have hi (x : Vec d) (hx : x ∈ box d r) :
      IntervalIntegrable (fun t => w t * planarSupport (F x) t) volume 0 Tₚ :=
    (hw.mul (planarOdd_support_cont (h.body x hx))).intervalIntegrable _ _
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  have hz := hc hx hy ha hb hab
  simp only [smul_eq_mul]
  rw [← intervalIntegral.integral_const_mul a,
    ← intervalIntegral.integral_const_mul b,
    ← intervalIntegral.integral_add ((hi x hx).const_mul a) ((hi y hy).const_mul b)]
  apply intervalIntegral.integral_mono_on planarOdd_period_pos.le
    (((hi x hx).const_mul a).add ((hi y hy).const_mul b)) (hi _ hz)
  intro t _
  have h₁ := (planarOdd_support_concave hr h t).2 hx hy ha hb hab
  simp only [smul_eq_mul] at h₁
  have h₂ := mul_le_mul_of_nonneg_left h₁ (hn t)
  linarith only [h₂]

lemma planarOdd_weight_cont (hr : 1 < r) (h : MovingBody r F)
    {w : ℝ → ℝ} (hw : Continuous w) :
    ContinuousOn
      (fun x => ∫ t in (0 : ℝ)..Tₚ, w t * planarSupport (F x) t)
      (box d r) := by
  have h₁ := (planarOdd_weight_concave hr h (hw.add hw.abs)
    (fun t => by
      change 0 ≤ w t + |w t|
      linarith [neg_le_abs (w t)])).continuousOn (planarOdd_open hr)
  have h₂ := (planarOdd_weight_concave hr h hw.abs
    (fun t => abs_nonneg _)).continuousOn (planarOdd_open hr)
  apply (h₁.sub h₂).congr
  intro x hx
  have hf := planarOdd_support_cont (h.body x hx)
  have hi : IntervalIntegrable (fun t => w t * planarSupport (F x) t) volume 0 Tₚ :=
    (hw.mul hf).intervalIntegrable (μ := volume) 0 Tₚ
  have hj : IntervalIntegrable (fun t => |w t| * planarSupport (F x) t) volume 0 Tₚ :=
    (hw.abs.mul hf).intervalIntegrable (μ := volume) 0 Tₚ
  change (∫ t in (0 : ℝ)..Tₚ, w t * planarSupport (F x) t) =
    (∫ t in (0 : ℝ)..Tₚ, (w t + |w t|) * planarSupport (F x) t) -
      ∫ t in (0 : ℝ)..Tₚ, |w t| * planarSupport (F x) t
  simp_rw [add_mul]
  rw [intervalIntegral.integral_add hi hj]
  ring

lemma planarOdd_coeff_cont (hr : 1 < r) (h : MovingBody r F)
    (n : ℤ) (L : ℂ →L[ℝ] ℝ) :
    ContinuousOn (fun x => planarOdd_coeff (planarSupport (F x)) n L) (box d r) := by
  have hw : Continuous (fun t => L (planarOdd_kernel n t)) :=
    L.continuous.comp (planarOdd_kernel_cont n)
  exact continuousOn_const.mul (planarOdd_weight_cont hr h hw)

lemma planarOdd_p_cont (hr : 1 < r) (h : MovingBody r F) :
    ContinuousOn (fun x => planarOdd_p (F x)) (box d r) :=
  continuousOn_const.mul (planarOdd_coeff_cont hr h 0 Complex.reCLM)

lemma planarOdd_G_cont (hr : 1 < r) (h : MovingBody r F)
    (i : ℤ × Fin 2) :
    ContinuousOn (fun x => planarOdd_G (F x) i) (box d r) :=
  continuousOn_const.mul (planarOdd_coeff_cont hr h i.1
    (if i.2 = 0 then Complex.reCLM else Complex.imCLM))

lemma planarOdd_U_cont (hr : 1 < r) (h : MovingBody r F)
    (i : ℤ × Fin 2) :
    ContinuousOn (fun x => planarOdd_U (F x) i) (box d r) :=
  (planarOdd_G_cont hr h i).div (planarOdd_p_cont hr h)
    (fun x hx => (planarOdd_p_pos (h.body x hx)).ne')

lemma planarOdd_moving_neg (h : MovingBody r F) :
    MovingBody r (fun x => -(F x)) := by
  refine ⟨fun x hx => planarOdd_neg_body (h.body x hx), ?_, ?_⟩
  · intro x hx y hy t ht u hu v hv
    change -((1 - t) • u + t • v) ∈ F ((1 - t) • x + t • y)
    rw [show -((1 - t) • u + t • v) = (1 - t) • (-u) + t • (-v) by module]
    exact h.moving x hx y hy t ht (-u) hu (-v) hv
  · intro x hx y
    change -y ∈ F x ↔ - -y ∈ F (-x)
    exact h.symm x hx (-y)

lemma planarOdd_Phi_cont (hr : 1 < r) (h : MovingBody r F)
    (i : ℤ × Fin 2) :
    ContinuousOn (fun x => planarOdd_Phi (F x) i) (box d r) :=
  ((planarOdd_U_cont hr h i).sub
    (planarOdd_U_cont hr (planarOdd_moving_neg h) i)).div_const 2

lemma planarOdd_chord (hA : ConvexBody A) (hB : ConvexBody B)
    (hO : ConvexBody O)
    (hm : ∀ y ∈ A, ∀ z ∈ B, (1 / 2 : ℝ) • (y + z) ∈ O) :
    (∑' i, (planarOdd_Phi A i - planarOdd_Phi B i) ^ 2) ≤
      planarOdd_constant * (Real.log (volume.real O) -
        (Real.log (volume.real A) + Real.log (volume.real B)) / 2) := by
  have h := planarOdd_odd_chord hA hB hO hm
  have hn : 0 ≤ ∑' i, (planarOdd_Phi A i - planarOdd_Phi B i) ^ 2 :=
    tsum_nonneg fun _ => sq_nonneg _
  have hg : 0 ≤ Real.log (volume.real O) -
      (Real.log (volume.real A) + Real.log (volume.real B)) / 2 := by
    linarith only [h, hn]
  exact h.trans (mul_le_mul_of_nonneg_right
    (by linarith [planarOdd_constant_lower]) hg)

/-- The odd part of the normalized support function as a sequence `Φ B`. Its squared length
is the skewness up to a factor, and it moves little along a chord. -/
theorem planar_odd : ∃ (C : ℝ) (Φ : Set (Vec 2) → ℕ → ℝ), 0 < C ∧
    (∀ B, ConvexBody B → Summable (fun n => Φ B n ^ 2) ∧ (∑' n, Φ B n ^ 2) ≤ 1 ∧
      (∀ n, Φ ((fun y => -y) '' B) n = -Φ B n) ∧ 0 ≤ skew B ∧ skew B ≤ C ∧
      (frobSq (matLog (cov (unif B))) ≤ 1 → skew B ≤ C * ∑' n, Φ B n ^ 2)) ∧
    (∀ A B O, ConvexBody A → ConvexBody B → ConvexBody O →
      (∀ y ∈ A, ∀ z ∈ B, (1 / 2 : ℝ) • (y + z) ∈ O) →
        (∑' n, (Φ A n - Φ B n) ^ 2) ≤ C * (Real.log (volume.real O) -
          (Real.log (volume.real A) + Real.log (volume.real B)) / 2)) ∧
    ∀ (d : ℕ) (r : ℝ) (F : Vec d → Set (Vec 2)), 1 < r → MovingBody r F → ∀ n,
      ContinuousOn (fun x => Φ (F x) n) (box d r) := by
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ℤ × Fin 2) := nonempty_equiv_of_countable
  refine ⟨planarOdd_constant, fun B n => planarOdd_Phi B (e n),
    by linarith [planarOdd_constant_lower], ?_, ?_, ?_⟩
  · intro B hB
    obtain ⟨hs, hn⟩ := planarOdd_Phi_norm hB
    have he : (∑' n, planarOdd_Phi B (e n) ^ 2) =
        ∑' i, planarOdd_Phi B i ^ 2 :=
      e.tsum_eq (fun i => planarOdd_Phi B i ^ 2)
    refine ⟨hs.comp_injective e.injective, he.le.trans hn, ?_,
      planarOdd_skew_nonneg hB,
      (planarOdd_skew_bound hB).trans planarOdd_constant_lower, ?_⟩
    · intro n
      rw [Set.image_neg_eq_neg]
      exact planarOdd_Phi_neg B (e n)
    · intro hl
      rw [he]
      exact planarOdd_calibrated hB hl
  · intro A B O hA hB hO hm
    have he := e.tsum_eq
      (fun i => (planarOdd_Phi A i - planarOdd_Phi B i) ^ 2)
    rw [he]
    exact planarOdd_chord hA hB hO hm
  · intro d r F hr hF n
    exact planarOdd_Phi_cont hr hF (e n)

end CubeMarginal
