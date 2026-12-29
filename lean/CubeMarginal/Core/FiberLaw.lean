-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Core.FiberMarginal
public import LogConcaveEntropy278.LogConcave

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CubeMarginal

variable {d k : ℕ} {p : Vec d × Vec k → ℝ} {r : ℝ}

private lemma fiberLaw_box_eq (d : ℕ) (hr : 0 < r) :
    box d r = Metric.ball (0 : Vec d) r := by
  ext x
  change (∀ i, |x i| < r) ↔ x ∈ Metric.ball (0 : Vec d) r
  simp only [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr, Real.norm_eq_abs]

private lemma fiberLaw_rpow {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    a ^ (1 - t) * a ^ t = a := by
  rw [← Real.rpow_of_add_eq ha one_ne_zero (sub_add_cancel (1 : ℝ) t),
    Real.rpow_one]

private lemma fiberLaw_log_concave {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : LogConcave f) :
    ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x)) := by
  have aux (x y : E) {a b : ℝ} (hx : 0 < f x) (hy : 0 < f y)
      (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
      0 < f (a • x + b • y) ∧
      a * Real.log (f x) + b * Real.log (f y) ≤ Real.log (f (a • x + b • y)) := by
    have h := hf x y b hb (by linarith only [ha, hab])
    rw [show 1 - b = a by linarith only [hab]] at h
    have hx' := Real.rpow_pos_of_pos hx a
    have hy' := Real.rpow_pos_of_pos hy b
    have hpos := mul_pos hx' hy'
    refine ⟨hpos.trans_le h, ?_⟩
    have hl := Real.log_le_log hpos h
    rwa [Real.log_mul hx'.ne' hy'.ne', Real.log_rpow hx, Real.log_rpow hy] at hl
  refine concaveOn_iff_forall_pos.mpr ⟨convex_iff_forall_pos.mpr ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    exact (aux x y hx hy ha hb hab).1
  · intro x hx y hy a b ha hb hab
    exact (aux x y hx hy ha hb hab).2

-- Evenness and the midpoint inequality give a global maximum at the origin.
private lemma fiberLaw_peak (h : Regular p r) (z : Vec d × Vec k) :
    p z ≤ p 0 := by
  have hm := h.logConcave z (-z) (1 / 2) (by norm_num) (by norm_num)
  rw [h.even z, fiberLaw_rpow (h.nonneg z) (1 / 2),
    show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, smul_neg, add_neg_cancel] at hm
  exact hm

private lemma fiberLaw_scale (h : Regular p r) (z : Vec d × Vec k)
    {t : ℝ} (ht : 0 < t) (ht' : t < 1) :
    p z ≤ p (t • z) := by
  calc
    p z = p z ^ (1 - t) * p z ^ t := (fiberLaw_rpow (h.nonneg z) t).symm
    _ ≤ p 0 ^ (1 - t) * p z ^ t :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (h.nonneg z) (fiberLaw_peak h z)
          (sub_nonneg.mpr ht'.le))
        (Real.rpow_nonneg (h.nonneg z) t)
    _ ≤ p (t • z) := by
      simpa only [smul_zero, zero_add] using h.logConcave 0 z t ht ht'

private lemma fiberLaw_section_measurable (h : Regular p r) (x : Vec d) :
    Measurable (fun y : Vec k => p (x, y)) := by
  have hp : Measurable (fun y : Vec k => (x, y)) := by fun_prop
  exact h.measurable.comp hp

-- A sufficiently small dilation takes any section into the box, where
-- positivity of its integral already implies integrability.
private lemma fiberLaw_section_integrable (h : Regular p r) (x : Vec d) :
    Integrable (fun y => p (x, y)) := by
  let t := (2 + ‖x‖)⁻¹
  have ht : 0 < t := by
    unfold t
    positivity
  have ht' : t < 1 := by
    unfold t
    exact inv_lt_one_of_one_lt₀ (by linarith [norm_nonneg x])
  have htx : t • x ∈ box d r := by
    rw [fiberLaw_box_eq d (zero_lt_one.trans h.one_lt), Metric.mem_ball,
      dist_zero_right, norm_smul, Real.norm_of_nonneg ht.le]
    refine lt_trans ?_ h.one_lt
    change (2 + ‖x‖)⁻¹ * ‖x‖ < 1
    rw [← div_eq_inv_mul, div_lt_iff₀ (by positivity)]
    linarith
  have hi : Integrable (fun y : Vec k => p (t • x, y)) := by
    apply Integrable.of_integral_ne_zero
    exact (h.positive _ htx).ne'
  refine (hi.comp_smul ht.ne').mono'
    (fiberLaw_section_measurable h x).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (h.nonneg (x, y))]
  exact fiberLaw_scale h (x, y) ht ht'

private lemma fiberLaw_interior (h : Regular p r) :
    (interior {z | 0 < p z}).Nonempty := by
  have hi : Integrable p (volume.prod volume) := h.integrable
  have hm : Integrable (marginal p) := hi.integral_prod_left
  have hn : ∀ x, 0 ≤ marginal p x := by
    intro x
    unfold marginal
    exact integral_nonneg fun y => h.nonneg (x, y)
  have hbox : 0 < volume (box d r) := by
    rw [fiberLaw_box_eq d (zero_lt_one.trans h.one_lt)]
    exact Metric.measure_ball_pos volume 0 (zero_lt_one.trans h.one_lt)
  have hsub : box d r ⊆ Function.support (marginal p) :=
    fun x hx => (h.positive x hx).ne'
  have hmpos : 0 < ∫ x, marginal p x :=
    (integral_pos_iff_support_of_nonneg hn hm).mpr
      (hbox.trans_le (measure_mono hsub))
  have hpos : 0 < ∫ z, p z ∂volume.prod volume := by
    rw [integral_prod p hi]
    exact hmpos
  have hc := fiberLaw_log_concave h.logConcave
  apply (hc.1.addHaar_pos_iff_interior_nonempty (μ := volume.prod volume)).mp
  have hs : Function.support p = {z | 0 < p z} := by
    ext z
    exact (h.nonneg z).lt_iff_ne'.symm
  rw [← hs]
  exact (integral_pos_iff_support_of_nonneg h.nonneg hi).mp hpos

-- Continuity of the logarithm on the interior provides a positive
-- superlevel set with interior. Its finite volume implies boundedness.
private lemma fiberLaw_level (h : Regular p r) :
    ∃ C : ℝ, 0 < C ∧ ∀ z, p 0 / Real.exp 1 ≤ p z → ‖z‖ ≤ C := by
  obtain ⟨w, hw⟩ := fiberLaw_interior h
  have hw' : 0 < p w := interior_subset hw
  have h0 : 0 < p 0 := hw'.trans_le (fiberLaw_peak h w)
  let s := min (p 0 / Real.exp 1) (p w / 2)
  have hs : 0 < s := lt_min (div_pos h0 (Real.exp_pos _)) (half_pos hw')
  have hsw : s < p w :=
    (min_le_right _ _).trans_lt (div_two_lt_of_pos hw')
  have hs0 : s ≤ p 0 / Real.exp 1 := min_le_left _ _
  have hc := fiberLaw_log_concave h.logConcave
  have he : {z | s ≤ p z} = {z | 0 < p z ∧ Real.log s ≤ Real.log (p z)} := by
    ext z
    exact ⟨fun hz => ⟨hs.trans_le hz, Real.log_le_log hs hz⟩,
      fun hz => (Real.log_le_log_iff hs hz.1).mp hz.2⟩
  have hconv : Convex ℝ {z | s ≤ p z} := by
    rw [he]
    exact hc.convex_ge (Real.log s)
  have hint : (interior {z | s ≤ p z}).Nonempty := by
    refine ⟨w, mem_interior_iff_mem_nhds.mpr ?_⟩
    have hlog := hc.continuousOn_interior.continuousAt
      (isOpen_interior.mem_nhds hw)
    filter_upwards [mem_interior_iff_mem_nhds.mp hw,
      hlog.eventually (lt_mem_nhds (Real.log_lt_log hs hsw))] with z hz hz'
    exact (Real.log_le_log_iff hs hz).mp hz'.le
  have hi : Integrable p (volume.prod volume) := h.integrable
  have hb := (Measure.isBounded_iff_measure_ne_top_of_convex
    (volume.prod volume) hconv hint).mpr (hi.measure_ge_lt_top hs).ne
  obtain ⟨C, hC, hbound⟩ := hb.exists_pos_norm_le
  exact ⟨C, hC, fun z hz => hbound z (hs0.trans hz)⟩

private lemma fiberLaw_log_segment (h : Regular p r)
    {z : Vec d × Vec k} (hz : 0 < p z) {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) :
    0 < p (s • z) ∧
      Real.log (p 0) - s * (Real.log (p 0) - Real.log (p z)) ≤
        Real.log (p (s • z)) := by
  have hc := fiberLaw_log_concave h.logConcave
  have h0 : 0 < p 0 := hz.trans_le (fiberLaw_peak h z)
  have hsum : s + (1 - s) = 1 := by ring
  have he : s • z + (1 - s) • (0 : Vec d × Vec k) = s • z := by
    rw [smul_zero, add_zero]
  rw [← he]
  refine ⟨hc.1 hz h0 hs (sub_nonneg.mpr hs') hsum, ?_⟩
  calc
    _ = s * Real.log (p z) + (1 - s) * Real.log (p 0) := by ring
    _ ≤ _ := hc.2 hz h0 hs (sub_nonneg.mpr hs') hsum

private lemma fiberLaw_norm_le (h : Regular p r) {C : ℝ}
    (hC : ∀ z, p 0 / Real.exp 1 ≤ p z → ‖z‖ ≤ C)
    (z : Vec d × Vec k) (hz : 0 < p z) :
    ‖z‖ ≤ C * (1 + (Real.log (p 0) - Real.log (p z))) := by
  let t := Real.log (p 0) - Real.log (p z)
  have ht : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log hz (fiberLaw_peak h z))
  have ht' : 0 < 1 + t := by positivity
  let s := (1 + t)⁻¹
  have hs : 0 ≤ s := (inv_pos.mpr ht').le
  have hs' : s ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hst : s * t ≤ 1 := by
    change (1 + t)⁻¹ * t ≤ 1
    rw [← div_eq_inv_mul, div_le_iff₀ ht']
    linarith
  obtain ⟨hy, hlog⟩ := fiberLaw_log_segment h hz hs hs'
  have hlevel := Real.exp_le_exp.mpr
    ((sub_le_sub_left hst (Real.log (p 0))).trans hlog)
  have h0 : 0 < p 0 := hz.trans_le (fiberLaw_peak h z)
  rw [Real.exp_sub, Real.exp_log h0, Real.exp_log hy] at hlevel
  have hnorm := hC _ hlevel
  rw [norm_smul, Real.norm_of_nonneg hs] at hnorm
  apply (div_le_iff₀ ht').mp
  rw [div_eq_inv_mul]
  exact hnorm

private lemma fiberLaw_power_bound (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 ≤ t →
      (1 + t) ^ n ≤ A * Real.exp (t / 2) := by
  have hfac : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  refine ⟨(2 : ℝ) ^ n * (n.factorial : ℝ) * Real.exp (1 / 2),
    by positivity, ?_⟩
  intro t ht
  have hpow := (div_le_iff₀ hfac).mp
    (Real.pow_div_factorial_le_exp ((1 + t) / 2) (by positivity) n)
  calc
    (1 + t) ^ n = (2 * ((1 + t) / 2)) ^ n := by
      rw [show 2 * ((1 + t) / 2) = 1 + t by ring]
    _ = (2 : ℝ) ^ n * ((1 + t) / 2) ^ n := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ n * (Real.exp ((1 + t) / 2) * (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = _ := by
      rw [show (1 + t) / 2 = 1 / 2 + t / 2 by ring, Real.exp_add]
      ring

private lemma fiberLaw_midpoint (h : Regular p r)
    (z : Vec d × Vec k) (hz : 0 < p z) :
    Real.exp ((Real.log (p 0) - Real.log (p z)) / 2) * p z ≤
      p ((1 / 2 : ℝ) • z) := by
  obtain ⟨hy, hlog⟩ := fiberLaw_log_segment h hz
    (s := 1 / 2) (by norm_num) (by norm_num)
  have he : (Real.log (p 0) - Real.log (p z)) / 2 + Real.log (p z) ≤
      Real.log (p ((1 / 2 : ℝ) • z)) := by
    linarith only [hlog]
  have he' := Real.exp_le_exp.mpr he
  rwa [Real.exp_add, Real.exp_log hz, Real.exp_log hy] at he'

-- The density at the midpoint absorbs every polynomial power of the norm.
private lemma fiberLaw_norm_pow (h : Regular p r) (n : ℕ) :
    ∃ B : ℝ, ∀ z, ‖z‖ ^ n * p z ≤ B * p ((1 / 2 : ℝ) • z) := by
  obtain ⟨C, hC0, hC⟩ := fiberLaw_level h
  obtain ⟨A, hA0, hA⟩ := fiberLaw_power_bound n
  refine ⟨C ^ n * A, fun z => ?_⟩
  rcases (h.nonneg z).eq_or_lt with hz | hz
  · rw [← hz, mul_zero]
    exact mul_nonneg (by positivity) (h.nonneg _)
  let t := Real.log (p 0) - Real.log (p z)
  have ht : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log hz (fiberLaw_peak h z))
  have hnorm := pow_le_pow_left₀ (norm_nonneg z) (fiberLaw_norm_le h hC z hz) n
  rw [mul_pow] at hnorm
  have hmid : Real.exp (t / 2) * p z ≤ p ((1 / 2 : ℝ) • z) :=
    fiberLaw_midpoint h z hz
  calc
    ‖z‖ ^ n * p z ≤ C ^ n * (1 + t) ^ n * p z :=
      mul_le_mul_of_nonneg_right hnorm hz.le
    _ ≤ C ^ n * (A * Real.exp (t / 2)) * p z :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hA t ht) (pow_nonneg hC0.le n)) hz.le
    _ = C ^ n * A * (Real.exp (t / 2) * p z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmid (by positivity)

private lemma fiberLaw_sqNorm_le (z : Vec d × Vec k) :
    sqNorm z.2 ≤ (k : ℝ) * ‖z‖ ^ 2 := by
  calc
    sqNorm z.2 ≤ ∑ _i : Fin k, ‖z‖ ^ 2 := by
      unfold sqNorm
      refine Finset.sum_le_sum fun i _ => ?_
      have hi : |z.2 i| ≤ ‖z‖ :=
        (norm_le_pi_norm z.2 i).trans (norm_snd_le z)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma fiberLaw_section_moment (h : Regular p r) (x : Vec d) (n : ℕ) :
    Integrable (fun y => sqNorm y ^ n * p (x, y)) := by
  obtain ⟨B, hB⟩ := fiberLaw_norm_pow h (2 * n)
  have hi := (fiberLaw_section_integrable h ((1 / 2 : ℝ) • x)).comp_smul
    (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hc : Continuous (fun y : Vec k => sqNorm y ^ n) := by
    unfold sqNorm
    fun_prop
  refine (hi.const_mul ((k : ℝ) ^ n * B)).mono'
    (hc.measurable.mul (fiberLaw_section_measurable h x)).aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  have hy : 0 ≤ sqNorm y := by
    unfold sqNorm
    exact Finset.sum_nonneg fun i _ => sq_nonneg _
  change ‖sqNorm y ^ n * p (x, y)‖ ≤
    (k : ℝ) ^ n * B * p ((1 / 2 : ℝ) • (x, y))
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hy n) (h.nonneg (x, y)))]
  calc
    sqNorm y ^ n * p (x, y) ≤ ((k : ℝ) * ‖(x, y)‖ ^ 2) ^ n * p (x, y) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hy (fiberLaw_sqNorm_le (x, y)) n) (h.nonneg _)
    _ = (k : ℝ) ^ n * (‖(x, y)‖ ^ (2 * n) * p (x, y)) := by
      rw [mul_pow, pow_mul, mul_assoc]
    _ ≤ (k : ℝ) ^ n * (B * p ((1 / 2 : ℝ) • (x, y))) :=
      mul_le_mul_of_nonneg_left (hB (x, y)) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

private lemma fiberLaw_fiber_concave (h : Regular p r)
    {x : Vec d} (hx : x ∈ box d r) :
    LogConcave (fiber p x) := by
  have hm := h.positive x hx
  intro y z t ht ht'
  unfold fiber
  rw [Real.div_rpow (h.nonneg (x, y)) hm.le,
    Real.div_rpow (h.nonneg (x, z)) hm.le, div_mul_div_comm,
    fiberLaw_rpow hm.le t]
  have hl := h.logConcave (x, y) (x, z) t ht ht'
  have he : (1 - t) • (x, y) + t • (x, z) =
      (x, (1 - t) • y + t • z) := by
    change ((1 - t) • x + t • x, (1 - t) • y + t • z) = _
    rw [Convex.combo_self (sub_add_cancel (1 : ℝ) t) x]
  rw [he] at hl
  exact div_le_div_of_nonneg_right hl hm.le

private lemma fiberLaw_cov_posDef {f : Vec k → ℝ}
    (hn : ∀ y, 0 ≤ f y) (hm : Measurable f) (hmass : (∫ y, f y) = 1)
    {B : ℝ} (hb : ∀ y, f y ≤ B)
    (hi : Integrable (fun y => sqNorm y * f y)) :
    (cov f).PosDef := by
  have h2 : LogConcaveEntropy278.Affine.FiniteSecondMoments f := by
    intro i
    have hc : Continuous (fun y : Vec k => y i ^ 2) := by fun_prop
    refine hi.mono' (hc.measurable.mul hm).aestronglyMeasurable
      (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hn y))]
    have hle : y i ^ 2 ≤ sqNorm y :=
      Finset.single_le_sum (f := fun j => y j ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    exact mul_le_mul_of_nonneg_right hle (hn y)
  have hlaw := LogConcaveEntropy278.Affine.law_of_bounded_finiteSecondMoments
    (f := f) hn hmass hb h2
  exact LogConcaveEntropy278.Affine.cov_posDef hlaw h2

/-- Sections of an integrable log-concave function over the box, with all moments. -/
theorem Regular.fiber_law (h : Regular p r) {x : Vec d} (hx : x ∈ box d r) :
    (∀ y, 0 ≤ fiber p x y) ∧ Measurable (fiber p x) ∧ LogConcave (fiber p x) ∧
      (∫ y, fiber p x y) = 1 ∧ (∀ n : ℕ, Integrable fun y => sqNorm y ^ n * fiber p x y) ∧
      (∃ B : ℝ, ∀ y, fiber p x y ≤ B) ∧ (cov (fiber p x)).PosDef := by
  have hp := h.positive x hx
  have hn : ∀ y, 0 ≤ fiber p x y :=
    fun y => div_nonneg (h.nonneg (x, y)) hp.le
  have hm : Measurable (fiber p x) :=
    (fiberLaw_section_measurable h x).div_const (marginal p x)
  have hmass : (∫ y, fiber p x y) = 1 := by
    unfold fiber
    rw [integral_div]
    exact div_self hp.ne'
  have hmom (n : ℕ) : Integrable (fun y => sqNorm y ^ n * fiber p x y) := by
    simp only [fiber, ← mul_div_assoc]
    exact (fiberLaw_section_moment h x n).div_const (marginal p x)
  have hb : ∀ y, fiber p x y ≤ p 0 / marginal p x :=
    fun y => div_le_div_of_nonneg_right (fiberLaw_peak h (x, y)) hp.le
  refine ⟨hn, hm, fiberLaw_fiber_concave h hx, hmass, hmom, ⟨_, hb⟩, ?_⟩
  apply fiberLaw_cov_posDef hn hm hmass hb
  simpa only [pow_one] using hmom 1

theorem Regular.logRatio_concave (h : Regular p r) : ConcaveOn ℝ (box d r) (logRatio p) := by
  have hbox : Convex ℝ (box d r) := by
    rw [fiberLaw_box_eq d (zero_lt_one.trans h.one_lt)]
    exact convex_ball _ _
  have hm := marginal_logConcave h.nonneg h.measurable h.logConcave
    (fiberLaw_section_integrable h)
  have hc : ConcaveOn ℝ (box d r) (fun x => Real.log (marginal p x)) :=
    (fiberLaw_log_concave hm).subset (fun x hx => h.positive x hx) hbox
  let c : ℝ := ∫ z, Real.log (relDensity p z) ∂cubeProb d
  refine (hc.add_const (Real.log ((2 : ℝ) ^ d) - c)).congr ?_
  intro x hx
  change Real.log (marginal p x) + (Real.log ((2 : ℝ) ^ d) - c) =
    Real.log ((2 : ℝ) ^ d * marginal p x) - c
  rw [Real.log_mul (by positivity : (2 : ℝ) ^ d ≠ 0) (h.positive x hx).ne']
  ring

theorem Regular.logRatio_continuous (h : Regular p r) : ContinuousOn (logRatio p) (box d r) := by
  have ho : IsOpen (box d r) := by
    rw [fiberLaw_box_eq d (zero_lt_one.trans h.one_lt)]
    exact Metric.isOpen_ball
  exact ConcaveOn.continuousOn ho h.logRatio_concave

private lemma fiberLaw_mean_neg {f g : Vec k → ℝ} (hfg : ∀ y, g y = f (-y)) :
    mean g = -mean f := by
  funext i
  simp only [mean, Pi.neg_apply]
  rw [← integral_neg_eq_self (fun y : Vec k => y i * g y) volume]
  simp only [Pi.neg_apply, hfg, neg_neg, neg_mul, integral_neg]

private lemma fiberLaw_cov_neg {f g : Vec k → ℝ} (hfg : ∀ y, g y = f (-y)) :
    cov g = cov f := by
  ext i j
  simp only [cov, Matrix.of_apply, fiberLaw_mean_neg hfg, Pi.neg_apply]
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [Pi.neg_apply, hfg, neg_neg]
  ring

theorem Regular.symmetries (h : Regular p r) :
    (∀ x, logRatio p (-x) = logRatio p x) ∧ (∀ x, mean (fiber p (-x)) = -mean (fiber p x)) ∧
      ∀ x, cov (fiber p (-x)) = cov (fiber p x) := by
  have hp (x : Vec d) (y : Vec k) : p (-x, y) = p (x, -y) := by
    have he := h.even (x, -y)
    change p (-x, -(-y)) = p (x, -y) at he
    rwa [neg_neg] at he
  have hm (x : Vec d) : marginal p (-x) = marginal p x := by
    unfold marginal
    simp_rw [hp x]
    exact integral_neg_eq_self (fun y => p (x, y)) volume
  have hf (x : Vec d) (y : Vec k) : fiber p (-x) y = fiber p x (-y) := by
    unfold fiber
    rw [hp x y, hm x]
  refine ⟨?_, fun x => fiberLaw_mean_neg (hf x), fun x => fiberLaw_cov_neg (hf x)⟩
  intro x
  unfold logRatio relDensity
  rw [hm x]

end CubeMarginal
