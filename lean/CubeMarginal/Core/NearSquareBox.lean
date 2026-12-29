-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.NearSquareGap
public import CubeMarginal.Core.BoxZero
public import CubeMarginal.Core.BodyTools

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

/-! ### Rays, faces and the polar area formula -/

private def nearSquareBox_dir (p : Fin 2 × Bool) (z : ℝ) : Vec 2 :=
  (if p.2 then (1 : ℝ) else -1) •
    (Pi.single p.1 1 + z • Pi.single (1 - p.1) 1 : Vec 2)

private def nearSquareBox_rad (B : Set (Vec 2)) (p : Fin 2 × Bool) (z : ℝ) : ℝ :=
  (1 + faceGauge B p z)⁻¹

private theorem nearSquareBox_dir_main (p : Fin 2 × Bool) (z : ℝ) :
    |nearSquareBox_dir p z p.1| = 1 := by
  rcases p with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    norm_num [nearSquareBox_dir, Pi.single_apply]

private theorem nearSquareBox_dir_bound (p : Fin 2 × Bool) (z : ℝ) (i : Fin 2) :
    |nearSquareBox_dir p z i| ≤ max 1 |z| := by
  rcases p with ⟨j, b⟩
  fin_cases i <;> fin_cases j <;> cases b <;>
    norm_num [nearSquareBox_dir, Pi.single_apply, abs_neg] <;>
    first | exact le_max_left _ _ | exact le_max_right _ _

private theorem nearSquareBox_dir_diff (p : Fin 2 × Bool) (z w : ℝ) (i : Fin 2) :
    |(nearSquareBox_dir p z - nearSquareBox_dir p w) i| ≤ |z - w| := by
  rcases p with ⟨j, b⟩
  fin_cases i <;> fin_cases j <;> cases b <;>
    norm_num [nearSquareBox_dir, Pi.single_apply] <;>
    first
    | positivity
    | (apply abs_le.mpr
       constructor <;> linarith [le_abs_self (z - w), neg_le_abs (z - w)])

private theorem nearSquareBox_dir_affine (p : Fin 2 × Bool)
    (x y a b : ℝ) (hab : a + b = 1) :
    nearSquareBox_dir p (a * x + b * y) =
      a • nearSquareBox_dir p x + b • nearSquareBox_dir p y := by
  ext i
  simp only [nearSquareBox_dir, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [show b = 1 - a by linarith]
  ring

private theorem nearSquareBox_inner {δ : ℝ} {B : Set (Vec 2)}
    (hd : δ ≤ 1 / 8) (h : NearSquare δ B) {x : Vec 2}
    (hx : ∀ i, |x i| ≤ 1 - δ) : x ∈ B := by
  have hp : 0 < 1 - δ := by linarith
  apply h.2.1
  refine ⟨(1 - δ)⁻¹ • x, ?_, ?_⟩
  · intro i
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hp]
    rw [inv_mul_eq_div, div_le_iff₀ hp]
    simpa using hx i
  · change (1 - δ) • ((1 - δ)⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

private theorem nearSquareBox_outer {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (h : NearSquare δ B) {x : Vec 2} (hx : x ∈ B) (i : Fin 2) :
    |x i| ≤ 1 + δ := by
  obtain ⟨y, hy, rfl⟩ := h.2.2 hx
  have hp : 0 < 1 + δ := by linarith
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left (hy i) hp.le).trans (by simp)

private theorem nearSquareBox_zero {δ : ℝ} {B : Set (Vec 2)}
    (hd : δ ≤ 1 / 8) (h : NearSquare δ B) : (0 : Vec 2) ∈ B := by
  apply nearSquareBox_inner hd h
  intro i
  simp only [Pi.zero_apply, abs_zero]
  linarith

private theorem nearSquareBox_gauge_ray {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B)
    (p : Fin 2 × Bool) (z : ℝ) :
    1 / (1 + δ) ≤ gauge B (nearSquareBox_dir p z) ∧
      ∀ t : ℝ, 0 < t →
        (gauge B (nearSquareBox_dir p z) ≤ t ↔
          t⁻¹ • nearSquareBox_dir p z ∈ B) := by
  let v := nearSquareBox_dir p z
  let S : Set ℝ := {r | 0 < r ∧ v ∈ r • B}
  have hg : gauge B v = sInf S := by rfl
  have hc : 0 < 1 + δ := by linarith
  have hm : 0 < max 1 |z| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hex : S.Nonempty := by
    let t := 2 * max 1 |z|
    have ht : 0 < t := by dsimp [t]; positivity
    refine ⟨t, ht, t⁻¹ • v, ?_, ?_⟩
    · apply nearSquareBox_inner hd' h
      intro i
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos ht]
      rw [inv_mul_eq_div, div_le_iff₀ ht]
      have hi : |v i| ≤ max 1 |z| := nearSquareBox_dir_bound p z i
      dsimp [t]
      nlinarith [mul_nonneg (show 0 ≤ 1 / 8 - δ by linarith) hm.le]
    · change t • (t⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hl : ∀ r ∈ S, 1 / (1 + δ) ≤ r := by
    intro r hr
    obtain ⟨hr, y, hy, he⟩ := hr
    have hy' := nearSquareBox_outer hd h hy p.1
    have hv : |v p.1| = 1 := nearSquareBox_dir_main p z
    change r • y = v at he
    rw [← he, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr] at hv
    rw [div_le_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_left hy' hr.le]
  have hb : BddBelow S := ⟨1 / (1 + δ), hl⟩
  change 1 / (1 + δ) ≤ gauge B v ∧
    ∀ t : ℝ, 0 < t → (gauge B v ≤ t ↔ t⁻¹ • v ∈ B)
  rw [hg]
  refine ⟨le_csInf hex hl, ?_⟩
  intro t ht
  constructor
  · intro hle
    have hmem : ∀ s : ℝ, t < s → s⁻¹ • v ∈ B := by
      intro s hs
      have hs' : 0 < s := by linarith
      obtain ⟨r, hr, hrs⟩ := exists_lt_of_csInf_lt hex (lt_of_le_of_lt hle hs)
      obtain ⟨hr, y, hy, he⟩ := hr
      have ha : 0 ≤ r / s := div_nonneg hr.le hs'.le
      have hb' : 0 ≤ 1 - r / s := sub_nonneg.mpr ((div_le_one hs').mpr hrs.le)
      have hm' := h.1.convex hy (nearSquareBox_zero hd' h) ha hb'
        (by ring : r / s + (1 - r / s) = 1)
      rw [smul_zero, add_zero] at hm'
      change r • y = v at he
      rw [← he, smul_smul, mul_comm, ← div_eq_mul_inv]
      exact hm'
    have hct : ContinuousAt (fun s : ℝ => s⁻¹ • v) t :=
      (continuousAt_id.inv₀ ht.ne').smul continuousAt_const
    apply h.1.compact.isClosed.mem_of_tendsto
      (hct.continuousWithinAt (s := Ioi t))
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hmem s hs
  · intro hm'
    apply csInf_le hb
    refine ⟨ht, t⁻¹ • v, hm', ?_⟩
    change t • (t⁻¹ • v) = v
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

private theorem nearSquareBox_mix {B : Set (Vec 2)} (h : Convex ℝ B)
    {x y : Vec 2} {r s a b : ℝ}
    (hr : 0 < r) (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 < a * r + b * s)
    (hx : r⁻¹ • x ∈ B) (hy : s⁻¹ • y ∈ B) :
    (a * r + b * s)⁻¹ • (a • x + b • y) ∈ B := by
  have hm := h hx hy
    (div_nonneg (mul_nonneg ha hr.le) ht.le)
    (div_nonneg (mul_nonneg hb hs.le) ht.le)
    (by rw [← add_div, div_self ht.ne'] :
      a * r / (a * r + b * s) + b * s / (a * r + b * s) = 1)
  convert hm using 1
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp
  <;> ring

private theorem nearSquareBox_gauge_pos {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B)
    (p : Fin 2 × Bool) (z : ℝ) :
    0 < gauge B (nearSquareBox_dir p z) := by
  exact lt_of_lt_of_le (by positivity : 0 < 1 / (1 + δ))
    (nearSquareBox_gauge_ray hd hd' h p z).1

private theorem nearSquareBox_face_bound {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B)
    (p : Fin 2 × Bool) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    |faceGauge B p z| ≤ 2 * δ := by
  have hr := nearSquareBox_gauge_ray hd hd' h p z
  have hp : 0 < 1 - δ := by linarith
  have hu : gauge B (nearSquareBox_dir p z) ≤ (1 - δ)⁻¹ := by
    apply (hr.2 _ (inv_pos.mpr hp)).mpr
    rw [inv_inv]
    apply h.2.1
    refine ⟨nearSquareBox_dir p z, ?_, rfl⟩
    intro i
    have hz' : |z| ≤ 1 := abs_le.mpr hz
    exact (nearSquareBox_dir_bound p z i).trans (max_le le_rfl hz')
  have hl : 1 - 2 * δ ≤ 1 / (1 + δ) := by
    rw [le_div_iff₀ (by linarith : 0 < 1 + δ)]
    nlinarith
  have hu' : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
    rw [← one_div, div_le_iff₀ hp]
    nlinarith
  change |gauge B (nearSquareBox_dir p z) - 1| ≤ 2 * δ
  exact abs_le.mpr ⟨by linarith [hr.1], by linarith⟩

private theorem nearSquareBox_face_lip_aux {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B)
    (p : Fin 2 × Bool) (x y : ℝ) :
    faceGauge B p x - faceGauge B p y ≤ 2 * |x - y| := by
  by_cases he : x = y
  · simp [he]
  let r := gauge B (nearSquareBox_dir p y)
  let s := 2 * |x - y|
  have hr : 0 < r := nearSquareBox_gauge_pos hd hd' h p y
  have hs : 0 < s := by
    dsimp [s]
    exact mul_pos (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr he))
  have hy : r⁻¹ • nearSquareBox_dir p y ∈ B :=
    ((nearSquareBox_gauge_ray hd hd' h p y).2 r hr).mp le_rfl
  have hdif : s⁻¹ • (nearSquareBox_dir p x - nearSquareBox_dir p y) ∈ B := by
    apply nearSquareBox_inner hd' h
    intro i
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hs,
      inv_mul_eq_div, div_le_iff₀ hs]
    have hi := nearSquareBox_dir_diff p x y i
    rw [Pi.sub_apply] at hi
    dsimp [s]
    nlinarith [mul_nonneg (show 0 ≤ 1 / 8 - δ by linarith) (abs_nonneg (x - y))]
  have ht : 0 < 1 * r + 1 * s := by linarith
  have hm := nearSquareBox_mix h.1.convex hr hs
    (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num) ht hy hdif
  simp only [one_mul, one_smul, add_sub_cancel] at hm
  have hu : gauge B (nearSquareBox_dir p x) ≤ r + s := by
    apply ((nearSquareBox_gauge_ray hd hd' h p x).2 _ (add_pos hr hs)).mpr
    convert hm using 2
  change (gauge B (nearSquareBox_dir p x) - 1) - (r - 1) ≤ s
  linarith

private theorem nearSquareBox_face_lip {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B)
    (p : Fin 2 × Bool) :
    LipschitzWith 2 (faceGauge B p) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  norm_num only [NNReal.coe_ofNat]
  refine abs_le.mpr ⟨?_, nearSquareBox_face_lip_aux hd hd' h p x y⟩
  have h' := nearSquareBox_face_lip_aux hd hd' h p y x
  rw [abs_sub_comm y x] at h'
  linarith

private theorem nearSquareBox_line_int {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable f volume (-1 : ℝ) 1 := by
  apply ContinuousOn.intervalIntegrable
  rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private theorem nearSquareBox_line_mono {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (h : ∀ z ∈ Icc (-1 : ℝ) 1, f z ≤ g z) :
    lineMean f ≤ lineMean g := by
  unfold lineMean
  exact div_le_div_of_nonneg_right
    (intervalIntegral.integral_mono_on (by norm_num)
      (nearSquareBox_line_int hf) (nearSquareBox_line_int hg) h) (by norm_num)

private theorem nearSquareBox_line_add {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    lineMean (fun z => f z + g z) = lineMean f + lineMean g := by
  unfold lineMean
  rw [intervalIntegral.integral_add
    (nearSquareBox_line_int hf) (nearSquareBox_line_int hg)]
  ring

private theorem nearSquareBox_line_sub {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    lineMean (fun z => f z - g z) = lineMean f - lineMean g := by
  unfold lineMean
  rw [intervalIntegral.integral_sub
    (nearSquareBox_line_int hf) (nearSquareBox_line_int hg)]
  ring

private theorem nearSquareBox_line_mul (c : ℝ) (f : ℝ → ℝ) :
    lineMean (fun z => c * f z) = c * lineMean f := by
  unfold lineMean
  rw [intervalIntegral.integral_const_mul]
  ring

private theorem nearSquareBox_line_const (c : ℝ) :
    lineMean (fun _ => c) = c := by
  norm_num [lineMean, intervalIntegral.integral_const, smul_eq_mul]
  <;> ring

private theorem nearSquareBox_line_nonneg {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (h : ∀ z ∈ Icc (-1 : ℝ) 1, 0 ≤ f z) :
    0 ≤ lineMean f := by
  rw [← nearSquareBox_line_const 0]
  exact nearSquareBox_line_mono continuousOn_const hf h

private theorem nearSquareBox_rad_bounds {δ f : ℝ}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (hf : |f| ≤ 2 * δ) :
    0 < 1 + f ∧ 1 / 2 ≤ (1 + f)⁻¹ ∧ (1 + f)⁻¹ ≤ 2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hf
  have hp : 0 < 1 + f := by linarith
  refine ⟨hp, ?_, ?_⟩
  · rw [← one_div, le_div_iff₀ hp]
    linarith
  · rw [← one_div, div_le_iff₀ hp]
    linarith

private theorem nearSquareBox_rad_cont {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B)
    (p : Fin 2 × Bool) :
    ContinuousOn (nearSquareBox_rad B p) (Icc (-1 : ℝ) 1) := by
  have hf := (nearSquareBox_face_lip hd hd' h p).continuous
  unfold nearSquareBox_rad
  apply ContinuousOn.inv₀ (by fun_prop)
  intro z hz
  exact (nearSquareBox_rad_bounds hd hd'
    (nearSquareBox_face_bound hd hd' h p hz)).1.ne'

private theorem nearSquareBox_rad_mem {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B)
    (p : Fin 2 × Bool) (z r : ℝ) (hr : 0 < r) :
    r • nearSquareBox_dir p z ∈ B ↔ r ≤ nearSquareBox_rad B p z := by
  have hp := nearSquareBox_gauge_pos hd hd' h p z
  have he := (nearSquareBox_gauge_ray hd hd' h p z).2 r⁻¹ (inv_pos.mpr hr)
  rw [inv_inv] at he
  rw [← he]
  have hrad : nearSquareBox_rad B p z = (gauge B (nearSquareBox_dir p z))⁻¹ := by
    unfold nearSquareBox_rad
    change (1 + (gauge B (nearSquareBox_dir p z) - 1))⁻¹ = _
    congr 1
    ring
  rw [hrad, ← one_div, ← one_div, le_div_iff₀ hr, le_div_iff₀ hp, mul_comm]

private theorem nearSquareBox_cube_eq : cube 2 = CubeLocal.cube 2 := by
  ext x
  change (∀ i, |x i| ≤ 1) ↔
    ((fun _ => (-1 : ℝ)) ≤ x ∧ x ≤ fun _ => (1 : ℝ))
  constructor
  · intro hx
    exact ⟨fun i => (abs_le.mp (hx i)).1, fun i => (abs_le.mp (hx i)).2⟩
  · rintro ⟨hl, hu⟩ i
    exact abs_le.mpr ⟨hl i, hu i⟩

private theorem nearSquareBox_cube_vol : volume.real (cube 2) = 4 := by
  rw [nearSquareBox_cube_eq]
  change CubeLocal.vol (CubeLocal.cube 2) = 4
  rw [CubeLocal.cube_vol]
  norm_num

private def nearSquareBox_domain : Set (Vec 2) :=
  {x | 0 < x 0 ∧ x 1 ∈ Ioc (-1 : ℝ) 1}

private theorem nearSquareBox_domain_meas :
    MeasurableSet nearSquareBox_domain := by
  exact (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
    (measurableSet_Ioc.preimage (measurable_pi_apply 1))

private theorem nearSquareBox_iterated_aux
    (e : (ℝ × ℝ) ≃ᵐ Vec 2)
    (he : MeasurePreserving e (volume.prod volume) volume)
    (he0 : ∀ w, e w 0 = w.1) (he1 : ∀ w, e w 1 = w.2)
    (g : Vec 2 → ℝ) (hg : IntegrableOn g nearSquareBox_domain) :
    (∫ x in nearSquareBox_domain, g x) =
      ∫ z in (-1 : ℝ)..1, ∫ r in Ioi (0 : ℝ), g (e (r, z)) := by
  have hd := nearSquareBox_domain_meas
  have hi : Integrable (fun w => nearSquareBox_domain.indicator g (e w))
      (volume.prod volume) := by
    have hi' : Integrable (nearSquareBox_domain.indicator g)
        (Measure.map e (volume.prod volume)) := by
      rw [he.map_eq]
      exact hg.integrable_indicator hd
    rw [e.measurableEmbedding.integrable_map_iff] at hi'
    exact hi'
  rw [← integral_indicator hd,
    ← he.integral_comp e.measurableEmbedding,
    integral_prod_symm _ hi,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ Ioc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hz, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with r
    by_cases hr : 0 < r
    · have hx : e (r, z) ∈ nearSquareBox_domain := by
        simpa [nearSquareBox_domain, he0, he1] using And.intro hr hz
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr)]
    · have hx : e (r, z) ∉ nearSquareBox_domain := by
        simp [nearSquareBox_domain, he0, hr]
      rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr)]
  · rw [Set.indicator_of_notMem hz]
    have hz' : ∀ r : ℝ, e (r, z) ∉ nearSquareBox_domain := by
      intro r hr
      apply hz
      have ht := hr.2
      rw [he1] at ht
      exact ht
    simp [Set.indicator_of_notMem, hz']

private theorem nearSquareBox_det (A : Vec 2 →L[ℝ] Vec 2) :
    A.det = A (Pi.single 0 1) 0 * A (Pi.single 1 1) 1 -
      A (Pi.single 1 1) 0 * A (Pi.single 0 1) 1 := by
  change LinearMap.det (A : Vec 2 →ₗ[ℝ] Vec 2) = _
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp [LinearMap.toMatrix'_apply]

private theorem nearSquareBox_deriv (u v : Vec 2)
    (huv : |u 0 * v 1 - u 1 * v 0| = 1) (x : Vec 2) :
    ∃ A : Vec 2 →L[ℝ] Vec 2,
      HasFDerivAt (fun y : Vec 2 => y 0 • u + (y 0 * y 1) • v) A x ∧
        |A.det| = |x 0| := by
  let l : Vec 2 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let m : Vec 2 →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hl : HasFDerivAt (fun y : Vec 2 => y 0) l x := l.hasFDerivAt
  have hm : HasFDerivAt (fun y : Vec 2 => y 1) m x := m.hasFDerivAt
  refine ⟨_, (hl.smul_const u).add ((hl.mul hm).smul_const v), ?_⟩
  rw [nearSquareBox_det]
  conv_rhs => rw [← mul_one |x 0|, ← huv, ← abs_mul]
  congr 1
  simp [l, m, Pi.single_apply, smul_eq_mul]
  <;> ring

private theorem nearSquareBox_sector (f : Vec 2 → ℝ) (hf : Integrable f)
    (u v : Vec 2) (L M : Vec 2 → ℝ)
    (huv : |u 0 * v 1 - u 1 * v 0| = 1)
    (hl : ∀ r s : ℝ, L (r • u + s • v) = r)
    (hm : ∀ r s : ℝ, M (r • u + s • v) = s)
    (hr : ∀ x, L x • u + M x • v = x) :
    (∫ x in {x | -L x < M x ∧ M x ≤ L x}, f x) =
      ∫ z in (-1 : ℝ)..1, ∫ r in Ioi (0 : ℝ),
        r * f (r • u + (r * z) • v) := by
  let F : Vec 2 → Vec 2 := fun x => x 0 • u + (x 0 * x 1) • v
  have hL (x : Vec 2) : L (F x) = x 0 := hl _ _
  have hM (x : Vec 2) : M (F x) = x 0 * x 1 := hm _ _
  have him : F '' nearSquareBox_domain = {x | -L x < M x ∧ M x ≤ L x} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change -L (F y) < M (F y) ∧ M (F y) ≤ L (F y)
      rw [hL, hM]
      obtain ⟨hy0, hy1, hy2⟩ := hy
      constructor
      · nlinarith [mul_lt_mul_of_pos_left hy1 hy0]
      · nlinarith [mul_le_mul_of_nonneg_left hy2 hy0.le]
    · rintro ⟨hx, hx'⟩
      have hp : 0 < L x := by linarith
      let y : Vec 2 := ![L x, M x / L x]
      have hy0 : y 0 = L x := rfl
      have hy1 : y 1 = M x / L x := rfl
      refine ⟨y, ?_, ?_⟩
      · change 0 < y 0 ∧ -1 < y 1 ∧ y 1 ≤ 1
        rw [hy0, hy1, lt_div_iff₀ hp, div_le_iff₀ hp]
        exact ⟨hp, by linarith, by linarith⟩
      · dsimp only [F]
        rw [hy0, hy1, mul_div_cancel₀ _ hp.ne']
        exact hr x
  have hinj : InjOn F nearSquareBox_domain := by
    intro x hx y _ hxy
    have h0 := congrArg L hxy
    have h1 := congrArg M hxy
    rw [hL, hL] at h0
    rw [hM, hM, ← h0] at h1
    have h1' := mul_left_cancel₀ hx.1.ne' h1
    funext i
    fin_cases i
    · exact h0
    · exact h1'
  choose A hA hdet using nearSquareBox_deriv u v huv
  have hd := nearSquareBox_domain_meas
  have hder : ∀ x ∈ nearSquareBox_domain,
      HasFDerivWithinAt F (A x) nearSquareBox_domain x :=
    fun x _ => (hA x).hasFDerivWithinAt
  have hi : IntegrableOn (fun x => |(A x).det| • f (F x)) nearSquareBox_domain := by
    exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume hd hder hinj f).mp hf.integrableOn
  let g : Vec 2 → ℝ := fun x => x 0 * f (F x)
  have heq : (fun x => |(A x).det| • f (F x)) =ᵐ[volume.restrict nearSquareBox_domain] g := by
    filter_upwards [ae_restrict_mem hd] with x hx
    simp only [g, hdet, abs_of_pos hx.1, smul_eq_mul]
  have hg : IntegrableOn g nearSquareBox_domain := Integrable.congr hi heq
  rw [← him, integral_image_eq_integral_abs_det_fderiv_smul volume hd hder hinj f,
    integral_congr_ae heq]
  have he := (volume_preserving_finTwoArrow ℝ).symm
  exact nearSquareBox_iterated_aux _ he (fun _ => rfl) (fun _ => rfl) g hg

set_option maxHeartbeats 800000 in
private theorem nearSquareBox_polar (f : Vec 2 → ℝ) (hf : Integrable f) :
    (∫ x, f x) = ∑ p : Fin 2 × Bool,
      ∫ z in (-1 : ℝ)..1, ∫ r in Ioi (0 : ℝ),
        r * f (r • nearSquareBox_dir p z) := by
  let A : Set (Vec 2) := {x | -x 0 < x 1 ∧ x 1 ≤ x 0}
  let B : Set (Vec 2) := {x | -(-x 0) < -x 1 ∧ -x 1 ≤ -x 0}
  let C : Set (Vec 2) := {x | -x 1 < -x 0 ∧ -x 0 ≤ x 1}
  let D : Set (Vec 2) := {x | -(-x 1) < x 0 ∧ x 0 ≤ -x 1}
  have h0 : Measurable (fun x : Vec 2 => x 0) := measurable_pi_apply 0
  have h1 : Measurable (fun x : Vec 2 => x 1) := measurable_pi_apply 1
  have ma : MeasurableSet A :=
    (measurableSet_lt h0.neg h1).inter (measurableSet_le h1 h0)
  have mb : MeasurableSet B :=
    (measurableSet_lt h0.neg.neg h1.neg).inter (measurableSet_le h1.neg h0.neg)
  have mc : MeasurableSet C :=
    (measurableSet_lt h1.neg h0.neg).inter (measurableSet_le h0.neg h1)
  have md : MeasurableSet D :=
    (measurableSet_lt h1.neg.neg h0).inter (measurableSet_le h0 h1.neg)
  have hsplit : (∫ x, f x) =
      ((∫ x in A, f x) + ∫ x in B, f x) +
      ((∫ x in C, f x) + ∫ x in D, f x) := by
    have hab : Integrable (fun x => A.indicator f x + B.indicator f x) :=
      (hf.indicator ma).add (hf.indicator mb)
    have hcd : Integrable (fun x => C.indicator f x + D.indicator f x) :=
      (hf.indicator mc).add (hf.indicator md)
    rw [← integral_indicator ma, ← integral_indicator mb,
      ← integral_indicator mc, ← integral_indicator md,
      ← integral_add (hf.indicator ma) (hf.indicator mb),
      ← integral_add (hf.indicator mc) (hf.indicator md),
      ← integral_add hab hcd]
    apply integral_congr_ae
    have hn : ∀ᵐ x : Vec 2, x ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hn] with x hx
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      apply hx
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    simp only [Set.indicator, A, B, C, D, mem_setOf_eq]
    split_ifs <;> first | ring1 | (exfalso; grind)
  let u : Vec 2 := Pi.single 0 1
  let v : Vec 2 := Pi.single 1 1
  let J := fun (p : Fin 2 × Bool) (z : ℝ) =>
    ∫ r in Ioi (0 : ℝ), r * f (r • nearSquareBox_dir p z)
  have ht (a b : Vec 2) (p : Fin 2 × Bool) (k : ℝ)
      (hk : k = 1 ∨ k = -1)
      (he : ∀ r z : ℝ, r • a + (r * z) • b = r • nearSquareBox_dir p (k * z)) :
      (∫ z in (-1 : ℝ)..1, ∫ r in Ioi (0 : ℝ), r * f (r • a + (r * z) • b)) =
        ∫ z in (-1 : ℝ)..1, J p z := by
    calc
      _ = ∫ z in (-1 : ℝ)..1, J p (k * z) := by
        apply intervalIntegral.integral_congr
        intro z _
        dsimp only [J]
        apply integral_congr_ae
        filter_upwards with r
        rw [he]
      _ = _ := by
        rcases hk with rfl | rfl
        · simp
        · simp only [neg_one_mul]
          rw [intervalIntegral.integral_comp_neg, neg_neg]
  have ha : (∫ x in A, f x) = ∫ z in (-1 : ℝ)..1, J (0, true) z := by
    refine (nearSquareBox_sector f hf u v (fun x => x 0) (fun x => x 1)
      ?_ ?_ ?_ ?_).trans (ht u v (0, true) 1 (Or.inl rfl) ?_)
    · norm_num [u, v, Pi.single_apply]
    · intro r s
      norm_num [u, v, Pi.single_apply]
    · intro r s
      norm_num [u, v, Pi.single_apply]
    · intro x
      funext i
      fin_cases i <;> norm_num [u, v, Pi.single_apply]
    · intro r z
      funext i
      fin_cases i <;> norm_num [u, v, nearSquareBox_dir, Pi.single_apply] <;> ring
  have hb : (∫ x in B, f x) = ∫ z in (-1 : ℝ)..1, J (0, false) z := by
    refine (nearSquareBox_sector f hf (-u) (-v) (fun x => -x 0) (fun x => -x 1)
      ?_ ?_ ?_ ?_).trans (ht (-u) (-v) (0, false) 1 (Or.inl rfl) ?_)
    · norm_num [u, v, Pi.single_apply]
    · intro r s
      norm_num [u, v, Pi.single_apply]
    · intro r s
      norm_num [u, v, Pi.single_apply]
    · intro x
      funext i
      fin_cases i <;> norm_num [u, v, Pi.single_apply]
    · intro r z
      funext i
      fin_cases i <;> norm_num [u, v, nearSquareBox_dir, Pi.single_apply] <;> ring
  have hc : (∫ x in C, f x) = ∫ z in (-1 : ℝ)..1, J (1, true) z := by
    refine (nearSquareBox_sector f hf v (-u) (fun x => x 1) (fun x => -x 0)
      ?_ ?_ ?_ ?_).trans (ht v (-u) (1, true) (-1) (Or.inr rfl) ?_)
    · norm_num [u, v, Pi.single_apply]
    · intro r s
      norm_num [u, v, Pi.single_apply]
    · intro r s
      norm_num [u, v, Pi.single_apply]
    · intro x
      funext i
      fin_cases i <;> norm_num [u, v, Pi.single_apply]
    · intro r z
      funext i
      fin_cases i <;> norm_num [u, v, nearSquareBox_dir, Pi.single_apply] <;> ring
  have hd : (∫ x in D, f x) = ∫ z in (-1 : ℝ)..1, J (1, false) z := by
    refine (nearSquareBox_sector f hf (-v) u (fun x => -x 1) (fun x => x 0)
      ?_ ?_ ?_ ?_).trans (ht (-v) u (1, false) (-1) (Or.inr rfl) ?_)
    · norm_num [u, v, Pi.single_apply]
    · intro r s
      norm_num [u, v, Pi.single_apply]
    · intro r s
      norm_num [u, v, Pi.single_apply]
    · intro x
      funext i
      fin_cases i <;> norm_num [u, v, Pi.single_apply]
    · intro r z
      funext i
      fin_cases i <;> norm_num [u, v, nearSquareBox_dir, Pi.single_apply] <;> ring
  rw [hsplit, ha, hb, hc, hd]
  change _ = ∑ p : Fin 2 × Bool, ∫ z in (-1 : ℝ)..1, J p z
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool]
  <;> ring

private theorem nearSquareBox_radial_inner {K : Set (Vec 2)}
    (p : Fin 2 × Bool) (z R : ℝ) (hR : 0 ≤ R)
    (hm : ∀ r : ℝ, 0 < r → (r • nearSquareBox_dir p z ∈ K ↔ r ≤ R))
    (g : Vec 2 → ℝ) :
    (∫ r in Ioi (0 : ℝ), r * K.indicator g (r • nearSquareBox_dir p z)) =
      ∫ r in (0 : ℝ)..R, r * g (r • nearSquareBox_dir p z) := by
  rw [intervalIntegral.integral_of_le hR]
  have he : Ioc (0 : ℝ) R = Iic R ∩ Ioi (0 : ℝ) := by
    ext r
    simp only [mem_Ioc, mem_inter_iff, mem_Iic, mem_Ioi, and_comm]
  rw [he, ← Measure.restrict_restrict measurableSet_Iic,
    ← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  by_cases ht : r ≤ R
  · simp [Set.indicator_of_mem ((hm r hr').mpr ht), ht]
  · simp [Set.indicator_of_notMem (mt (hm r hr').mp ht), ht]

private theorem nearSquareBox_radial_volume {K : Set (Vec 2)}
    (hk : IsCompact K) (R : Fin 2 × Bool → ℝ → ℝ)
    (hp : ∀ p z, z ∈ Icc (-1 : ℝ) 1 → 0 ≤ R p z)
    (hm : ∀ p z, z ∈ Icc (-1 : ℝ) 1 → ∀ r : ℝ, 0 < r →
      (r • nearSquareBox_dir p z ∈ K ↔ r ≤ R p z)) :
    volume.real K = ∑ p, lineMean (fun z => R p z ^ 2) := by
  have hi : Integrable (K.indicator (fun _ => (1 : ℝ))) :=
    (integrableOn_const hk.measure_lt_top.ne).integrable_indicator hk.measurableSet
  have he := nearSquareBox_polar _ hi
  rw [integral_indicator hk.measurableSet, setIntegral_const,
    smul_eq_mul, mul_one] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro p _
  unfold lineMean
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
  dsimp only
  rw [nearSquareBox_radial_inner p z (R p z) (hp p z hz) (hm p z hz)]
  simp only [mul_one]
  rw [show (fun r : ℝ => r) = (fun r : ℝ => r ^ 1) by funext r; ring,
    integral_pow]
  norm_num

private theorem nearSquareBox_volume {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B) :
    volume.real B = ∑ p, lineMean (fun z => nearSquareBox_rad B p z ^ 2) := by
  apply nearSquareBox_radial_volume h.1.compact (nearSquareBox_rad B)
  · intro p z hz
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (nearSquareBox_rad_bounds hd hd' (nearSquareBox_face_bound hd hd' h p hz)).2.1
  · intro p z _ r hr
    exact nearSquareBox_rad_mem hd hd' h p z r hr

private theorem nearSquareBox_volume_bound {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B) :
    1 ≤ volume.real B ∧ volume.real B ≤ 16 := by
  have hl : ∀ p, 1 / 4 ≤ lineMean (fun z => nearSquareBox_rad B p z ^ 2) := by
    intro p
    rw [← nearSquareBox_line_const (1 / 4)]
    have hc := nearSquareBox_rad_cont hd hd' h p
    apply nearSquareBox_line_mono continuousOn_const (hc.pow 2)
    intro z hz
    change 1 / 4 ≤ nearSquareBox_rad B p z ^ 2
    have hr : 1 / 2 ≤ nearSquareBox_rad B p z :=
      (nearSquareBox_rad_bounds hd hd' (nearSquareBox_face_bound hd hd' h p hz)).2.1
    nlinarith
  have hu : ∀ p, lineMean (fun z => nearSquareBox_rad B p z ^ 2) ≤ 4 := by
    intro p
    rw [← nearSquareBox_line_const 4]
    have hc := nearSquareBox_rad_cont hd hd' h p
    apply nearSquareBox_line_mono (hc.pow 2) continuousOn_const
    intro z hz
    change nearSquareBox_rad B p z ^ 2 ≤ 4
    have hr : 1 / 2 ≤ nearSquareBox_rad B p z ∧ nearSquareBox_rad B p z ≤ 2 :=
      (nearSquareBox_rad_bounds hd hd' (nearSquareBox_face_bound hd hd' h p hz)).2
    nlinarith [hr.1, hr.2]
  rw [nearSquareBox_volume hd hd' h]
  constructor
  · calc
      (1 : ℝ) = ∑ _p : Fin 2 × Bool, (1 / 4 : ℝ) := by norm_num
      _ ≤ _ := Finset.sum_le_sum (fun p _ => hl p)
  · calc
      _ ≤ ∑ _p : Fin 2 × Bool, (4 : ℝ) := Finset.sum_le_sum (fun p _ => hu p)
      _ = 16 := by norm_num

/-! ### The mean of an affine image -/

private lemma nearSquareBox_bz_cube_eq (m : ℕ) :
    cube m = Metric.closedBall (0 : Vec m) 1 := by
  ext x
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  simp only [cube, Set.mem_setOf_eq, Real.norm_eq_abs]

private lemma nearSquareBox_bz_cube (m : ℕ) : ConvexBody (cube m) := by
  rw [nearSquareBox_bz_cube_eq]
  refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, ?_⟩
  refine ⟨0, ?_⟩
  exact interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))

private lemma nearSquareBox_bz_imageBody {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m) (c : Vec m)
    {B : Set (Vec m)} (h : ConvexBody B) :
    ConvexBody ((fun x => T x + c) '' B) := by
  let e : Vec m ≃ₜ Vec m :=
    T.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight c)
  have hc : Continuous (fun x => T x + c) := e.continuous
  have ho : IsOpenMap (fun x => T x + c) := e.isOpenMap
  refine ⟨h.compact.image hc, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, h.convex hx hy ha hb hab, ?_⟩
    change T (a • x + b • y) + c = a • (T x + c) + b • (T y + c)
    rw [map_add, map_smul, map_smul, smul_add, smul_add,
      add_add_add_comm (a • T x) (a • c) (b • T y) (b • c),
      ← add_smul, hab, one_smul]
  · exact (h.interior_nonempty.image (fun x => T x + c)).mono
      (interior_maximal (Set.image_mono interior_subset) (ho _ isOpen_interior))

private lemma nearSquareBox_bz_int_unif {m : ℕ} {B : Set (Vec m)} (hB : MeasurableSet B)
    (g : Vec m → ℝ) :
    (∫ x, g x * unif B x) = (∫ x in B, g x) * (volume.real B)⁻¹ := by
  have he : (fun x => g x * unif B x) =
      B.indicator (fun x => g x * (volume.real B)⁻¹) := by
    funext x
    by_cases hx : x ∈ B <;> simp [unif, hx]
  rw [he, integral_indicator hB, integral_mul_const]

private lemma nearSquareBox_bz_integral_image {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m) (c : Vec m)
    {B : Set (Vec m)} (h : ConvexBody B) (g : Vec m → ℝ) :
    (∫ y, g y * unif ((fun x => T x + c) '' B) y) =
      ∫ x, g (T x + c) * unif B x := by
  let f : Vec m → Vec m := fun x => T x + c
  let L : Vec m →L[ℝ] Vec m := T.toContinuousLinearEquiv.toContinuousLinearMap
  have hI : ConvexBody (f '' B) := nearSquareBox_bz_imageBody T c h
  have hd : ∀ x ∈ B, HasFDerivWithinAt f L B x := by
    intro x _
    exact (L.hasFDerivAt.add_const c).hasFDerivWithinAt
  have hi : Set.InjOn f B := by
    intro x _ y _ hxy
    exact T.injective (add_right_cancel (show T x + c = T y + c from hxy))
  have changeIntegral (u : Vec m → ℝ) :
      (∫ y, u y * unif (f '' B) y) =
        (∫ x in B, u (f x)) * (|L.det| * (volume.real (f '' B))⁻¹) := by
    have hj : (∫ y in f '' B, u y) = ∫ x in B, |L.det| • u (f x) := by
      exact integral_image_eq_integral_abs_det_fderiv_smul volume
        h.compact.measurableSet (f' := fun _ => L) hd hi u
    rw [nearSquareBox_bz_int_unif hI.compact.measurableSet, hj]
    simp only [smul_eq_mul, integral_const_mul]
    ring
  have h1 := changeIntegral (fun _ => 1)
  simp only [one_mul, (unif_facts hI).2.2.2, setIntegral_const,
    smul_eq_mul, mul_one] at h1
  have hV : |L.det| * (volume.real (f '' B))⁻¹ = (volume.real B)⁻¹ := by
    apply mul_left_cancel₀ (unif_facts h).1.ne'
    rw [mul_inv_cancel₀ (unif_facts h).1.ne']
    exact h1.symm
  change (∫ y, g y * unif (f '' B) y) = ∫ x, g (f x) * unif B x
  rw [changeIntegral g, hV,
    nearSquareBox_bz_int_unif h.compact.measurableSet (fun x => g (f x))]

private lemma nearSquareBox_bz_mean_image {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m) (c : Vec m)
    {B : Set (Vec m)} (h : ConvexBody B) :
    mean (unif ((fun x => T x + c) '' B)) = T (mean (unif B)) + c := by
  have hid : IntegrableOn (fun x : Vec m => x) B :=
    continuous_id.continuousOn.integrableOn_compact h.compact
  have hlin (p : Vec m →L[ℝ] ℝ) :
      (∫ x in B, p x) = p (∫ x in B, x) := by
    first
    | exact p.integral_comp_comm hid
    | exact (p.integral_comp_comm hid).symm
  have hm : mean (unif B) = (volume.real B)⁻¹ • (∫ x in B, x) := by
    funext i
    let p : Vec m →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hp : (∫ x in B, x i) = (∫ x in B, x) i := hlin p
    change (∫ x, x i * unif B x) =
      (volume.real B)⁻¹ * (∫ x in B, x) i
    rw [nearSquareBox_bz_int_unif h.compact.measurableSet (fun x => x i), hp, mul_comm]
  funext i
  let p : Vec m →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let L : Vec m →L[ℝ] Vec m := T.toContinuousLinearEquiv.toContinuousLinearMap
  have hp : (∫ x in B, T x i) = T (∫ x in B, x) i := hlin (p.comp L)
  have hi : IntegrableOn (fun x : Vec m => T x i) B :=
    (p.comp L).continuous.continuousOn.integrableOn_compact h.compact
  have hc : IntegrableOn (fun _ : Vec m => c i) B :=
    continuous_const.continuousOn.integrableOn_compact h.compact
  change (∫ y, y i * unif ((fun x => T x + c) '' B) y) =
    T (mean (unif B)) i + c i
  rw [nearSquareBox_bz_integral_image T c h (fun y => y i),
    nearSquareBox_bz_int_unif h.compact.measurableSet (fun x => (T x + c) i)]
  simp only [Pi.add_apply]
  rw [integral_add hi hc, hp, setIntegral_const, smul_eq_mul, hm,
    map_smul, Pi.smul_apply, smul_eq_mul]
  calc
    _ = (volume.real B)⁻¹ * T (∫ x in B, x) i +
        c i * (volume.real B * (volume.real B)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (unif_facts h).1.ne', mul_one]

private lemma nearSquareBox_bz_mean_cube (m : ℕ) : mean (unif (cube m)) = 0 := by
  let N : Vec m ≃ₗ[ℝ] Vec m :=
    { toFun := fun x => -x
      invFun := fun x => -x
      left_inv := fun x => neg_neg x
      right_inv := fun x => neg_neg x
      map_add' := by
        intro x y
        abel
      map_smul' := by
        intro a x
        simp }
  have hn (x : Vec m) (hx : x ∈ cube m) : -x ∈ cube m := by
    intro i
    simpa only [Pi.neg_apply, abs_neg] using hx i
  have hs : (fun x => N x + (0 : Vec m)) '' cube m = cube m := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change -y + (0 : Vec m) ∈ cube m
      rw [add_zero]
      exact hn y hy
    · intro hx
      refine ⟨-x, hn x hx, ?_⟩
      change - -x + 0 = x
      simp
  have hm := nearSquareBox_bz_mean_image N 0 (nearSquareBox_bz_cube m)
  rw [hs, add_zero] at hm
  funext i
  have hi : mean (unif (cube m)) i = -mean (unif (cube m)) i := congrFun hm i
  change mean (unif (cube m)) i = (0 : ℝ)
  linarith

/-! ### The parallelogram -/

private theorem nearSquareBox_pair (P : Fin 2 → Prop) (i : Fin 2) :
    (∀ k, P k) ↔ P i ∧ P (1 - i) := by
  fin_cases i
  · exact Fin.forall_fin_two
  · exact Fin.forall_fin_two.trans and_comm

private theorem nearSquareBox_other (i : Fin 2) : 1 - (1 - i) = i := by
  fin_cases i <;> rfl

private theorem nearSquareBox_dir_val (p : Fin 2 × Bool) (z : ℝ) :
    nearSquareBox_dir p z p.1 = (if p.2 then (1 : ℝ) else -1) ∧
    nearSquareBox_dir p z (1 - p.1) = (if p.2 then (1 : ℝ) else -1) * z := by
  rcases p with ⟨i, s⟩
  fin_cases i <;> cases s <;> norm_num [nearSquareBox_dir, Pi.single_apply]

private def nearSquareBox_par (a : Fin 2 × Bool → ℝ) (b : Fin 2 → ℝ) : Set (Vec 2) :=
  {x | ∀ i, -(1 - a (i, false)) ≤ x i + b i * x (1 - i) ∧
    x i + b i * x (1 - i) ≤ 1 - a (i, true)}

private def nearSquareBox_top (a : Fin 2 × Bool → ℝ) (b : Fin 2 → ℝ)
    (p : Fin 2 × Bool) (z : ℝ) : ℝ :=
  max ((1 + b p.1 * z) / (1 - a p))
    (max ((z + b (1 - p.1)) / (1 - a (1 - p.1, p.2)))
      (-(z + b (1 - p.1)) / (1 - a (1 - p.1, !p.2))))

private theorem nearSquareBox_top_cont (a : Fin 2 × Bool → ℝ) (b : Fin 2 → ℝ)
    (p : Fin 2 × Bool) : Continuous (nearSquareBox_top a b p) := by
  unfold nearSquareBox_top
  refine Continuous.max (Continuous.div_const (by fun_prop) _)
    (Continuous.max (Continuous.div_const (by fun_prop) _)
      (Continuous.div_const (by fun_prop) _))

private theorem nearSquareBox_side {κ c z b : ℝ} (hk : 0 ≤ κ) (hk' : κ ≤ 1 / 8)
    (hc : |c| ≤ κ) (hb : |b| ≤ κ) (hz : |z| ≤ 1) :
    (z + b) / (1 - c) ≤ |z| + 3 * κ := by
  have hc1 := (abs_le.mp hc).2
  have hb1 := (abs_le.mp hb).2
  have hz1 := le_abs_self z
  have hz0 := abs_nonneg z
  rw [div_le_iff₀ (by linarith)]
  have h1 : (|z| + 3 * κ) * (1 - κ) ≤ (|z| + 3 * κ) * (1 - c) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hz hk, mul_le_mul_of_nonneg_left hk' hk]

private theorem nearSquareBox_first {κ a b z : ℝ} (hk : 0 ≤ κ) (hk' : κ ≤ 1 / 8)
    (ha : |a| ≤ κ) (hb : |b| ≤ κ) (hz : |z| ≤ 1) :
    |(1 + b * z) / (1 - a) - (1 + a + b * z)| ≤ 3 * κ ^ 2 ∧
      1 - 3 * κ ≤ (1 + b * z) / (1 - a) := by
  have ha1 := abs_le.mp ha
  have hp : 0 < 1 - a := by linarith [ha1.2]
  have hbz : |b * z| ≤ κ := by
    rw [abs_mul]
    calc |b| * |z| ≤ κ * 1 := mul_le_mul hb hz (abs_nonneg _) hk
      _ = κ := mul_one κ
  have he : (1 + b * z) / (1 - a) - (1 + a + b * z) = a * (a + b * z) / (1 - a) := by
    field_simp
    ring
  have hn : |a * (a + b * z)| ≤ 2 * κ ^ 2 := by
    rw [abs_mul]
    calc |a| * |a + b * z| ≤ κ * (2 * κ) :=
          mul_le_mul ha ((abs_add_le _ _).trans (by linarith)) (abs_nonneg _) hk
      _ = 2 * κ ^ 2 := by ring
  have h1 : |(1 + b * z) / (1 - a) - (1 + a + b * z)| ≤ 3 * κ ^ 2 := by
    rw [he, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    have : 3 * κ ^ 2 * (7 / 8) ≤ 3 * κ ^ 2 * (1 - a) :=
      mul_le_mul_of_nonneg_left (by linarith [ha1.2]) (by positivity)
    nlinarith [sq_nonneg κ]
  refine ⟨h1, ?_⟩
  have h2 := (abs_le.mp h1).1
  have h3 := (abs_le.mp hbz).1
  nlinarith [mul_le_mul_of_nonneg_left hk' hk, ha1.1]

private theorem nearSquareBox_top_bound {κ : ℝ} {a : Fin 2 × Bool → ℝ} {b : Fin 2 → ℝ}
    (hk : 0 ≤ κ) (hk' : κ ≤ 1 / 8) (ha : ∀ p, |a p| ≤ κ) (hb : ∀ i, |b i| ≤ κ)
    (p : Fin 2 × Bool) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    |1 + a p + b p.1 * z - nearSquareBox_top a b p z| ≤
      3 * κ ^ 2 + max 0 (|z| - 1 + 6 * κ) ∧ 1 / 2 ≤ nearSquareBox_top a b p z := by
  have hz' : |z| ≤ 1 := abs_le.mpr hz
  obtain ⟨h1, h2⟩ := nearSquareBox_first hk hk' (ha p) (hb p.1) hz'
  have h3 := nearSquareBox_side hk hk' (ha (1 - p.1, p.2)) (hb (1 - p.1)) hz'
  have h4 : -(z + b (1 - p.1)) / (1 - a (1 - p.1, !p.2)) ≤ |z| + 3 * κ := by
    have h := nearSquareBox_side (z := -z) (b := -b (1 - p.1)) hk hk'
      (ha (1 - p.1, !p.2)) (by rw [abs_neg]; exact hb (1 - p.1)) (by rwa [abs_neg])
    rw [abs_neg] at h
    rwa [neg_add]
  have hl : (1 + b p.1 * z) / (1 - a p) ≤ nearSquareBox_top a b p z := le_max_left _ _
  have hm0 : 0 ≤ max 0 (|z| - 1 + 6 * κ) := le_max_left _ _
  have hm1 : |z| - 1 + 6 * κ ≤ max 0 (|z| - 1 + 6 * κ) := le_max_right _ _
  have hu : nearSquareBox_top a b p z ≤
      (1 + b p.1 * z) / (1 - a p) + max 0 (|z| - 1 + 6 * κ) := by
    unfold nearSquareBox_top
    refine max_le (by linarith) (max_le (by linarith) (by linarith))
  have h5 := abs_le.mp h1
  refine ⟨abs_le.mpr ⟨by linarith [h5.2], by linarith [h5.1]⟩, by linarith⟩

private theorem nearSquareBox_par_ray {κ : ℝ} {a : Fin 2 × Bool → ℝ} {b : Fin 2 → ℝ}
    (hk : 0 ≤ κ) (hk' : κ ≤ 1 / 8) (ha : ∀ p, |a p| ≤ κ) (hb : ∀ i, |b i| ≤ κ)
    (p : Fin 2 × Bool) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) {r : ℝ} (hr : 0 < r) :
    r • nearSquareBox_dir p z ∈ nearSquareBox_par a b ↔
      r ≤ (nearSquareBox_top a b p z)⁻¹ := by
  have ht : 0 < nearSquareBox_top a b p z := by
    linarith [(nearSquareBox_top_bound hk hk' ha hb p hz).2]
  have hd (q : Fin 2 × Bool) : 0 < 1 - a q := by linarith [(abs_le.mp (ha q)).2]
  have hbz : |b p.1 * z| ≤ 1 / 8 := by
    rw [abs_mul]
    calc |b p.1| * |z| ≤ 1 / 8 * 1 :=
          mul_le_mul ((hb p.1).trans hk') (abs_le.mpr hz) (abs_nonneg _) (by norm_num)
      _ = 1 / 8 := mul_one _
  have hpos : 0 ≤ r * (1 + b p.1 * z) :=
    mul_nonneg hr.le (by linarith [(abs_le.mp hbz).1])
  have hright : r ≤ (nearSquareBox_top a b p z)⁻¹ ↔
      (1 + b p.1 * z) * r ≤ 1 * (1 - a p) ∧
      (z + b (1 - p.1)) * r ≤ 1 * (1 - a (1 - p.1, p.2)) ∧
      -(z + b (1 - p.1)) * r ≤ 1 * (1 - a (1 - p.1, !p.2)) := by
    rw [← one_div, le_div_iff₀ ht, ← le_div_iff₀' hr]
    unfold nearSquareBox_top
    rw [max_le_iff, max_le_iff, div_le_div_iff₀ (hd _) hr, div_le_div_iff₀ (hd _) hr,
      div_le_div_iff₀ (hd _) hr]
  rw [hright]
  unfold nearSquareBox_par
  rw [mem_setOf_eq, nearSquareBox_pair _ p.1]
  simp only [nearSquareBox_other, Pi.smul_apply, smul_eq_mul,
    (nearSquareBox_dir_val p z).1, (nearSquareBox_dir_val p z).2]
  have h1 := hd (p.1, true)
  have h2 := hd (p.1, false)
  rcases p with ⟨i, s⟩
  cases s
  · simp only [Bool.false_eq_true, if_false, Bool.not_false] at *
    constructor
    · rintro ⟨⟨h3, h4⟩, h5, h6⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h3, h4, h5⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · simp only [if_true, Bool.not_true] at *
    constructor
    · rintro ⟨⟨h3, h4⟩, h5, h6⟩
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨h3, h4, h5⟩
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

private theorem nearSquareBox_par_bound {κ : ℝ} {a : Fin 2 × Bool → ℝ} {b : Fin 2 → ℝ}
    (hk' : κ ≤ 1 / 8) (ha : ∀ p, |a p| ≤ κ) (hb : ∀ i, |b i| ≤ κ)
    {x : Vec 2} (hx : x ∈ nearSquareBox_par a b) (i : Fin 2) : |x i| ≤ 2 := by
  have key (k : Fin 2) : |x k| ≤ 9 / 8 + 1 / 8 * |x (1 - k)| := by
    have h1 := hx k
    have h2 := (abs_le.mp (ha (k, true))).1
    have h3 := (abs_le.mp (ha (k, false))).1
    have h4 : |b k * x (1 - k)| ≤ 1 / 8 * |x (1 - k)| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((hb k).trans hk') (abs_nonneg _)
    have h5 := abs_le.mp h4
    exact abs_le.mpr ⟨by linarith [h1.1, h5.2], by linarith [h1.2, h5.1]⟩
  have h1 := key i
  have h2 := key (1 - i)
  rw [nearSquareBox_other] at h2
  linarith

private theorem nearSquareBox_equiv {κ : ℝ} {b w : Fin 2 → ℝ}
    (hk' : κ ≤ 1 / 8) (hb : ∀ i, |b i| ≤ κ) (hw : ∀ i, 7 / 8 ≤ w i) :
    ∃ S : Vec 2 ≃ₗ[ℝ] Vec 2, ∀ x i, S x i = (x i + b i * x (1 - i)) / w i := by
  let L : Vec 2 →ₗ[ℝ] Vec 2 :=
    { toFun := fun x i => (x i + b i * x (1 - i)) / w i
      map_add' := by
        intro x y
        funext i
        simp only [Pi.add_apply]
        ring
      map_smul' := by
        intro c x
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  have hL (x : Vec 2) (i : Fin 2) : L x i = (x i + b i * x (1 - i)) / w i := rfl
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have key (k : Fin 2) : |x k| ≤ 1 / 8 * |x (1 - k)| := by
      have h1 : L x k = 0 := by rw [hx]; rfl
      rw [hL, div_eq_zero_iff] at h1
      have h2 : x k = -(b k * x (1 - k)) := by
        rcases h1 with h1 | h1
        · linarith
        · linarith [hw k]
      rw [h2, abs_neg, abs_mul]
      exact mul_le_mul_of_nonneg_right ((hb k).trans hk') (abs_nonneg _)
    funext i
    have h1 := key i
    have h2 := key (1 - i)
    rw [nearSquareBox_other] at h2
    have h3 : |x i| ≤ 0 := by linarith [abs_nonneg (x i), abs_nonneg (x (1 - i))]
    exact abs_nonpos_iff.mp h3
  exact ⟨LinearEquiv.ofInjectiveEndo L hi, fun x i => rfl⟩

private theorem nearSquareBox_par_image {κ : ℝ} {a : Fin 2 × Bool → ℝ} {b : Fin 2 → ℝ}
    (hk' : κ ≤ 1 / 8) (ha : ∀ p, |a p| ≤ κ) (hb : ∀ i, |b i| ≤ κ) :
    ∃ (S : Vec 2 ≃ₗ[ℝ] Vec 2) (c : Vec 2),
      (∀ u : Vec 2, |S u 0| + |S u 1| ≤ 2 * (|u 0| + |u 1|)) ∧
      nearSquareBox_par a b = (fun y => S.symm y + c) '' cube 2 := by
  let w : Fin 2 → ℝ := fun i => 1 - (a (i, true) + a (i, false)) / 2
  let m : Vec 2 := fun i => (a (i, false) - a (i, true)) / 2 / w i
  have hw (i : Fin 2) : 7 / 8 ≤ w i := by
    dsimp only [w]
    linarith [(abs_le.mp (ha (i, true))).2, (abs_le.mp (ha (i, false))).2]
  obtain ⟨S, hS⟩ := nearSquareBox_equiv hk' hb hw
  refine ⟨S, S.symm m, ?_, ?_⟩
  · intro u
    have key (k : Fin 2) : |S u k| ≤ 8 / 7 * (|u k| + 1 / 8 * |u (1 - k)|) := by
      have hp : 0 < w k := by linarith [hw k]
      rw [hS, abs_div, abs_of_pos hp, div_le_iff₀ hp]
      have h1 : |u k + b k * u (1 - k)| ≤ |u k| + 1 / 8 * |u (1 - k)| := by
        refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right ((hb k).trans hk') (abs_nonneg _)
      have h2 : 0 ≤ |u k| + 1 / 8 * |u (1 - k)| := by positivity
      nlinarith [mul_le_mul_of_nonneg_left (hw k) h2]
    have h0 : |S u 0| ≤ 8 / 7 * (|u 0| + 1 / 8 * |u 1|) := key 0
    have h1 : |S u 1| ≤ 8 / 7 * (|u 1| + 1 / 8 * |u 0|) := key 1
    linarith [abs_nonneg (u 0), abs_nonneg (u 1)]
  · have hc (x : Vec 2) : x ∈ nearSquareBox_par a b ↔ S x - m ∈ cube 2 := by
      change (∀ i, _) ↔ ∀ i, |(S x - m) i| ≤ 1
      refine forall_congr' fun i => ?_
      have hp : 0 < w i := by linarith [hw i]
      have he : (S x - m) i =
          (x i + b i * x (1 - i) - (a (i, false) - a (i, true)) / 2) / w i := by
        rw [Pi.sub_apply, hS, sub_div]
      rw [he, abs_div, abs_of_pos hp, div_le_one hp, abs_le]
      dsimp only [w]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        exact ⟨by linarith, by linarith⟩
    ext x
    rw [hc]
    constructor
    · intro hx
      refine ⟨S x - m, hx, ?_⟩
      change S.symm (S x - m) + S.symm m = x
      rw [map_sub, S.symm_apply_apply, sub_add_cancel]
    · rintro ⟨y, hy, rfl⟩
      change S (S.symm y + S.symm m) - m ∈ cube 2
      rwa [map_add, S.apply_symm_apply, S.apply_symm_apply, add_sub_cancel_right]

/-! ### One face -/

private theorem nearSquareBox_ramp {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    (∫ z in (-1 : ℝ)..1, max 0 (z - 1 + ρ)) ≤ ρ ^ 2 := by
  have hc : Continuous (fun z : ℝ => max 0 (z - 1 + ρ)) := by fun_prop
  have e1 : (∫ z in (-1 : ℝ)..(1 - ρ), max 0 (z - 1 + ρ)) = 0 := by
    have : (∫ z in (-1 : ℝ)..(1 - ρ), max 0 (z - 1 + ρ)) =
        ∫ _z in (-1 : ℝ)..(1 - ρ), (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      intro z hz
      rw [uIcc_of_le (by linarith)] at hz
      exact max_eq_left (by linarith [hz.2])
    rw [this, intervalIntegral.integral_zero]
  have e2 : (∫ z in (1 - ρ)..1, max 0 (z - 1 + ρ)) ≤ ∫ _z in (1 - ρ)..1, ρ := by
    apply intervalIntegral.integral_mono_on (by linarith) (hc.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)
    intro z hz
    exact max_le h0 (by linarith [hz.2])
  rw [intervalIntegral.integral_const, smul_eq_mul] at e2
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1) (1 - ρ)) (hc.intervalIntegrable (1 - ρ) 1), e1]
  nlinarith

private theorem nearSquareBox_tail {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) :
    lineMean (fun z => max 0 (|z| - 1 + ρ)) ≤ ρ ^ 2 := by
  have hr := nearSquareBox_ramp h0 h1
  have hn : (∫ z in (-1 : ℝ)..1, max 0 (-z - 1 + ρ)) =
      ∫ z in (-1 : ℝ)..1, max 0 (z - 1 + ρ) := by
    have h := intervalIntegral.integral_comp_neg (a := (-1 : ℝ)) (b := 1)
      (fun z : ℝ => max 0 (z - 1 + ρ))
    rw [neg_neg] at h
    exact h
  have hc : Continuous (fun z : ℝ => max 0 (z - 1 + ρ)) := by fun_prop
  have hc' : Continuous (fun z : ℝ => max 0 (-z - 1 + ρ)) := by fun_prop
  have hm := nearSquareBox_line_mono (f := fun z => max 0 (|z| - 1 + ρ))
    (g := fun z => max 0 (z - 1 + ρ) + max 0 (-z - 1 + ρ))
    (by fun_prop) (by fun_prop) (by
      intro z _
      have g1 : 0 ≤ max 0 (z - 1 + ρ) := le_max_left _ _
      have g2 : 0 ≤ max 0 (-z - 1 + ρ) := le_max_left _ _
      have g3 : z - 1 + ρ ≤ max 0 (z - 1 + ρ) := le_max_right _ _
      have g4 : -z - 1 + ρ ≤ max 0 (-z - 1 + ρ) := le_max_right _ _
      refine max_le (by linarith) ?_
      rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith)
  rw [nearSquareBox_line_add hc.continuousOn hc'.continuousOn] at hm
  unfold lineMean at hm ⊢
  rw [hn] at hm
  linarith

private theorem nearSquareBox_line_abs {f : ℝ → ℝ} :
    |lineMean f| ≤ lineMean (fun z => |f z|) := by
  unfold lineMean
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right
    (intervalIntegral.abs_integral_le_integral_abs (by norm_num)) (by norm_num)

private theorem nearSquareBox_face {κ : ℝ} {a : Fin 2 × Bool → ℝ} {b : Fin 2 → ℝ}
    (hk : 0 ≤ κ) (hk' : κ ≤ 1 / 8) (ha : ∀ p, |a p| ≤ κ) (hb : ∀ i, |b i| ≤ κ)
    (p : Fin 2 × Bool) {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    lineMean (fun z => |1 + f z - nearSquareBox_top a b p z|) ≤
      lineMean (fun z => |f z - a p - s * z|) + |s - b p.1| + 39 * κ ^ 2 := by
  have hc := nearSquareBox_top_cont a b p
  have h1 : Continuous (fun z => |f z - a p - s * z|) := by fun_prop
  have h2 : Continuous (fun z : ℝ => max 0 (|z| - 1 + 6 * κ)) := by fun_prop
  have hm := nearSquareBox_line_mono
    (f := fun z => |1 + f z - nearSquareBox_top a b p z|)
    (g := fun z => (|f z - a p - s * z| + (|s - b p.1| + 3 * κ ^ 2)) +
      max 0 (|z| - 1 + 6 * κ))
    (by fun_prop) (by fun_prop) (by
      intro z hz
      have h3 := (nearSquareBox_top_bound hk hk' ha hb p hz).1
      have h4 : |(s - b p.1) * z| ≤ |s - b p.1| := by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hz)
      have he : 1 + f z - nearSquareBox_top a b p z =
          (f z - a p - s * z) + (s - b p.1) * z +
            (1 + a p + b p.1 * z - nearSquareBox_top a b p z) := by ring
      change |1 + f z - nearSquareBox_top a b p z| ≤ _
      rw [he]
      have h5 := abs_add_three (f z - a p - s * z) ((s - b p.1) * z)
        (1 + a p + b p.1 * z - nearSquareBox_top a b p z)
      linarith)
  rw [nearSquareBox_line_add (f := fun z => |f z - a p - s * z| +
      (|s - b p.1| + 3 * κ ^ 2)) (by fun_prop) h2.continuousOn,
    nearSquareBox_line_add h1.continuousOn continuousOn_const,
    nearSquareBox_line_const] at hm
  have ht := nearSquareBox_tail (ρ := 6 * κ) (by linarith) (by linarith)
  nlinarith

/-! ### Areas -/

private theorem nearSquareBox_rad_point {u v : ℝ} (hu : 1 / 2 ≤ u) (hv : 1 / 2 ≤ v) :
    (u⁻¹) ^ 2 + (v⁻¹) ^ 2 - 2 * (min u⁻¹ v⁻¹) ^ 2 ≤ 16 * |u - v| := by
  have key : ∀ s t : ℝ, 1 / 2 ≤ s → s ≤ t →
      (s⁻¹) ^ 2 + (t⁻¹) ^ 2 - 2 * (t⁻¹) ^ 2 ≤ 16 * (t - s) := by
    intro s t hs hst
    have hs0 : 0 < s := by linarith
    have ht0 : 0 < t := by linarith
    have h1 : s⁻¹ ≤ 2 := by
      rw [← one_div, div_le_iff₀ hs0]; linarith
    have h2 : t⁻¹ ≤ 2 := by
      rw [← one_div, div_le_iff₀ ht0]; linarith
    have h3 : 0 < s⁻¹ := inv_pos.mpr hs0
    have h4 : 0 < t⁻¹ := inv_pos.mpr ht0
    have he : (s⁻¹) ^ 2 + (t⁻¹) ^ 2 - 2 * (t⁻¹) ^ 2 =
        (t - s) * ((s⁻¹ * t⁻¹) * (s⁻¹ + t⁻¹)) := by
      field_simp
      ring
    have h5 : s⁻¹ * t⁻¹ ≤ 2 * 2 := mul_le_mul h1 h2 h4.le (by norm_num)
    have h6 : (s⁻¹ * t⁻¹) * (s⁻¹ + t⁻¹) ≤ (2 * 2) * 4 :=
      mul_le_mul h5 (by linarith) (by positivity) (by norm_num)
    rw [he]
    have := mul_le_mul_of_nonneg_left h6 (sub_nonneg.mpr hst)
    linarith
  rcases le_total u v with h | h
  · rw [min_eq_right (inv_anti₀ (by linarith) h), abs_of_nonpos (by linarith)]
    linarith [key u v hu h]
  · rw [min_eq_left (inv_anti₀ (by linarith) h), abs_of_nonneg (by linarith)]
    linarith [key v u hv h]

private theorem nearSquareBox_area {δ κ : ℝ} {B : Set (Vec 2)} {a : Fin 2 × Bool → ℝ}
    {b : Fin 2 → ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B)
    (hk : 0 ≤ κ) (hk' : κ ≤ 1 / 8) (ha : ∀ p, |a p| ≤ κ) (hb : ∀ i, |b i| ≤ κ)
    (hP : IsCompact (nearSquareBox_par a b)) :
    volume.real B + volume.real (nearSquareBox_par a b) -
      2 * volume.real (B ∩ nearSquareBox_par a b) ≤
        16 * ∑ p, lineMean (fun z => |1 + faceGauge B p z - nearSquareBox_top a b p z|) := by
  have hR (p : Fin 2 × Bool) (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
      1 / 2 ≤ 1 + faceGauge B p z := by
    linarith [(abs_le.mp (nearSquareBox_face_bound hd hd' h p hz)).1]
  have hS (p : Fin 2 × Bool) (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
      1 / 2 ≤ nearSquareBox_top a b p z := (nearSquareBox_top_bound hk hk' ha hb p hz).2
  have hR0 (p : Fin 2 × Bool) (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
      0 ≤ nearSquareBox_rad B p z := inv_nonneg.mpr (by linarith [hR p z hz])
  have hS0 (p : Fin 2 × Bool) (z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
      0 ≤ (nearSquareBox_top a b p z)⁻¹ := inv_nonneg.mpr (by linarith [hS p z hz])
  have v1 := nearSquareBox_volume hd hd' h
  have v2 := nearSquareBox_radial_volume hP (fun p z => (nearSquareBox_top a b p z)⁻¹)
    hS0 (fun p z hz r hr => nearSquareBox_par_ray hk hk' ha hb p hz hr)
  have v3 := nearSquareBox_radial_volume (h.1.compact.inter_right hP.isClosed)
    (fun p z => min (nearSquareBox_rad B p z) (nearSquareBox_top a b p z)⁻¹)
    (fun p z hz => le_min (hR0 p z hz) (hS0 p z hz))
    (fun p z hz r hr => by
      rw [mem_inter_iff, nearSquareBox_rad_mem hd hd' h p z r hr,
        nearSquareBox_par_ray hk hk' ha hb p hz hr, le_min_iff])
  rw [v1, v2, v3, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun p _ => ?_
  have c1 : ContinuousOn (nearSquareBox_rad B p) (Icc (-1 : ℝ) 1) :=
    nearSquareBox_rad_cont hd hd' h p
  have c2 : ContinuousOn (fun z => (nearSquareBox_top a b p z)⁻¹) (Icc (-1 : ℝ) 1) :=
    (nearSquareBox_top_cont a b p).continuousOn.inv₀
      (fun z hz => by linarith [hS p z hz])
  have c3 : ContinuousOn (fun z => min (nearSquareBox_rad B p z)
      (nearSquareBox_top a b p z)⁻¹) (Icc (-1 : ℝ) 1) :=
    continuous_min.comp_continuousOn (c1.prodMk c2)
  have c4 : Continuous (fun z => |1 + faceGauge B p z - nearSquareBox_top a b p z|) := by
    have g1 := (nearSquareBox_face_lip hd hd' h p).continuous
    have g2 := nearSquareBox_top_cont a b p
    fun_prop
  have k1 : ContinuousOn (fun z => nearSquareBox_rad B p z ^ 2) (Icc (-1 : ℝ) 1) := c1.pow 2
  have k2 : ContinuousOn (fun z => (nearSquareBox_top a b p z)⁻¹ ^ 2) (Icc (-1 : ℝ) 1) :=
    c2.pow 2
  have k3 : ContinuousOn (fun z => 2 * (min (nearSquareBox_rad B p z)
      (nearSquareBox_top a b p z)⁻¹) ^ 2) (Icc (-1 : ℝ) 1) :=
    continuousOn_const.mul (c3.pow 2)
  have k4 : ContinuousOn (fun z => nearSquareBox_rad B p z ^ 2 +
      (nearSquareBox_top a b p z)⁻¹ ^ 2) (Icc (-1 : ℝ) 1) := k1.add k2
  rw [← nearSquareBox_line_mul, ← nearSquareBox_line_mul, ← nearSquareBox_line_add k1 k2,
    ← nearSquareBox_line_sub k4 k3]
  refine nearSquareBox_line_mono (k4.sub k3) (continuousOn_const.mul c4.continuousOn) ?_
  intro z hz
  exact nearSquareBox_rad_point (hR p z hz) (hS p z hz)

/-! ### Total variation -/

private theorem nearSquareBox_inter_le {A K : Set (Vec 2)} (hA : ConvexBody A)
    (hK : ConvexBody K) : volume.real (A ∩ K) ≤ volume.real A ∧
      volume.real (A ∩ K) ≤ volume.real K :=
  ⟨measureReal_mono inter_subset_left hA.compact.measure_lt_top.ne,
    measureReal_mono inter_subset_right hK.compact.measure_lt_top.ne⟩

private theorem nearSquareBox_tv {A K : Set (Vec 2)} (hA : ConvexBody A)
    (hK : ConvexBody K) :
    tv (unif A) (unif K) ≤
      (volume.real A + volume.real K - 2 * volume.real (A ∩ K)) / volume.real A := by
  classical
  obtain ⟨a0, am, ai, -⟩ := unif_facts hA
  obtain ⟨k0, km, ki, -⟩ := unif_facts hK
  obtain ⟨l1, l2⟩ := nearSquareBox_inter_le hA hK
  obtain ⟨u, hu⟩ : ∃ u, u = volume.real A := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = volume.real K := ⟨_, rfl⟩
  obtain ⟨w, hw⟩ : ∃ w, w = volume.real (A ∩ K) := ⟨_, rfl⟩
  have ind {S : Set (Vec 2)} (hS : IsCompact S) (c : ℝ) :
      Integrable (S.indicator (fun _ : Vec 2 => c)) ∧
        (∫ x, S.indicator (fun _ : Vec 2 => c) x) = volume.real S * c := by
    refine ⟨(integrableOn_const hS.measure_lt_top.ne).integrable_indicator
      hS.measurableSet, ?_⟩
    rw [integral_indicator_const _ hS.measurableSet, smul_eq_mul]
  have i1 := ind hA.compact u⁻¹
  have i2 := ind hK.compact (u⁻¹ + |u⁻¹ - v⁻¹|)
  have i3 := ind (hA.compact.inter_right hK.compact.isClosed) (2 * u⁻¹)
  have j1 : Integrable (fun x => A.indicator (fun _ : Vec 2 => u⁻¹) x +
      K.indicator (fun _ : Vec 2 => u⁻¹ + |u⁻¹ - v⁻¹|) x) := i1.1.add i2.1
  have hi : (∫ x, |unif A x - unif K x|) ≤
      ∫ x, (A.indicator (fun _ : Vec 2 => u⁻¹) x +
        K.indicator (fun _ : Vec 2 => u⁻¹ + |u⁻¹ - v⁻¹|) x) -
          (A ∩ K).indicator (fun _ : Vec 2 => 2 * u⁻¹) x := by
    refine integral_mono (ai.sub ki).abs (j1.sub i3.1) fun x => ?_
    have hu0 : 0 < u⁻¹ := inv_pos.mpr (hu ▸ a0)
    have hv0 : 0 < v⁻¹ := inv_pos.mpr (hv ▸ k0)
    change |unif A x - unif K x| ≤ _
    unfold unif
    rw [← hu, ← hv]
    by_cases hx : x ∈ A <;> by_cases hy : x ∈ K <;>
      simp only [Set.indicator, mem_inter_iff, hx, hy, ite_true, ite_false, and_true,
        and_false, sub_zero, zero_sub, add_zero, zero_add, abs_neg, sub_self, abs_zero,
        abs_of_pos hu0, abs_of_pos hv0, le_refl]
    · linarith
    · linarith [neg_le_abs (u⁻¹ - v⁻¹)]
  rw [integral_sub j1 i3.1, integral_add i1.1 i2.1, i1.2, i2.2, i3.2, ← hu, ← hv, ← hw] at hi
  rw [← hu, ← hw] at l1
  rw [← hv, ← hw] at l2
  rw [← hu] at a0
  rw [← hv] at k0
  have hvu : v * |u⁻¹ - v⁻¹| = |v - u| / u := by
    have : u⁻¹ - v⁻¹ = (v - u) / (u * v) := by field_simp
    rw [this, abs_div, abs_of_pos (mul_pos a0 k0)]
    field_simp
  have hle : |v - u| ≤ u + v - 2 * w := abs_le.mpr ⟨by linarith, by linarith⟩
  have hle' : |v - u| / u ≤ (u + v - 2 * w) / u := div_le_div_of_nonneg_right hle a0.le
  have hsum : u * u⁻¹ + v * (u⁻¹ + |u⁻¹ - v⁻¹|) - w * (2 * u⁻¹) =
      (u + v - 2 * w) / u + v * |u⁻¹ - v⁻¹| := by
    rw [div_eq_mul_inv]
    ring
  unfold tv
  rw [← hu, ← hv, ← hw]
  rw [hsum, hvu] at hi
  linarith

private theorem nearSquareBox_shift (v : Vec 2) :
    tv (unif (cube 2)) (unif ((fun y => y + v) '' cube 2)) ≤ 2 * (|v 0| + |v 1|) := by
  have hc := convexBody_cube 2
  have hs : ConvexBody ((fun y => y + v) '' cube 2) :=
    hc.affine_image (LinearEquiv.refl ℝ (Vec 2)) v
  by_cases hv : |v 0| ≤ 1 ∧ |v 1| ≤ 1
  · have hvol : volume.real ((fun y => y + v) '' cube 2) = 4 := by
      rw [← nearSquareBox_cube_vol]
      simp only [Measure.real_def]
      rw [Set.image_add_right, measure_preimage_add_right]
    have hle : (fun i => -1 + |v i|) ≤ fun i => 1 - |v i| := by
      intro i
      have : |v i| ≤ 1 := by
        fin_cases i
        · exact hv.1
        · exact hv.2
      change -1 + |v i| ≤ 1 - |v i|
      linarith
    have hI : volume.real (Icc (fun i => -1 + |v i|) (fun i => 1 - |v i|)) =
        (2 - 2 * |v 0|) * (2 - 2 * |v 1|) := by
      rw [Measure.real_def, Real.volume_Icc_pi_toReal hle, Fin.prod_univ_two]
      ring
    have hsub : Icc (fun i => -1 + |v i|) (fun i => 1 - |v i|) ⊆
        cube 2 ∩ (fun y => y + v) '' cube 2 := by
      intro x hx
      have h1 (i : Fin 2) : -1 + |v i| ≤ x i := hx.1 i
      have h2 (i : Fin 2) : x i ≤ 1 - |v i| := hx.2 i
      refine ⟨fun i => abs_le.mpr ⟨by linarith [h1 i, abs_nonneg (v i)],
        by linarith [h2 i, abs_nonneg (v i)]⟩, x - v, fun i => ?_, sub_add_cancel x v⟩
      rw [Pi.sub_apply]
      exact abs_le.mpr ⟨by linarith [h1 i, le_abs_self (v i)],
        by linarith [h2 i, neg_le_abs (v i)]⟩
    have hD := measureReal_mono (μ := volume) hsub
      (hc.compact.inter_right hs.compact.isClosed).measure_lt_top.ne
    rw [hI] at hD
    have ht := nearSquareBox_tv hc hs
    rw [hvol, nearSquareBox_cube_vol] at ht
    refine ht.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    nlinarith [mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))]
  · refine (tv_unif_le_one hc hs).trans ?_
    by_contra! hn
    exact hv ⟨by linarith [abs_nonneg (v 0), abs_nonneg (v 1)],
      by linarith [abs_nonneg (v 0), abs_nonneg (v 1)]⟩

private theorem nearSquareBox_mean_diff {A K : Set (Vec 2)} (hA : ConvexBody A)
    (hK : ConvexBody K) (i : Fin 2) (h1 : ∀ x ∈ A, |x i| ≤ 2) (h2 : ∀ x ∈ K, |x i| ≤ 2) :
    |mean (unif A) i - mean (unif K) i| ≤ 4 * tv (unif A) (unif K) := by
  have hint {S : Set (Vec 2)} (hS : ConvexBody S) :
      Integrable (fun x : Vec 2 => x i * unif S x) := by
    have he : (fun x : Vec 2 => x i * unif S x) =
        S.indicator (fun x => x i * (volume.real S)⁻¹) := by
      funext x
      by_cases hx : x ∈ S <;> simp [unif, hx]
    rw [he]
    have hc : Continuous (fun x : Vec 2 => x i * (volume.real S)⁻¹) := by fun_prop
    exact (hc.continuousOn.integrableOn_compact hS.compact).integrable_indicator
      hS.compact.measurableSet
  have ia := (unif_facts hA).2.2.1
  have ik := (unif_facts hK).2.2.1
  have hb : Integrable (fun x => 2 * |unif A x - unif K x|) := (ia.sub ik).abs.const_mul 2
  change |(∫ x : Vec 2, x i * unif A x) - ∫ x : Vec 2, x i * unif K x| ≤ _
  rw [← integral_sub (hint hA) (hint hK)]
  have h := norm_integral_le_of_norm_le (f := fun x : Vec 2 =>
    x i * unif A x - x i * unif K x) hb (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
      by_cases hx : x ∈ A
      · exact mul_le_mul_of_nonneg_right (h1 x hx) (abs_nonneg _)
      · by_cases hy : x ∈ K
        · exact mul_le_mul_of_nonneg_right (h2 x hy) (abs_nonneg _)
        · simp [unif, hx, hy])
  rw [Real.norm_eq_abs, integral_const_mul] at h
  unfold tv
  linarith

private theorem nearSquareBox_center {B P : Set (Vec 2)} (hB : ConvexBody B)
    (h1 : ∀ x ∈ B, ∀ i, |x i| ≤ 2) (h2 : ∀ x ∈ P, ∀ i, |x i| ≤ 2)
    (S : Vec 2 ≃ₗ[ℝ] Vec 2) (c : Vec 2)
    (hS : ∀ u : Vec 2, |S u 0| + |S u 1| ≤ 2 * (|u 0| + |u 1|))
    (hP : P = (fun y => S.symm y + c) '' cube 2) :
    boxDist B ≤ 33 * tv (unif B) (unif P) := by
  have hc := convexBody_cube 2
  have hPb : ConvexBody P := hP ▸ hc.affine_image S.symm c
  have hm : mean (unif P) = c := by
    rw [hP, nearSquareBox_bz_mean_image S.symm c hc, nearSquareBox_bz_mean_cube, map_zero,
      zero_add]
  let v : Vec 2 := S (mean (unif B) - c)
  have hset : (fun x => S.symm x + mean (unif B)) '' cube 2 =
      (fun y => S.symm y + c) '' ((fun y => y + v) '' cube 2) := by
    rw [image_image]
    refine image_congr fun y _ => ?_
    dsimp only [v]
    rw [map_add, S.symm_apply_apply, add_assoc, sub_add_cancel]
  have hbdd : BddBelow (range fun T : Vec 2 ≃ₗ[ℝ] Vec 2 =>
      tv (unif B) (unif ((fun x => T x + mean (unif B)) '' cube 2))) :=
    ⟨0, by rintro _ ⟨T, rfl⟩; exact tv_nonneg _ _⟩
  have hle : boxDist B ≤
      tv (unif B) (unif ((fun x => S.symm x + mean (unif B)) '' cube 2)) :=
    ciInf_le hbdd S.symm
  have hQ : ConvexBody ((fun x => S.symm x + mean (unif B)) '' cube 2) :=
    hc.affine_image S.symm _
  have ht := tv_triangle (unif_facts hB).2.2.1 (unif_facts hPb).2.2.1 (unif_facts hQ).2.2.1
  have hs : tv (unif P) (unif ((fun x => S.symm x + mean (unif B)) '' cube 2)) ≤
      2 * (|v 0| + |v 1|) := by
    rw [hset, hP, tv_unif_image]
    exact nearSquareBox_shift v
  have hv := hS (mean (unif B) - c)
  have d (i : Fin 2) : |(mean (unif B) - c) i| ≤ 4 * tv (unif B) (unif P) := by
    rw [← hm]
    exact nearSquareBox_mean_diff hB hPb i (fun x hx => h1 x hx i) (fun x hx => h2 x hx i)
  have d0 := d 0
  have d1 := d 1
  change |v 0| + |v 1| ≤ _ at hv
  linarith

/-! ### The sizes of the affine parts -/

private theorem nearSquareBox_sizes {δ : ℝ} {B : Set (Vec 2)} (hd : 0 ≤ δ)
    (hd' : δ ≤ 1 / 128) (h : NearSquare δ B) :
    ∃ κ : ℝ, 0 ≤ κ ∧ κ ≤ 1 / 8 ∧ κ ^ 2 ≤ 128 * (δ * faceSize B) ∧
      (∀ p, |lineMean (faceGauge B p)| ≤ κ) ∧ ∀ p, |faceSlope B p| ≤ κ := by
  have hd8 : δ ≤ 1 / 8 := by linarith
  have hc (p : Fin 2 × Bool) : Continuous (faceGauge B p) :=
    (nearSquareBox_face_lip hd hd8 h p).continuous
  have hn (p : Fin 2 × Bool) : 0 ≤ lineMean (fun z => |faceGauge B p z|) :=
    nearSquareBox_line_nonneg (hc p).abs.continuousOn (fun _ _ => abs_nonneg _)
  have h1 (p : Fin 2 × Bool) : lineMean (fun z => |faceGauge B p z|) ≤ 2 * δ := by
    rw [← nearSquareBox_line_const (2 * δ)]
    exact nearSquareBox_line_mono (hc p).abs.continuousOn continuousOn_const
      (fun z hz => nearSquareBox_face_bound hd hd8 h p hz)
  have h2 (p : Fin 2 × Bool) : lineMean (fun z => |faceGauge B p z|) ≤ faceSize B :=
    Finset.single_le_sum (f := fun p => lineMean fun z => |faceGauge B p z|)
      (fun q _ => hn q) (Finset.mem_univ p)
  have hs : 0 ≤ faceSize B := (hn (0, true)).trans (h2 (0, true))
  obtain ⟨m, hm⟩ : ∃ m, m = min (2 * δ) (faceSize B) := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ le_min (by linarith) hs
  have hm1 : m ≤ 2 * δ := hm ▸ min_le_left _ _
  have hm2 : m ≤ faceSize B := hm ▸ min_le_right _ _
  have h3 (p : Fin 2 × Bool) : lineMean (fun z => |faceGauge B p z|) ≤ m :=
    hm ▸ le_min (h1 p) (h2 p)
  refine ⟨8 * m, by linarith, by linarith, ?_, ?_, ?_⟩
  · nlinarith [mul_le_mul hm1 hm2 hm0 (by linarith : (0 : ℝ) ≤ 2 * δ)]
  · intro p
    linarith [nearSquareBox_line_abs (f := faceGauge B p), h3 p]
  · intro p
    unfold faceSlope
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 15 / 2)]
    have h4 := nearSquareBox_line_abs (f := fun z => z * (1 - z ^ 2) * faceGauge B p z)
    have hcp := hc p
    have h5 : lineMean (fun z => |z * (1 - z ^ 2) * faceGauge B p z|) ≤
        lineMean (fun z => |faceGauge B p z|) := by
      apply nearSquareBox_line_mono (by fun_prop) (by fun_prop)
      intro z hz
      change |z * (1 - z ^ 2) * faceGauge B p z| ≤ |faceGauge B p z|
      rw [abs_mul, abs_mul]
      have hz1 : |z| ≤ 1 := abs_le.mpr hz
      have hz2 : z ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one z).mpr hz1
      have hz3 : |1 - z ^ 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith [sq_nonneg z]⟩
      exact mul_le_of_le_one_left (abs_nonneg _)
        (mul_le_one₀ hz1 (abs_nonneg _) hz3)
    linarith [h3 p]

/-- With nearly equal slopes the body is near a parallelogram with the same centroid. -/
theorem near_square_box : ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (δ : ℝ) (B : Set (Vec 2)),
    0 ≤ δ → δ ≤ δ₀ → NearSquare δ B →
      boxDist B ≤ C * (∑ p, faceCost B p +
        ∑ i : Fin 2, |faceSlope B (i, true) - faceSlope B (i, false)| + δ * faceSize B) := by
  obtain ⟨δ₁, C₁, hδ₁, hC₁, hg⟩ := near_square_gap
  refine ⟨min δ₁ (1 / 128), 528 * (C₁ + 1 + 19968), by positivity, by positivity, ?_⟩
  intro δ B hd hδ h
  have hd1 : δ ≤ δ₁ := hδ.trans (min_le_left _ _)
  have hd2 : δ ≤ 1 / 128 := hδ.trans (min_le_right _ _)
  have hd8 : δ ≤ 1 / 8 := by linarith
  obtain ⟨g1, g2, -, -⟩ := hg δ B hd hd1 h
  obtain ⟨κ, hk, hk', hk2, ha₀, hs⟩ := nearSquareBox_sizes hd hd2 h
  let a : Fin 2 × Bool → ℝ := fun p => lineMean (faceGauge B p)
  have ha (p : Fin 2 × Bool) : |a p| ≤ κ := ha₀ p
  let b : Fin 2 → ℝ := fun i => (faceSlope B (i, true) + faceSlope B (i, false)) / 2
  have hb (i : Fin 2) : |b i| ≤ κ := by
    have e1 := abs_le.mp (hs (i, true))
    have e2 := abs_le.mp (hs (i, false))
    exact abs_le.mpr ⟨by dsimp only [b]; linarith [e1.1, e2.1],
      by dsimp only [b]; linarith [e1.2, e2.2]⟩
  obtain ⟨S, c, hS, hP⟩ := nearSquareBox_par_image (a := a) (b := b) hk' ha hb
  have hPb : ConvexBody (nearSquareBox_par a b) :=
    hP ▸ (convexBody_cube 2).affine_image S.symm c
  have hdist := nearSquareBox_center h.1
    (fun x hx i => (nearSquareBox_outer hd h hx i).trans (by linarith))
    (fun x hx i => nearSquareBox_par_bound hk' ha hb hx i) S c hS hP
  have htv := nearSquareBox_tv h.1 hPb
  have harea := nearSquareBox_area hd hd8 h hk hk' ha hb hPb.compact
  have hvol := (nearSquareBox_volume_bound hd hd8 h).1
  obtain ⟨l1, l2⟩ := nearSquareBox_inter_le h.1 hPb
  have htv' := htv.trans (div_le_self (by linarith) hvol)
  have hface (p : Fin 2 × Bool) :
      lineMean (fun z => |1 + faceGauge B p z - nearSquareBox_top a b p z|) ≤
        C₁ * faceCost B p +
          |faceSlope B (p.1, true) - faceSlope B (p.1, false)| / 2 + 39 * κ ^ 2 := by
    have f1 := nearSquareBox_face hk hk' ha hb p
      (nearSquareBox_face_lip hd hd8 h p).continuous (faceSlope B p)
    have f2 : lineMean (fun z => |faceGauge B p z - a p - faceSlope B p * z|) ≤
        C₁ * faceCost B p := g2 p
    have f3 : |faceSlope B p - b p.1| =
        |faceSlope B (p.1, true) - faceSlope B (p.1, false)| / 2 := by
      rcases p with ⟨i, s⟩
      rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_div]
      cases s
      · rw [← abs_neg]
        congr 1
        dsimp only [b]
        ring
      · congr 1
        dsimp only [b]
        ring
    rw [f3] at f1
    linarith
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hface p)
  have hslopes : (∑ p : Fin 2 × Bool,
      |faceSlope B (p.1, true) - faceSlope B (p.1, false)| / 2) =
        ∑ i : Fin 2, |faceSlope B (i, true) - faceSlope B (i, false)| := by
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, add_halves]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hslopes,
    Finset.sum_const, Finset.card_univ] at hsum
  rw [show Fintype.card (Fin 2 × Bool) = 4 from rfl, nsmul_eq_mul] at hsum
  push_cast at hsum
  have hcost : 0 ≤ ∑ p, faceCost B p := Finset.sum_nonneg fun p _ => g1 p
  have hsl : 0 ≤ ∑ i : Fin 2, |faceSlope B (i, true) - faceSlope B (i, false)| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  have hds : 0 ≤ δ * faceSize B := by nlinarith [sq_nonneg κ]
  obtain ⟨X, hX⟩ : ∃ X, X = ∑ p, faceCost B p := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ∑ i : Fin 2, |faceSlope B (i, true) - faceSlope B (i, false)| :=
    ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = δ * faceSize B := ⟨_, rfl⟩
  have hfin : boxDist B ≤ 528 * (C₁ * X + Y + 156 * κ ^ 2) := by
    rw [hX, hY]
    linarith
  rw [← hX] at hcost
  rw [← hY] at hsl
  rw [← hZ] at hds hk2
  rw [← hX, ← hY, ← hZ]
  nlinarith [mul_nonneg hC₁.le hsl, mul_nonneg hC₁.le hds]

end CubeMarginal
