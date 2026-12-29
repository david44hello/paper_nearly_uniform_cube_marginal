-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.NearSquareGap

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

private def nearSquareSkew_chart (i : Fin 2) (y x : ℝ) : Vec 2 :=
  x • Pi.single i 1 + y • Pi.single (1 - i) 1

private def nearSquareSkew_point (p : Fin 2 × Bool) (z r : ℝ) : Vec 2 :=
  (if p.2 then (1 : ℝ) else -1) • nearSquareSkew_chart p.1 z r

private def nearSquareSkew_sym (B : Set (Vec 2)) : Set (Vec 2) :=
  (1 / 2 : ℝ) • (B - B)

private def nearSquareSkew_slice (i : Fin 2) (B : Set (Vec 2)) (y : ℝ) : Set ℝ :=
  {x | nearSquareSkew_chart i y x ∈ B}

private def nearSquareSkew_width (i : Fin 2) (B : Set (Vec 2)) (y : ℝ) : ℝ :=
  volume.real (nearSquareSkew_slice i B y)

private def nearSquareSkew_err (K δ : ℝ) (B : Set (Vec 2)) (p : Fin 2 × Bool) : ℝ :=
  4096 * K * faceCost B p + δ * lineMean (fun z => |faceGauge B p z|)

private theorem nearSquareSkew_other (i : Fin 2) : 1 - i ≠ i := by
  fin_cases i <;> decide

private theorem nearSquareSkew_cases (i k : Fin 2) : k = i ∨ k = 1 - i := by
  fin_cases i <;> fin_cases k <;> decide

private theorem nearSquareSkew_first (i : Fin 2) (y x : ℝ) :
    nearSquareSkew_chart i y x i = x := by
  simp [nearSquareSkew_chart, Pi.single_apply, nearSquareSkew_other i,
    (nearSquareSkew_other i).symm]

private theorem nearSquareSkew_second (i : Fin 2) (y x : ℝ) :
    nearSquareSkew_chart i y x (1 - i) = y := by
  simp [nearSquareSkew_chart, Pi.single_apply, nearSquareSkew_other i,
    (nearSquareSkew_other i).symm]

private theorem nearSquareSkew_reconstruct (i : Fin 2) (v : Vec 2) :
    nearSquareSkew_chart i (v (1 - i)) (v i) = v := by
  funext k
  rcases nearSquareSkew_cases i k with rfl | rfl
  · exact nearSquareSkew_first _ _ _
  · exact nearSquareSkew_second _ _ _

private theorem nearSquareSkew_pos (i : Fin 2) (z r : ℝ) :
    nearSquareSkew_point (i, true) z r = nearSquareSkew_chart i z r := by
  simp [nearSquareSkew_point]

private theorem nearSquareSkew_neg (i : Fin 2) (z r : ℝ) :
    nearSquareSkew_point (i, false) z r = nearSquareSkew_chart i (-z) (-r) := by
  simp [nearSquareSkew_point, nearSquareSkew_chart, neg_add]

private theorem nearSquareSkew_inside {δ : ℝ} {B : Set (Vec 2)}
    (hd : δ ≤ 1 / 8) (hB : NearSquare δ B) {v : Vec 2}
    (hv : ∀ k, |v k| ≤ 1 - δ) : v ∈ B := by
  have hp : 0 < 1 - δ := by linarith
  apply hB.2.1
  refine ⟨(1 - δ)⁻¹ • v, ?_, smul_inv_smul₀ hp.ne' v⟩
  intro k
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hp),
    inv_mul_eq_div, div_le_iff₀ hp, one_mul]
  exact hv k

private theorem nearSquareSkew_chart_inside {δ : ℝ} {B : Set (Vec 2)}
    (hd : δ ≤ 1 / 8) (hB : NearSquare δ B) (i : Fin 2) {y x : ℝ}
    (hy : |y| ≤ 1 - δ) (hx : |x| ≤ 1 - δ) :
    nearSquareSkew_chart i y x ∈ B := by
  apply nearSquareSkew_inside hd hB
  intro k
  rcases nearSquareSkew_cases i k with rfl | rfl
  · rwa [nearSquareSkew_first]
  · rwa [nearSquareSkew_second]

private theorem nearSquareSkew_outside {δ : ℝ} {B : Set (Vec 2)}
    (hδ : 0 ≤ δ) (hB : NearSquare δ B) {v : Vec 2} (hv : v ∈ B) (k : Fin 2) :
    |v k| ≤ 1 + δ := by
  obtain ⟨u, hu, rfl⟩ := hB.2.2 hv
  change |((1 + δ) • u) k| ≤ 1 + δ
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 + δ)]
  simpa using mul_le_mul_of_nonneg_left (hu k) (by linarith : 0 ≤ 1 + δ)

private theorem nearSquareSkew_point_inside {δ : ℝ} {B : Set (Vec 2)}
    (hd : δ ≤ 1 / 8) (hB : NearSquare δ B) (p : Fin 2 × Bool)
    {z r : ℝ} (hz : |z| ≤ 1 - δ) (hr : |r| ≤ 1 - δ) :
    nearSquareSkew_point p z r ∈ B := by
  rcases p with ⟨i, _ | _⟩
  · rw [nearSquareSkew_neg]
    exact nearSquareSkew_chart_inside hd hB i (by simpa) (by simpa)
  · rw [nearSquareSkew_pos]
    exact nearSquareSkew_chart_inside hd hB i hz hr

private theorem nearSquareSkew_point_outside {δ : ℝ} {B : Set (Vec 2)}
    (hδ : 0 ≤ δ) (hB : NearSquare δ B) (p : Fin 2 × Bool)
    {z r : ℝ} (h : nearSquareSkew_point p z r ∈ B) :
    |r| ≤ 1 + δ := by
  have hh := nearSquareSkew_outside hδ hB h p.1
  rcases p with ⟨i, _ | _⟩
  · simpa [nearSquareSkew_neg, nearSquareSkew_first] using hh
  · simpa [nearSquareSkew_pos, nearSquareSkew_first] using hh

private theorem nearSquareSkew_mix {x y z : ℝ} (hx : x ≤ z) (hy : z ≤ y) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b = 1 ∧ a * x + b * y = z := by
  rcases (hx.trans hy).eq_or_lt with h | h
  · refine ⟨1, 0, by norm_num, by norm_num, by norm_num, ?_⟩
    linarith
  · have hp : 0 < y - x := by linarith
    refine ⟨(y - z) / (y - x), (z - x) / (y - x),
      div_nonneg (by linarith) hp.le, div_nonneg (by linarith) hp.le, ?_, ?_⟩
    · field_simp
      <;> ring
    · field_simp
      <;> ring

private theorem nearSquareSkew_chord {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    {x y z : ℝ} (hxy : x < y) (hx : x ≤ z) (hy : z ≤ y) :
    (y - x) * f z ≤ (y - z) * f x + (z - x) * f y := by
  have hp : 0 < y - x := by linarith
  have he : (y - z) / (y - x) + (z - x) / (y - x) = 1 := by
    field_simp
    <;> ring
  have hz : ((y - z) / (y - x)) • x + ((z - x) / (y - x)) • y = z := by
    simp only [smul_eq_mul]
    field_simp
    <;> ring
  have h := hf.2 (mem_univ x) (mem_univ y)
    (div_nonneg (sub_nonneg.mpr hy) hp.le)
    (div_nonneg (sub_nonneg.mpr hx) hp.le) he
  rw [hz] at h
  simp only [smul_eq_mul] at h
  field_simp at h
  nlinarith

private theorem nearSquareSkew_mean_nonneg (f : ℝ → ℝ) :
    0 ≤ lineMean (fun z => |f z|) := by
  unfold lineMean
  exact div_nonneg (intervalIntegral.integral_nonneg (by norm_num)
    (fun x _ => abs_nonneg (f x))) (by norm_num)

private theorem nearSquareSkew_mean_abs {f : ℝ → ℝ} (hf : Continuous f) :
    |lineMean f| ≤ lineMean (fun z => |f z|) := by
  have h₁ := intervalIntegral.integral_mono_on (μ := volume)
    (a := (-1 : ℝ)) (b := 1)
    (by norm_num) (hf.intervalIntegrable _ _) (hf.abs.intervalIntegrable _ _)
    (fun x _ => le_abs_self (f x))
  have h₂ := intervalIntegral.integral_mono_on (μ := volume)
    (a := (-1 : ℝ)) (b := 1)
    (by norm_num) (hf.neg.intervalIntegrable _ _) (hf.abs.intervalIntegrable _ _)
    (fun x _ => neg_le_abs (f x))
  change (∫ u in (-1 : ℝ)..1, -(f u)) ≤ ∫ u in (-1 : ℝ)..1, |f u| at h₂
  rw [intervalIntegral.integral_neg] at h₂
  unfold lineMean
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem nearSquareSkew_good {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (ha : -1 ≤ a) (hb : b ≤ 1) (hab : b - a = 1 / 16) :
    ∃ x ∈ Icc a b, |f x| ≤ 32 * lineMean (fun z => |f z|) := by
  have hle : a ≤ b := by linarith
  obtain ⟨x, hx, hm⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hle) hf.abs.continuousOn
  refine ⟨x, hx, ?_⟩
  have h₁ : (∫ z in a..b, |f x|) ≤ ∫ z in a..b, |f z| := by
    apply intervalIntegral.integral_mono_on hle
      (continuous_const.intervalIntegrable _ _) (hf.abs.intervalIntegrable _ _)
    intro z hz
    exact hm hz
  have h₂ : (∫ z in a..b, |f z|) ≤ ∫ z in (-1 : ℝ)..1, |f z| := by
    rw [intervalIntegral.integral_of_le hle,
      intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    apply setIntegral_mono_set hf.abs.integrableOn_Icc
    · exact ae_of_all _ (fun z => abs_nonneg (f z))
    · exact Eventually.of_forall (fun z hz => ⟨ha.trans hz.1, hz.2.trans hb⟩)
  rw [intervalIntegral.integral_const, smul_eq_mul, hab] at h₁
  unfold lineMean
  linarith

private theorem nearSquareSkew_convex_bound {f : ℝ → ℝ} (hc : Continuous f)
    (hf : ConvexOn ℝ univ f) {t : ℝ} (ht : |t| ≤ 3 / 4) :
    |f t| ≤ 2048 * lineMean (fun z => |f z|) := by
  let M := 32 * lineMean (fun z => |f z|)
  have hM : 0 ≤ M := mul_nonneg (by norm_num) (nearSquareSkew_mean_nonneg f)
  obtain ⟨x, hx, hfx⟩ := nearSquareSkew_good hc
    (a := -1) (b := -15 / 16) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨y, hy, hfy⟩ := nearSquareSkew_good hc
    (a := -14 / 16) (b := -13 / 16) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨z, hz, hfz⟩ := nearSquareSkew_good hc
    (a := 15 / 16) (b := 1) (by norm_num) (by norm_num) (by norm_num)
  change |f x| ≤ M at hfx
  change |f y| ≤ M at hfy
  change |f z| ≤ M at hfz
  obtain ⟨hx₁, hx₂⟩ := hx
  obtain ⟨hy₁, hy₂⟩ := hy
  obtain ⟨hz₁, hz₂⟩ := hz
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
  have hxt : x < t := by linarith
  have htz : t < z := by linarith
  have hxy : 1 / 16 ≤ y - x := by linarith
  have hyt : y ≤ t := by linarith
  have hupper : f t ≤ M := by
    have h := nearSquareSkew_chord hf (hxt.trans htz) hxt.le htz.le
    have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hfx).2 (sub_nonneg.mpr htz.le)
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hfz).2 (sub_nonneg.mpr hxt.le)
    apply le_of_mul_le_mul_left _ (sub_pos.mpr (hxt.trans htz))
    nlinarith
  have hlower : -(64 * M) ≤ f t := by
    have h := nearSquareSkew_chord hf hxt (by linarith : x ≤ y) hyt
    have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hfy).1 (sub_nonneg.mpr hxt.le)
    have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hfx).2 (sub_nonneg.mpr hyt)
    have h₃ := mul_le_mul_of_nonneg_right (show t - x ≤ 2 by linarith) hM
    have h₄ := mul_le_mul_of_nonneg_right (show t - y ≤ 2 by linarith) hM
    have h₅ : -(4 * M) ≤ (y - x) * f t := by nlinarith
    have h₆ := mul_le_mul_of_nonneg_right hxy hM
    apply le_of_mul_le_mul_left _ (show 0 < y - x by linarith)
    nlinarith
  have he : 2048 * lineMean (fun z => |f z|) = 64 * M := by
    unfold M
    ring
  rw [he]
  exact abs_le.mpr ⟨hlower, by linarith⟩

private theorem nearSquareSkew_gauge_nonempty {δ : ℝ} {B : Set (Vec 2)}
    (hd : δ ≤ 1 / 8) (hB : NearSquare δ B) (v : Vec 2) :
    {r : ℝ | 0 < r ∧ v ∈ r • B}.Nonempty := by
  let r := (‖v‖ + 1) / (1 - δ)
  have hp : 0 < 1 - δ := by linarith
  have hr : 0 < r := div_pos (by positivity) hp
  refine ⟨r, hr, r⁻¹ • v, ?_, smul_inv_smul₀ hr.ne' v⟩
  apply nearSquareSkew_inside hd hB
  intro k
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hr),
    inv_mul_eq_div, div_le_iff₀ hr]
  have hk : |v k| ≤ ‖v‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm v k
  have he : (1 - δ) * r = ‖v‖ + 1 := by
    unfold r
    field_simp
  linarith

private theorem nearSquareSkew_gauge_convex {δ : ℝ} {B : Set (Vec 2)}
    (hd : δ ≤ 1 / 8) (hB : NearSquare δ B) :
    ConvexOn ℝ univ (gauge B) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  simp only [smul_eq_mul]
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨r, ⟨hr, u, hu, heu⟩, hr'⟩ :=
    exists_lt_of_csInf_lt (nearSquareSkew_gauge_nonempty hd hB x)
      (show sInf {r : ℝ | 0 < r ∧ x ∈ r • B} < gauge B x + ε from
        lt_add_of_pos_right _ hε)
  obtain ⟨s, ⟨hs, v, hv, hev⟩, hs'⟩ :=
    exists_lt_of_csInf_lt (nearSquareSkew_gauge_nonempty hd hB y)
      (show sInf {s : ℝ | 0 < s ∧ y ∈ s • B} < gauge B y + ε from
        lt_add_of_pos_right _ hε)
  let t := a * r + b * s
  have ht : 0 < t := by
    unfold t
    rcases ha.eq_or_lt with ha' | ha'
    · have hb' : 0 < b := by linarith
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha hr.le) (mul_pos hb' hs)
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hr) (mul_nonneg hb hs.le)
  have hsum : a * r / t + b * s / t = 1 := by
    rw [← add_div]
    exact div_self ht.ne'
  have hw := hB.1.convex hu hv (div_nonneg (mul_nonneg ha hr.le) ht.le)
    (div_nonneg (mul_nonneg hb hs.le) ht.le) hsum
  have hmem : a • x + b • y ∈ t • B := by
    refine ⟨_, hw, ?_⟩
    change t • ((a * r / t) • u + (b * s / t) • v) = a • x + b • y
    change r • u = x at heu
    change s • v = y at hev
    rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ ht.ne',
      mul_div_cancel₀ _ ht.ne', mul_smul, mul_smul, heu, hev]
  have hle : gauge B (a • x + b • y) ≤ t := by
    apply csInf_le
    · exact ⟨0, fun r h => h.1.le⟩
    · exact ⟨ht, hmem⟩
  have h₁ := mul_le_mul_of_nonneg_left hr'.le ha
  have h₂ := mul_le_mul_of_nonneg_left hs'.le hb
  have h₃ : (a + b) * ε = ε := by rw [hab, one_mul]
  unfold t at hle
  nlinarith

private theorem nearSquareSkew_face_regular {δ : ℝ} {B : Set (Vec 2)}
    (hd : δ ≤ 1 / 8) (hB : NearSquare δ B) (p : Fin 2 × Bool) :
    Continuous (faceGauge B p) ∧ ConvexOn ℝ univ (faceGauge B p) := by
  have hg := nearSquareSkew_gauge_convex hd hB
  have hc : ConvexOn ℝ univ (faceGauge B p) := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    let q := fun z : ℝ => nearSquareSkew_point p z 1
    have he : q (a • x + b • y) = a • q x + b • q y := by
      have hlin (u v : Vec 2) (s : ℝ) :
          s • (u + (a * x + b * y) • v) =
            a • (s • (u + x • v)) + b • (s • (u + y • v)) := by
        calc
          _ = s • ((a + b) • u + (a * x + b * y) • v) := by
            rw [hab, one_smul]
          _ = _ := by module
      unfold q nearSquareSkew_point nearSquareSkew_chart
      simp only [smul_eq_mul, one_smul]
      exact hlin _ _ _
    have h := hg.2 (mem_univ (q x)) (mem_univ (q y)) ha hb hab
    rw [← he] at h
    have hf : ∀ z, faceGauge B p z = gauge B (q z) - 1 := by
      intro z
      simp [q, faceGauge, nearSquareSkew_point, nearSquareSkew_chart]
    rw [hf, hf, hf]
    simp only [smul_eq_mul] at h ⊢
    nlinarith
  refine ⟨?_, hc⟩
  simpa only [interior_univ, continuousOn_univ] using hc.continuousOn_interior

private theorem nearSquareSkew_residual {δ K : ℝ} {B : Set (Vec 2)}
    (hd : δ ≤ 1 / 8) (hB : NearSquare δ B) (p : Fin 2 × Bool)
    (hK : lineMean (fun z => |faceGauge B p z - lineMean (faceGauge B p) -
      faceSlope B p * z|) ≤ K * faceCost B p)
    {t : ℝ} (ht : |t| ≤ 3 / 4) :
    |faceGauge B p t - lineMean (faceGauge B p) - faceSlope B p * t| ≤
      2048 * K * faceCost B p := by
  obtain ⟨hcont, hcv⟩ := nearSquareSkew_face_regular hd hB p
  let f := fun z => faceGauge B p z - lineMean (faceGauge B p) - faceSlope B p * z
  have hc : Continuous f := by
    unfold f
    fun_prop
  have hf : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    have h := hcv.2 hx hy ha hb hab
    unfold f
    simp only [smul_eq_mul] at h ⊢
    have he : (a + b) * lineMean (faceGauge B p) = lineMean (faceGauge B p) := by
      rw [hab, one_mul]
    nlinarith
  have h := nearSquareSkew_convex_bound hc hf ht
  unfold f at h
  linarith

private theorem nearSquareSkew_ray {δ : ℝ} {B : Set (Vec 2)}
    (hd : δ ≤ 1 / 8) (hB : NearSquare δ B) (p : Fin 2 × Bool)
    {z r : ℝ} (hr : 0 < r) (hm : nearSquareSkew_point p z r ∈ B)
    (hmax : ∀ x, nearSquareSkew_point p z x ∈ B → x ≤ r) :
    r * (1 + faceGauge B p (z / r)) = 1 := by
  let q := nearSquareSkew_point p (z / r) 1
  have he : r • q = nearSquareSkew_point p z r := by
    unfold q nearSquareSkew_point nearSquareSkew_chart
    rw [smul_comm r, smul_add, smul_smul, smul_smul, mul_one,
      mul_div_cancel₀ _ hr.ne']
  have hm' : q ∈ r⁻¹ • B := by
    refine ⟨_, hm, ?_⟩
    change r⁻¹ • nearSquareSkew_point p z r = q
    rw [← he, inv_smul_smul₀ hr.ne']
  have hg : gauge B q = r⁻¹ := by
    change sInf {a : ℝ | 0 < a ∧ q ∈ a • B} = r⁻¹
    apply le_antisymm
    · exact csInf_le ⟨0, fun a ha => ha.1.le⟩ ⟨inv_pos.mpr hr, hm'⟩
    · refine le_csInf ?_ ?_
      · exact ⟨r⁻¹, inv_pos.mpr hr, hm'⟩
      rintro a ⟨ha, v, hv, hev⟩
      change a • v = q at hev
      rw [inv_le_iff_one_le_mul₀ hr, mul_comm a r]
      by_contra! hlt
      have hp : 0 < 1 - δ := by linarith
      have hbase := nearSquareSkew_point_inside hd hB p
        (z := 0) (r := 1 - δ) (by rw [abs_zero]; exact hp.le)
        (by rw [abs_of_pos hp])
      have hmix := hB.1.convex hv hbase (mul_pos hr ha).le
        (sub_nonneg.mpr hlt.le) (by ring)
      rw [mul_smul, hev, he] at hmix
      have hident : nearSquareSkew_point p z r +
          (1 - r * a) • nearSquareSkew_point p 0 (1 - δ) =
          nearSquareSkew_point p z (r + (1 - r * a) * (1 - δ)) := by
        unfold nearSquareSkew_point nearSquareSkew_chart
        module
      rw [hident] at hmix
      have hh := hmax _ hmix
      have hpos := mul_pos (sub_pos.mpr hlt) hp
      linarith
  have hf : faceGauge B p (z / r) = gauge B q - 1 := by
    simp [q, faceGauge, nearSquareSkew_point, nearSquareSkew_chart]
  rw [hf, hg, add_sub_cancel, mul_inv_cancel₀ hr.ne']

private theorem nearSquareSkew_edge {δ K : ℝ} {B : Set (Vec 2)}
    (hδ : 0 ≤ δ) (hd : δ ≤ 1 / 8) (hB : NearSquare δ B)
    (p : Fin 2 × Bool)
    (hK : lineMean (fun z => |faceGauge B p z - lineMean (faceGauge B p) -
      faceSlope B p * z|) ≤ K * faceCost B p)
    {z : ℝ} (hz : |z| ≤ 1 / 2) :
    ∃ r : ℝ, nearSquareSkew_point p z r ∈ B ∧
      (∀ x, nearSquareSkew_point p z x ∈ B → x ≤ r) ∧
      |r - (1 - lineMean (faceGauge B p) - faceSlope B p * z)| ≤
        nearSquareSkew_err K δ B p := by
  let A := {r : ℝ | nearSquareSkew_point p z r ∈ B}
  have hn : 1 - δ ∈ A := by
    apply nearSquareSkew_point_inside hd hB
    · linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ 1 - δ)]
  have hc : IsCompact A := by
    apply (isCompact_Icc (a := -(1 + δ)) (b := 1 + δ)).of_isClosed_subset
    · exact hB.1.compact.isClosed.preimage
        (show Continuous (fun r => nearSquareSkew_point p z r) by
          unfold nearSquareSkew_point nearSquareSkew_chart
          fun_prop)
    · intro r hr
      exact abs_le.mp (nearSquareSkew_point_outside hδ hB p hr)
  obtain ⟨r, hr, hmax⟩ := hc.exists_isMaxOn ⟨_, hn⟩ continuous_id.continuousOn
  have hl : 1 - δ ≤ r := hmax hn
  have hu : r ≤ 1 + δ :=
    (abs_le.mp (nearSquareSkew_point_outside hδ hB p hr)).2
  have hp : 0 < r := by linarith
  have hm : ∀ x, nearSquareSkew_point p z x ∈ B → x ≤ r := fun _ h => hmax h
  refine ⟨r, hr, hm, ?_⟩
  have ht : |z / r| ≤ 3 / 4 := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
    linarith
  have hres := nearSquareSkew_residual hd hB p hK ht
  have he := nearSquareSkew_ray hd hB p hp hr hm
  have hα := nearSquareSkew_mean_abs (nearSquareSkew_face_regular hd hB p).1
  have h₁ : |r - 1| ≤ δ := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ := mul_le_mul h₁ hα (abs_nonneg _) hδ
  have h₃ := mul_le_mul (show |r| ≤ 2 by rw [abs_of_pos hp]; linarith)
    hres (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
  have hid :
      r - (1 - lineMean (faceGauge B p) - faceSlope B p * z) =
        -((r - 1) * lineMean (faceGauge B p)) -
          r * (faceGauge B p (z / r) - lineMean (faceGauge B p) -
            faceSlope B p * (z / r)) := by
    have hz' : r * (z / r) = z := mul_div_cancel₀ _ hp.ne'
    have hz'' : faceSlope B p * (r * (z / r)) = faceSlope B p * z :=
      congrArg (fun u : ℝ => faceSlope B p * u) hz'
    linarith only [he, hz'']
  rw [hid]
  calc
    _ ≤ |(-((r - 1) * lineMean (faceGauge B p)))| +
        |r * (faceGauge B p (z / r) - lineMean (faceGauge B p) -
          faceSlope B p * (z / r))| := abs_sub _ _
    _ ≤ nearSquareSkew_err K δ B p := by
      rw [abs_neg, abs_mul, abs_mul]
      unfold nearSquareSkew_err
      linarith

private theorem nearSquareSkew_sym_compact {B : Set (Vec 2)} (hB : IsCompact B) :
    IsCompact (nearSquareSkew_sym B) := by
  have he : B - B = (fun z : Vec 2 × Vec 2 => z.1 - z.2) '' (B ×ˢ B) := by
    ext z
    constructor
    · rintro ⟨x, hx, y, hy, rfl⟩
      exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      exact ⟨x, hx, y, hy, rfl⟩
  have hc : IsCompact (B - B) := by
    rw [he]
    exact (hB.prod hB).image (continuous_fst.sub continuous_snd)
  exact hc.image
    (show Continuous (fun x : Vec 2 => (1 / 2 : ℝ) • x) by fun_prop)

private theorem nearSquareSkew_sym_convex {B : Set (Vec 2)} (hB : Convex ℝ B) :
    Convex ℝ (nearSquareSkew_sym B) := by
  rintro _ ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
    _ ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩ a b ha hb hab
  refine ⟨_, ⟨_, hB hx hu ha hb hab, _, hB hy hv ha hb hab, rfl⟩, ?_⟩
  module

private theorem nearSquareSkew_sym_mem {B : Set (Vec 2)} (i : Fin 2)
    {c t w x y : ℝ}
    (hx : nearSquareSkew_chart i (c + t + w) x ∈ B)
    (hy : nearSquareSkew_chart i (c - t + w) y ∈ B) :
    nearSquareSkew_chart i t ((x - y) / 2) ∈ nearSquareSkew_sym B := by
  refine ⟨_, ⟨_, hx, _, hy, rfl⟩, ?_⟩
  unfold nearSquareSkew_chart
  module

private theorem nearSquareSkew_slice_compact {B : Set (Vec 2)}
    (hB : IsCompact B) (i : Fin 2) (y : ℝ) :
    IsCompact (nearSquareSkew_slice i B y) := by
  have he : nearSquareSkew_slice i B y =
      (fun v : Vec 2 => v i) '' (B ∩ {v : Vec 2 | v (1 - i) = y}) := by
    ext x
    constructor
    · intro hx
      exact ⟨nearSquareSkew_chart i y x, ⟨hx, nearSquareSkew_second i y x⟩,
        nearSquareSkew_first i y x⟩
    · rintro ⟨v, ⟨hv, hvy⟩, rfl⟩
      change v (1 - i) = y at hvy
      change nearSquareSkew_chart i y (v i) ∈ B
      rw [← hvy, nearSquareSkew_reconstruct]
      exact hv
  rw [he]
  exact (hB.inter_right (isClosed_eq (continuous_apply _) continuous_const)).image
    (continuous_apply _)

private theorem nearSquareSkew_width_nonneg (i : Fin 2) (B : Set (Vec 2)) (y : ℝ) :
    0 ≤ nearSquareSkew_width i B y := by
  exact ENNReal.toReal_nonneg

private theorem nearSquareSkew_interval_volume {a b : ℝ} (hab : a ≤ b) :
    volume.real (Icc a b) = b - a := by
  rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

private theorem nearSquareSkew_width_lower {B : Set (Vec 2)}
    (hc : IsCompact B) (hv : Convex ℝ B) (i : Fin 2)
    {t a b : ℝ} (ha : nearSquareSkew_chart i t a ∈ B)
    (hb : nearSquareSkew_chart i t b ∈ B) :
    b - a ≤ nearSquareSkew_width i B t := by
  by_cases hab : a ≤ b
  · have hsub : Icc a b ⊆ nearSquareSkew_slice i B t := by
      intro z hz
      obtain ⟨u, v, hu, h₁, h₂, h₃⟩ := nearSquareSkew_mix hz.1 hz.2
      have h := hv ha hb hu h₁ h₂
      have he : u • nearSquareSkew_chart i t a + v • nearSquareSkew_chart i t b =
          nearSquareSkew_chart i t z := by
        rw [← h₃]
        unfold nearSquareSkew_chart
        have ht : u * t + v * t = t := by rw [← add_mul, h₂, one_mul]
        rw [show u • (a • (Pi.single i (1 : ℝ) : Vec 2) +
            t • Pi.single (1 - i) 1) +
            v • (b • Pi.single i 1 + t • Pi.single (1 - i) 1) =
            (u * a + v * b) • Pi.single i 1 +
              (u * t + v * t) • Pi.single (1 - i) 1 by module, ht]
      rw [he] at h
      exact h
    rw [← nearSquareSkew_interval_volume hab]
    exact measureReal_mono hsub (nearSquareSkew_slice_compact hc i t).measure_lt_top.ne
  · exact (sub_nonpos.mpr (le_of_not_ge hab)).trans
      (nearSquareSkew_width_nonneg i B t)

private theorem nearSquareSkew_ends {B : Set (Vec 2)}
    (hc : IsCompact B) (i : Fin 2) {t : ℝ}
    (hn : (nearSquareSkew_slice i B t).Nonempty) :
    ∃ l u : ℝ, nearSquareSkew_chart i t l ∈ B ∧
      nearSquareSkew_chart i t u ∈ B ∧ nearSquareSkew_width i B t ≤ u - l := by
  have h := nearSquareSkew_slice_compact hc i t
  obtain ⟨l, hl, hmin⟩ := h.exists_isMinOn hn continuous_id.continuousOn
  obtain ⟨u, hu, hmax⟩ := h.exists_isMaxOn hn continuous_id.continuousOn
  have hlu : l ≤ u := hmin hu
  refine ⟨l, u, hl, hu, ?_⟩
  rw [← nearSquareSkew_interval_volume hlu]
  exact measureReal_mono (show nearSquareSkew_slice i B t ⊆ Icc l u from
    fun _ hx => ⟨hmin hx, hmax hx⟩) isCompact_Icc.measure_lt_top.ne

private theorem nearSquareSkew_center {δ : ℝ} {B : Set (Vec 2)}
    (hδ : 0 ≤ δ) (hd : δ ≤ 1 / 8) (hB : NearSquare δ B) (i : Fin 2) :
    ∃ c : ℝ, |c| ≤ δ ∧ ∀ t : ℝ,
      (nearSquareSkew_slice i B (c + t)).Nonempty ↔
        (nearSquareSkew_slice i B (c - t)).Nonempty := by
  let j := 1 - i
  have hp : 0 ≤ 1 - δ := by linarith
  have h₁ := nearSquareSkew_chart_inside hd hB i
    (y := -(1 - δ)) (x := 0) (by rw [abs_neg, abs_of_nonneg hp])
    (by rw [abs_zero]; exact hp)
  have h₂ := nearSquareSkew_chart_inside hd hB i
    (y := 1 - δ) (x := 0) (by rw [abs_of_nonneg hp])
    (by rw [abs_zero]; exact hp)
  have hn : B.Nonempty := ⟨_, h₁⟩
  obtain ⟨l, hl, hmin⟩ := hB.1.compact.exists_isMinOn hn
    (continuous_apply j).continuousOn
  obtain ⟨u, hu, hmax⟩ := hB.1.compact.exists_isMaxOn hn
    (continuous_apply j).continuousOn
  have hlo : -(1 + δ) ≤ l j := (abs_le.mp (nearSquareSkew_outside hδ hB hl j)).1
  have hup : u j ≤ 1 + δ := (abs_le.mp (nearSquareSkew_outside hδ hB hu j)).2
  have hl' : l j ≤ -(1 - δ) := by
    have h : l j ≤ nearSquareSkew_chart i (-(1 - δ)) 0 (1 - i) := hmin h₁
    rwa [nearSquareSkew_second] at h
  have hu' : 1 - δ ≤ u j := by
    have h : nearSquareSkew_chart i (1 - δ) 0 (1 - i) ≤ u j := hmax h₂
    rwa [nearSquareSkew_second] at h
  have he : ∀ y : ℝ, (nearSquareSkew_slice i B y).Nonempty ↔
      l j ≤ y ∧ y ≤ u j := by
    intro y
    constructor
    · rintro ⟨x, hx⟩
      have h₃ : l j ≤ nearSquareSkew_chart i y x (1 - i) := hmin hx
      have h₄ : nearSquareSkew_chart i y x (1 - i) ≤ u j := hmax hx
      rw [nearSquareSkew_second] at h₃ h₄
      exact ⟨h₃, h₄⟩
    · rintro ⟨hy₁, hy₂⟩
      obtain ⟨a, b, ha, hb, hab, hy⟩ := nearSquareSkew_mix hy₁ hy₂
      let v := a • l + b • u
      have hv : v ∈ B := hB.1.convex hl hu ha hb hab
      have hvy : v (1 - i) = y := hy
      refine ⟨v i, ?_⟩
      change nearSquareSkew_chart i y (v i) ∈ B
      rw [← hvy, nearSquareSkew_reconstruct]
      exact hv
  refine ⟨(l j + u j) / 2, abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
  intro t
  rw [he, he]
  constructor <;> rintro ⟨h₃, h₄⟩ <;> constructor <;> linarith

private def nearSquareSkew_excess (i : Fin 2) (B : Set (Vec 2)) (c t : ℝ) : ℝ :=
  nearSquareSkew_width i (nearSquareSkew_sym B) t -
    (nearSquareSkew_width i B (c + t) + nearSquareSkew_width i B (c - t)) / 2

private theorem nearSquareSkew_compare {B : Set (Vec 2)} (hB : ConvexBody B)
    (i : Fin 2) {c t : ℝ}
    (h₁ : (nearSquareSkew_slice i B (c + t)).Nonempty)
    (h₂ : (nearSquareSkew_slice i B (c - t)).Nonempty) :
    ∃ u v : ℝ, nearSquareSkew_chart i (c + t) u ∈ B ∧
      nearSquareSkew_chart i (c - t) v ∈ B ∧
      ∀ w x y : ℝ, nearSquareSkew_chart i (c + t + w) x ∈ B →
        nearSquareSkew_chart i (c - t + w) y ∈ B →
        (x - y - (u - v)) / 2 ≤ nearSquareSkew_excess i B c t := by
  obtain ⟨l, u, hl, hu, ha⟩ := nearSquareSkew_ends hB.compact i h₁
  obtain ⟨v, r, hv, hr, hb⟩ := nearSquareSkew_ends hB.compact i h₂
  refine ⟨u, v, hu, hv, ?_⟩
  intro w x y hx hy
  have hleft := nearSquareSkew_sym_mem (B := B) i (c := c) (t := t) (w := 0)
    (x := l) (y := r) (by simpa using hl) (by simpa using hr)
  have hright := nearSquareSkew_sym_mem i hx hy
  have h := nearSquareSkew_width_lower (nearSquareSkew_sym_compact hB.compact)
    (nearSquareSkew_sym_convex hB.convex) i hleft hright
  unfold nearSquareSkew_excess
  linarith

private theorem nearSquareSkew_excess_nonneg {B : Set (Vec 2)} (hB : ConvexBody B)
    (i : Fin 2) {c t : ℝ}
    (hc : (nearSquareSkew_slice i B (c + t)).Nonempty ↔
      (nearSquareSkew_slice i B (c - t)).Nonempty) :
    0 ≤ nearSquareSkew_excess i B c t := by
  by_cases h : (nearSquareSkew_slice i B (c + t)).Nonempty
  · obtain ⟨u, v, hu, hv, hm⟩ := nearSquareSkew_compare hB i h (hc.mp h)
    have hh := hm 0 u v (by simpa using hu) (by simpa using hv)
    simpa using hh
  · have h' := mt hc.mpr h
    have he₁ := Set.not_nonempty_iff_eq_empty.mp h
    have he₂ := Set.not_nonempty_iff_eq_empty.mp h'
    have hn := nearSquareSkew_width_nonneg i (nearSquareSkew_sym B) t
    unfold nearSquareSkew_excess nearSquareSkew_width
    simp only [he₁, he₂, measureReal_empty, add_zero, zero_div, sub_zero]
    exact hn

private theorem nearSquareSkew_choice (a b : ℝ) :
    ∃ w : ℝ, |w| ≤ 1 / 4 ∧ -(a - b) * w = |a - b| / 4 := by
  rcases le_total 0 (a - b) with h | h
  · refine ⟨-(1 / 4), by norm_num, ?_⟩
    rw [abs_of_nonneg h]
    ring
  · refine ⟨1 / 4, by norm_num, ?_⟩
    rw [abs_of_nonpos h]
    ring

private theorem nearSquareSkew_gain {δ K : ℝ} {B : Set (Vec 2)}
    (hδ : 0 ≤ δ) (hd : δ ≤ 1 / 8) (hB : NearSquare δ B)
    (hK : ∀ p, lineMean (fun z => |faceGauge B p z - lineMean (faceGauge B p) -
      faceSlope B p * z|) ≤ K * faceCost B p)
    (i : Fin 2) {c t : ℝ} (hc : |c| ≤ δ) (ht : |t| ≤ 1 / 8) :
    |faceSlope B (i, true) - faceSlope B (i, false)| / 8 -
      (nearSquareSkew_err K δ B (i, true) + nearSquareSkew_err K δ B (i, false)) ≤
        nearSquareSkew_excess i B c t := by
  obtain ⟨w, hw, hsign⟩ := nearSquareSkew_choice
    (faceSlope B (i, true)) (faceSlope B (i, false))
  have hc' := abs_le.mp hc
  have ht' := abs_le.mp ht
  have hw' := abs_le.mp hw
  have h₁ : |c + t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₂ : |t - c| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₃ : |c + t + w| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h₄ : |t - c - w| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨a, ha, hma, hea⟩ :=
    nearSquareSkew_edge hδ hd hB (i, true) (hK _) h₁
  obtain ⟨b, hb, hmb, heb⟩ :=
    nearSquareSkew_edge hδ hd hB (i, false) (hK _) h₂
  obtain ⟨x, hx, _, hex⟩ :=
    nearSquareSkew_edge hδ hd hB (i, true) (hK _) h₃
  obtain ⟨y, hy, _, hey⟩ :=
    nearSquareSkew_edge hδ hd hB (i, false) (hK _) h₄
  rw [nearSquareSkew_pos] at ha hx
  rw [nearSquareSkew_neg, show -(t - c) = c - t by ring] at hb
  rw [nearSquareSkew_neg, show -(t - c - w) = c - t + w by ring] at hy
  obtain ⟨u, v, hu, hv, hcmp⟩ := nearSquareSkew_compare hB.1 i
    (c := c) (t := t) ⟨a, ha⟩ ⟨-b, hb⟩
  have hua := hma u (by rwa [nearSquareSkew_pos])
  have hvb := hmb (-v) (by
    rw [nearSquareSkew_neg, neg_neg, show -(t - c) = c - t by ring]
    exact hv)
  have hg := hcmp w x (-y) hx hy
  have h₅ := (abs_le.mp hea).2
  have h₆ := (abs_le.mp heb).2
  have h₇ := (abs_le.mp hex).1
  have h₈ := (abs_le.mp hey).1
  linarith only [h₅, h₆, h₇, h₈, hua, hvb, hg, hsign]

private theorem nearSquareSkew_prod (g : Vec 2 → ℝ) (hg : Integrable g) :
    Integrable (fun z : ℝ × ℝ => g ![z.1, z.2]) ∧
      (∫ z : ℝ × ℝ, g ![z.1, z.2]) = ∫ v, g v := by
  let e := @MeasurableEquiv.finTwoArrow ℝ inferInstance
  have hp : MeasurePreserving e.symm volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm e
  have he : (fun z : ℝ × ℝ => g ![z.1, z.2]) =
      fun z => g (e.symm z) := by
    funext z
    apply congrArg g
    apply e.injective
    rw [e.apply_symm_apply]
    rfl
  have hg' : Integrable g (Measure.map e.symm volume) := by
    rw [hp.map_eq]
    exact hg
  rw [he]
  constructor
  · exact (integrable_map_measure hg'.aestronglyMeasurable
      hp.measurable.aemeasurable).mp hg'
  · rw [← integral_map hp.measurable.aemeasurable hg'.aestronglyMeasurable,
      hp.map_eq]

private theorem nearSquareSkew_width_integral {B : Set (Vec 2)}
    (hB : IsCompact B) (i : Fin 2) :
    Integrable (nearSquareSkew_width i B) ∧
      (∫ t, nearSquareSkew_width i B t) = volume.real B := by
  let g := B.indicator (fun _ => (1 : ℝ))
  have hg : Integrable g := by
    unfold g
    rw [integrable_indicator_iff hB.measurableSet]
    exact integrableOn_const hB.measure_lt_top.ne
  obtain ⟨hi, he⟩ := nearSquareSkew_prod g hg
  have hvol : (∫ v, g v) = volume.real B := by
    unfold g
    rw [integral_indicator hB.measurableSet, setIntegral_const, smul_eq_mul, mul_one]
  have hw : ∀ y, nearSquareSkew_width i B y =
      ∫ x, g (nearSquareSkew_chart i y x) := by
    intro y
    have hfun : (fun x => g (nearSquareSkew_chart i y x)) =
        (nearSquareSkew_slice i B y).indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases hx : nearSquareSkew_chart i y x ∈ B
      · have hx' : x ∈ nearSquareSkew_slice i B y := hx
        unfold g
        rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
      · have hx' : x ∉ nearSquareSkew_slice i B y := hx
        unfold g
        rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']
    rw [hfun, integral_indicator (nearSquareSkew_slice_compact hB i y).measurableSet,
      setIntegral_const, smul_eq_mul, mul_one]
    rfl
  rw [hvol] at he
  have hwe : nearSquareSkew_width i B =
      fun y => ∫ x, g (nearSquareSkew_chart i y x) := funext hw
  rw [hwe]
  have hi' : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  rcases hi' with rfl | rfl
  · have hchart : ∀ y x : ℝ, nearSquareSkew_chart 0 y x = ![x, y] := by
      intro y x
      funext k
      fin_cases k <;> simp [nearSquareSkew_chart, Pi.single_apply]
    simp only [hchart]
    constructor
    · exact hi.integral_prod_right
    · rw [← he]
      exact (integral_prod_symm _ hi).symm
  · have hchart : ∀ y x : ℝ, nearSquareSkew_chart 1 y x = ![y, x] := by
      intro y x
      funext k
      fin_cases k <;> simp [nearSquareSkew_chart, Pi.single_apply]
    simp only [hchart]
    constructor
    · exact hi.integral_prod_left
    · rw [← he]
      exact (integral_prod _ hi).symm

private theorem nearSquareSkew_integrated {δ K : ℝ} {B : Set (Vec 2)}
    (hδ : 0 ≤ δ) (hd : δ ≤ 1 / 8) (hB : NearSquare δ B)
    (hK : ∀ p, lineMean (fun z => |faceGauge B p z - lineMean (faceGauge B p) -
      faceSlope B p * z|) ≤ K * faceCost B p)
    (i : Fin 2) :
    |faceSlope B (i, true) - faceSlope B (i, false)| / 32 -
      (nearSquareSkew_err K δ B (i, true) + nearSquareSkew_err K δ B (i, false)) / 4 ≤
        volume.real (nearSquareSkew_sym B) - volume.real B := by
  obtain ⟨c, hc, hcen⟩ := nearSquareSkew_center hδ hd hB i
  obtain ⟨hi, he⟩ := nearSquareSkew_width_integral hB.1.compact i
  obtain ⟨hiS, heS⟩ := nearSquareSkew_width_integral
    (nearSquareSkew_sym_compact hB.1.compact) i
  let A := Icc (-(1 / 8 : ℝ)) (1 / 8)
  let d := |faceSlope B (i, true) - faceSlope B (i, false)| / 8 -
    (nearSquareSkew_err K δ B (i, true) + nearSquareSkew_err K δ B (i, false))
  have hp : (∫ t, nearSquareSkew_width i B (c + t)) = volume.real B := by
    rw [integral_add_left_eq_self, he]
  have hm : (∫ t, nearSquareSkew_width i B (c - t)) = volume.real B := by
    rw [integral_sub_left_eq_self, he]
  have hpos : 0 < volume.real B := by
    have h₀ : 0 < volume B :=
      lt_of_lt_of_le (isOpen_interior.measure_pos volume hB.1.interior_nonempty)
        (measure_mono interior_subset)
    exact ENNReal.toReal_pos h₀.ne' hB.1.compact.measure_lt_top.ne
  have ip : Integrable (fun t => nearSquareSkew_width i B (c + t)) := by
    by_contra hn
    rw [integral_undef hn] at hp
    exact hpos.ne hp
  have im : Integrable (fun t => nearSquareSkew_width i B (c - t)) := by
    by_contra hn
    rw [integral_undef hn] at hm
    exact hpos.ne hm
  have iavg : Integrable (fun t =>
      (nearSquareSkew_width i B (c + t) + nearSquareSkew_width i B (c - t)) / 2) :=
    (ip.add im).div_const 2
  have ie : Integrable (nearSquareSkew_excess i B c) := hiS.sub iavg
  have ia : Integrable (A.indicator (fun _ => d)) := by
    rw [integrable_indicator_iff (show MeasurableSet A from measurableSet_Icc)]
    exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  have hle : ∀ t, A.indicator (fun _ => d) t ≤ nearSquareSkew_excess i B c t := by
    intro t
    by_cases ht : t ∈ A
    · rw [Set.indicator_of_mem ht]
      exact nearSquareSkew_gain hδ hd hB hK i hc (abs_le.mpr ht)
    · rw [Set.indicator_of_notMem ht]
      exact nearSquareSkew_excess_nonneg hB.1 i (hcen t)
  have h := integral_mono ia ie hle
  have hA : volume.real A = 1 / 4 := by
    unfold A
    rw [nearSquareSkew_interval_volume (by norm_num)]
    norm_num
  rw [integral_indicator (show MeasurableSet A from measurableSet_Icc),
    setIntegral_const, smul_eq_mul, hA] at h
  unfold nearSquareSkew_excess at h
  rw [integral_sub hiS iavg, integral_div,
    integral_add ip im, hp, hm, heS] at h
  unfold d at h
  linarith

private theorem nearSquareSkew_volume_bounds {δ : ℝ} {B : Set (Vec 2)}
    (hδ : 0 ≤ δ) (hd : δ ≤ 1 / 8) (hB : NearSquare δ B) :
    1 ≤ volume.real B ∧ volume.real B ≤ 16 := by
  let i : Fin 2 := 0
  obtain ⟨hi, he⟩ := nearSquareSkew_width_integral hB.1.compact i
  have hsmall : ∀ t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      1 ≤ nearSquareSkew_width i B t := by
    intro t ht
    have ht' : |t| ≤ 1 - δ := (abs_le.mpr ht).trans (by linarith)
    have h₁ := nearSquareSkew_chart_inside hd hB i ht'
      (x := -(1 / 2)) (by
        rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith)
    have h₂ := nearSquareSkew_chart_inside hd hB i ht'
      (x := 1 / 2) (by
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
        linarith)
    have h := nearSquareSkew_width_lower hB.1.compact hB.1.convex i h₁ h₂
    linarith
  have hlarge : ∀ t, nearSquareSkew_width i B t ≤
      (Icc (-2 : ℝ) 2).indicator (fun _ => (4 : ℝ)) t := by
    intro t
    by_cases ht : t ∈ Icc (-2 : ℝ) 2
    · rw [Set.indicator_of_mem ht]
      have hsub : nearSquareSkew_slice i B t ⊆ Icc (-2 : ℝ) 2 := by
        intro x hx
        have hh := nearSquareSkew_outside hδ hB
          (show nearSquareSkew_chart i t x ∈ B from hx) i
        rw [nearSquareSkew_first] at hh
        exact abs_le.mp (hh.trans (by linarith))
      have hh := measureReal_mono (μ := volume) hsub isCompact_Icc.measure_lt_top.ne
      rw [nearSquareSkew_interval_volume (by norm_num)] at hh
      unfold nearSquareSkew_width
      linarith
    · rw [Set.indicator_of_notMem ht]
      have hemp : nearSquareSkew_slice i B t = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hh := nearSquareSkew_outside hδ hB
          (show nearSquareSkew_chart i t x ∈ B from hx) (1 - i)
        rw [nearSquareSkew_second] at hh
        exact ht (abs_le.mp (hh.trans (by linarith)))
      simp [nearSquareSkew_width, hemp]
  constructor
  · have ia : Integrable ((Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator
        (fun _ => (1 : ℝ))) := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const isCompact_Icc.measure_lt_top.ne
    have h := integral_mono ia hi (fun t => by
      by_cases ht : t ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)
      · rw [Set.indicator_of_mem ht]
        exact hsmall t ht
      · rw [Set.indicator_of_notMem ht]
        exact nearSquareSkew_width_nonneg _ _ _)
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      nearSquareSkew_interval_volume (by norm_num), he] at h
    linarith
  · have ia : Integrable ((Icc (-2 : ℝ) 2).indicator (fun _ => (4 : ℝ))) := by
      rw [integrable_indicator_iff measurableSet_Icc]
      exact integrableOn_const isCompact_Icc.measure_lt_top.ne
    have h := integral_mono hi ia hlarge
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      nearSquareSkew_interval_volume (by norm_num), he] at h
    linarith

private theorem nearSquareSkew_sum {δ K : ℝ} {B : Set (Vec 2)}
    (hδ : 0 ≤ δ) (hd : δ ≤ 1 / 8) (hB : NearSquare δ B)
    (hK : ∀ p, lineMean (fun z => |faceGauge B p z - lineMean (faceGauge B p) -
      faceSlope B p * z|) ≤ K * faceCost B p) :
    (∑ i : Fin 2, |faceSlope B (i, true) - faceSlope B (i, false)|) / 32 -
      (4096 * K * (∑ p, faceCost B p) + δ * faceSize B) / 4 ≤
        2 * (volume.real (nearSquareSkew_sym B) - volume.real B) := by
  have hh := Finset.sum_le_sum (s := Finset.univ)
    (fun (i : Fin 2) _ => nearSquareSkew_integrated hδ hd hB hK i)
  have he : (∑ i : Fin 2, (nearSquareSkew_err K δ B (i, true) +
      nearSquareSkew_err K δ B (i, false))) =
      4096 * K * (∑ p, faceCost B p) + δ * faceSize B := by
    have he' : (∑ p, nearSquareSkew_err K δ B p) =
        4096 * K * (∑ p, faceCost B p) + δ * faceSize B := by
      unfold nearSquareSkew_err faceSize
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [← he', Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro i _
    simp [Fintype.sum_bool, add_comm]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div, he] at hh
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat] using hh

private theorem nearSquareSkew_finish {a b s f e K : ℝ}
    (ha : 1 ≤ a) (ha' : a ≤ 16) (hs : 0 ≤ s) (hf : 0 ≤ f)
    (he : 0 ≤ e) (hk : 0 < K)
    (h : s / 32 - (4096 * K * f + e) / 4 ≤ 2 * (b - a)) :
    1 / 1024 * s - (512 * K + 1) * (f + e) ≤ b / a - 1 := by
  have hp : 0 < a := by linarith
  rw [le_sub_iff_add_le, le_div_iff₀ hp]
  have h₁ := mul_le_mul_of_nonneg_right ha' hs
  have h₂ := mul_le_mul_of_nonneg_right ha
    (mul_nonneg (show 0 ≤ 512 * K + 1 by positivity) (add_nonneg hf he))
  have h₃ := mul_nonneg hk.le he
  nlinarith

/-- Different slopes on opposite faces cost skewness. -/
theorem near_square_skew : ∃ δ₀ c C : ℝ, 0 < δ₀ ∧ 0 < c ∧ 0 < C ∧ ∀ (δ : ℝ) (B : Set (Vec 2)),
    0 ≤ δ → δ ≤ δ₀ → NearSquare δ B →
      c * ∑ i : Fin 2, |faceSlope B (i, true) - faceSlope B (i, false)| -
        C * (∑ p, faceCost B p + δ * faceSize B) ≤ skew B := by
  obtain ⟨δ₀, K, h₀, hk, hgap⟩ := near_square_gap
  refine ⟨min δ₀ (1 / 8), 1 / 1024, 512 * K + 1,
    lt_min h₀ (by norm_num), by norm_num, by positivity, ?_⟩
  intro δ B hδ hd hB
  obtain ⟨hd₀, hd'⟩ := le_min_iff.mp hd
  obtain ⟨hcost, hK, _, _⟩ := hgap δ B hδ hd₀ hB
  obtain ⟨ha, ha'⟩ := nearSquareSkew_volume_bounds hδ hd' hB
  have hs : 0 ≤ ∑ i : Fin 2, |faceSlope B (i, true) - faceSlope B (i, false)| :=
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hf : 0 ≤ ∑ p, faceCost B p := Finset.sum_nonneg (fun p _ => hcost p)
  have hsize : 0 ≤ faceSize B := by
    unfold faceSize
    exact Finset.sum_nonneg (fun p _ => nearSquareSkew_mean_nonneg (faceGauge B p))
  have h := nearSquareSkew_sum hδ hd' hB hK
  exact nearSquareSkew_finish ha ha' hs hf (mul_nonneg hδ hsize) hk h

end CubeMarginal
