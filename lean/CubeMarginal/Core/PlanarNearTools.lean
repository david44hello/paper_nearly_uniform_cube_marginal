-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.PlanarSymmetric
public import CubeMarginal.Core.PlanarOdd
public import CubeMarginal.Core.NearSquareDefs
public import CubeMarginal.Core.GapProduct
public import CubeMarginal.Core.BodyTools
public import CubeMarginal.Core.TvBasic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

lemma planarNear_cube_eq_Icc :
    cube 2 = Icc (fun _ : Fin 2 => (-1 : ℝ)) (fun _ : Fin 2 => (1 : ℝ)) := by
  ext x
  simp only [cube, mem_setOf_eq, mem_Icc, Pi.le_def]
  exact ⟨fun h => ⟨fun i => (abs_le.mp (h i)).1, fun i => (abs_le.mp (h i)).2⟩,
    fun h i => abs_le.mpr ⟨h.1 i, h.2 i⟩⟩

lemma planarNear_cube_volume : volume.real (cube 2) = 4 := by
  rw [planarNear_cube_eq_Icc, measureReal_def,
    Real.volume_Icc_pi_toReal (fun _ => by norm_num : (fun _ : Fin 2 => (-1 : ℝ)) ≤ fun _ => 1)]
  norm_num [Fin.prod_univ_two]

lemma planarNear_convexBody_cube : ConvexBody (cube 2) where
  compact := by
    rw [planarNear_cube_eq_Icc]
    exact isCompact_Icc
  convex := by
    intro x hx y hy a b ha hb hab i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [abs_le]
    have hx' := abs_le.mp (hx i)
    have hy' := abs_le.mp (hy i)
    exact ⟨by nlinarith, by nlinarith⟩
  interior_nonempty := by
    refine ⟨0, interior_maximal ?_ Metric.isOpen_ball (Metric.mem_ball_self zero_lt_one)⟩
    intro x hx i
    rw [Metric.mem_ball, dist_zero_right] at hx
    have hi : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at hi
    exact hi.trans hx.le

lemma planarNear_volume_affine_linearMap (f : Vec 2 →ₗ[ℝ] Vec 2) (c : Vec 2)
    (s : Set (Vec 2)) :
    volume.real ((fun y => f y + c) '' s) = |LinearMap.det f| * volume.real s := by
  have himg : (fun y => f y + c) '' s = (fun z => z + c) '' (f '' s) := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
  rw [measureReal_def, himg, image_add_right, measure_preimage_add_right,
    Measure.addHaar_image_linearMap volume f s, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), ← measureReal_def]

lemma planarNear_convexBody_affine (T : Vec 2 ≃ₗ[ℝ] Vec 2) (c : Vec 2) {B : Set (Vec 2)}
    (hB : ConvexBody B) : ConvexBody ((fun y => T y + c) '' B) where
  compact := hB.compact.image
    ((T : Vec 2 →ₗ[ℝ] Vec 2).continuous_of_finiteDimensional.add continuous_const)
  convex := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hB.convex hx hy ha hb hab, ?_⟩
    ext i
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith [congr_arg (· * c i) hab]
  interior_nonempty := by
    let e : Vec 2 ≃ₜ Vec 2 :=
      { toFun := fun y => T y + c
        invFun := fun z => T.symm (z - c)
        left_inv := fun y => by simp
        right_inv := fun z => by simp
        continuous_toFun :=
          (T : Vec 2 →ₗ[ℝ] Vec 2).continuous_of_finiteDimensional.add continuous_const
        continuous_invFun :=
          (T.symm : Vec 2 →ₗ[ℝ] Vec 2).continuous_of_finiteDimensional.comp
            (continuous_id.sub continuous_const) }
    have he : (fun y => T y + c) = ⇑e := rfl
    rw [he, ← e.image_interior]
    exact hB.interior_nonempty.image e

lemma planarNear_unif_affine (T : Vec 2 ≃ₗ[ℝ] Vec 2) (c : Vec 2) (B : Set (Vec 2)) :
    unif ((fun y => T y + c) '' B) = LogConcaveEntropy278.Affine.transform T c (unif B) := by
  ext y
  have hmem : y ∈ (fun x => T x + c) '' B ↔ T.symm (y - c) ∈ B := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨T.symm (y - c), h, by simp⟩
  have hvol : volume.real ((fun y => T y + c) '' B) =
      |LinearMap.det (T : Vec 2 →ₗ[ℝ] Vec 2)| * volume.real B :=
    planarNear_volume_affine_linearMap (T : Vec 2 →ₗ[ℝ] Vec 2) c B
  simp only [unif, LogConcaveEntropy278.Affine.transform]
  by_cases hy : T.symm (y - c) ∈ B
  · rw [Set.indicator_of_mem (hmem.mpr hy), Set.indicator_of_mem hy, hvol, mul_inv_rev,
      div_eq_mul_inv]
  · have hy' : y ∉ (fun x => T x + c) '' B := fun h => hy (hmem.mp h)
    rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy, zero_div]

lemma planarNear_skew_affine (T : Vec 2 ≃ₗ[ℝ] Vec 2) (c : Vec 2) (B : Set (Vec 2)) :
    skew ((fun y => T y + c) '' B) = skew B := by
  have hdiff : (1 / 2 : ℝ) • (((fun y => T y + c) '' B) - ((fun y => T y + c) '' B)) =
      (fun y => T y + 0) '' ((1 / 2 : ℝ) • (B - B)) := by
    ext z
    simp only [Set.mem_smul_set, Set.mem_sub, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(1 / 2 : ℝ) • (a - b), ⟨a - b, ⟨a, ha, b, hb, rfl⟩, rfl⟩, ?_⟩
      ext i
      simp only [map_smul, map_sub, Pi.add_apply, Pi.zero_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
      ring
    · rintro ⟨_, ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(T a + c) - (T b + c), ⟨T a + c, ⟨a, ha, rfl⟩, T b + c, ⟨b, hb, rfl⟩, rfl⟩, ?_⟩
      ext i
      simp only [map_smul, map_sub, Pi.add_apply, Pi.zero_apply, Pi.smul_apply, Pi.sub_apply,
        smul_eq_mul]
      ring
  have hdet_ne : |LinearMap.det (T : Vec 2 →ₗ[ℝ] Vec 2)| ≠ 0 :=
    LogConcaveEntropy278.Affine.abs_det_ne_zero T
  have hvol0 : volume.real ((fun y => T y + 0) '' ((1 / 2 : ℝ) • (B - B))) =
      |LinearMap.det (T : Vec 2 →ₗ[ℝ] Vec 2)| * volume.real ((1 / 2 : ℝ) • (B - B)) :=
    planarNear_volume_affine_linearMap (T : Vec 2 →ₗ[ℝ] Vec 2) 0 ((1 / 2 : ℝ) • (B - B))
  have hvolc : volume.real ((fun y => T y + c) '' B) =
      |LinearMap.det (T : Vec 2 →ₗ[ℝ] Vec 2)| * volume.real B :=
    planarNear_volume_affine_linearMap (T : Vec 2 →ₗ[ℝ] Vec 2) c B
  rw [skew, skew, hdiff, hvol0, hvolc, mul_div_mul_left _ _ hdet_ne]

lemma planarNear_logLaw_unif {B : Set (Vec 2)} (hB : ConvexBody B) :
    LogConcaveEntropy278.LogLaw (unif B) where
  nonneg := fun x => Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr measureReal_nonneg) x
  mass := (unif_facts hB).2.2.2
  upper := by
    change UpperSemicontinuous (B.indicator fun _ => (volume.real B)⁻¹)
    exact hB.compact.isClosed.upperSemicontinuous_indicator (inv_nonneg.mpr measureReal_nonneg)
  concave := by
    have hpos : {x | 0 < unif B x} = B := by
      ext x
      simp only [mem_setOf_eq, unif]
      by_cases hx : x ∈ B
      · rw [Set.indicator_of_mem hx]
        exact ⟨fun _ => hx, fun _ => inv_pos.mpr (unif_facts hB).1⟩
      · rw [Set.indicator_of_notMem hx]
        exact ⟨fun h => False.elim ((lt_irrefl (0 : ℝ)) h), fun h => False.elim (hx h)⟩
    rw [hpos]
    refine (concaveOn_const (Real.log (volume.real B)⁻¹) hB.convex).congr ?_
    intro x hx
    simp only [unif, Set.indicator_of_mem hx]

lemma planarNear_bodyGap_eq {B : Set (Vec 2)} (hB : ConvexBody B) :
    bodyGap B = 2 * Real.log (volume.real B) - 2 * Real.log 12 - Real.log (cov (unif B)).det := by
  have hf := unif_facts hB
  have hent : entropy (unif B) = Real.log (volume.real B) := by
    have hfun : (fun z => unif B z * Real.log (unif B z)) =
        B.indicator (fun _ => (volume.real B)⁻¹ * Real.log (volume.real B)⁻¹) := by
      ext z
      by_cases hz : z ∈ B
      · simp only [unif, Set.indicator_of_mem hz]
      · simp only [unif, Set.indicator_of_notMem hz, zero_mul]
    rw [entropy, hfun, integral_indicator_const _ hf.2.1, smul_eq_mul, Real.log_inv,
      ← mul_assoc, mul_inv_cancel₀ hf.1.ne', one_mul, neg_neg]
  simp only [bodyGap, gap, hent, Nat.cast_ofNat]

lemma planarNear_whiten {B : Set (Vec 2)} (hB : ConvexBody B) :
    ∃ (T : Vec 2 ≃ₗ[ℝ] Vec 2) (c : Vec 2),
      ConvexBody ((fun y => T y + c) '' B) ∧
      mean (unif ((fun y => T y + c) '' B)) = 0 ∧
      cov (unif ((fun y => T y + c) '' B)) = 1 := by
  have hL := planarNear_logLaw_unif hB
  have hLaw := hL.law
  have hMom := hL.moments
  have hPos : (cov (unif B)).PosDef := hL.positive_covariance
  let C : Mat 2 := cov (unif B)
  obtain ⟨a, ha_eq⟩ : ∃ a : ℝ, C 0 0 = a := ⟨C 0 0, rfl⟩
  obtain ⟨b, hb_eq⟩ : ∃ b : ℝ, C 0 1 = b := ⟨C 0 1, rfl⟩
  obtain ⟨c₁, hc₁_eq⟩ : ∃ c₁ : ℝ, C 1 1 = c₁ := ⟨C 1 1, rfl⟩
  obtain ⟨d, hd_eq⟩ : ∃ d : ℝ, C.det = d := ⟨C.det, rfl⟩
  have ha : 0 < a := by rw [← ha_eq]; exact hPos.diag_pos
  have hd : 0 < d := by rw [← hd_eq]; exact hPos.det_pos
  have hsym : C 1 0 = b := by
    have hH : cov (unif B) 1 0 = cov (unif B) 0 1 := by
      simpa using congr_fun (congr_fun hPos.1 0) 1
    have hH' : C 1 0 = C 0 1 := hH
    exact hH'.trans hb_eq
  have hdd : d = a * c₁ - b ^ 2 := by
    rw [← hd_eq, Matrix.det_fin_two, ha_eq, hb_eq, hc₁_eq, hsym]
    ring
  obtain ⟨sa, hsa, hsa_sq⟩ : ∃ sa : ℝ, 0 < sa ∧ sa * sa = a :=
    ⟨Real.sqrt a, Real.sqrt_pos.mpr ha, Real.mul_self_sqrt ha.le⟩
  obtain ⟨sd, hsd, hsd_sq⟩ : ∃ sd : ℝ, 0 < sd ∧ sd * sd = d :=
    ⟨Real.sqrt d, Real.sqrt_pos.mpr hd, Real.mul_self_sqrt hd.le⟩
  obtain ⟨isa, hsa_inv⟩ : ∃ isa : ℝ, sa * isa = 1 := ⟨sa⁻¹, mul_inv_cancel₀ hsa.ne'⟩
  obtain ⟨isd, hsd_inv⟩ : ∃ isd : ℝ, sd * isd = 1 := ⟨sd⁻¹, mul_inv_cancel₀ hsd.ne'⟩
  let M : Mat 2 := Matrix.of fun i j =>
    if i = 0 then (if j = 0 then isa else 0)
    else (if j = 0 then -b * isa * isd else sa * isd)
  let M_inv : Mat 2 := Matrix.of fun i j =>
    if i = 0 then (if j = 0 then sa else 0)
    else (if j = 0 then b * isa else sd * isa)
  have hM_left : M_inv * M = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [M, M_inv, Matrix.mul_apply, Fin.sum_univ_two]
      exact hsa_inv
    · simp [M, M_inv, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [M, M_inv, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination -(b * isa * isa) * hsd_inv
    · simp [M, M_inv, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (sd * isd) * hsa_inv + hsd_inv
  have hM_right : M * M_inv = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [M, M_inv, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination hsa_inv
    · simp [M, M_inv, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [M, M_inv, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simp [M, M_inv, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (sd * isd) * hsa_inv + hsd_inv
  have hMC : M * C * M.transpose = 1 := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, ha_eq, hb_eq, hc₁_eq,
        hsym]
      linear_combination -(isa * isa) * hsa_sq + (sa * isa + 1) * hsa_inv
    · simp [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, ha_eq, hb_eq, hc₁_eq,
        hsym]
      linear_combination (b * isa * isa * isd) * hsa_sq - (b * isd * sa * isa) * hsa_inv
    · simp [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, ha_eq, hb_eq, hc₁_eq,
        hsym]
      left
      linear_combination (b * isa * isd) * hsa_sq - (b * isd * sa) * hsa_inv
    · simp [M, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply, ha_eq, hb_eq, hc₁_eq,
        hsym]
      linear_combination (c₁ * isd ^ 2 - b ^ 2 * isa ^ 2 * isd ^ 2) * hsa_sq +
        (b ^ 2 * sa * isa * isd ^ 2 - b ^ 2 * isd ^ 2) * hsa_inv -
        isd ^ 2 * hdd - isd ^ 2 * hsd_sq + (sd * isd + 1) * hsd_inv
  let T : Vec 2 ≃ₗ[ℝ] Vec 2 :=
    { Matrix.toLin' M with
      invFun := Matrix.toLin' M_inv
      left_inv := fun x => by
        change (Matrix.toLin' M_inv) ((Matrix.toLin' M) x) = x
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hM_left, Matrix.toLin'_one]
        rfl
      right_inv := fun x => by
        change (Matrix.toLin' M) ((Matrix.toLin' M_inv) x) = x
        rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hM_right, Matrix.toLin'_one]
        rfl }
  let c : Vec 2 := -T (mean (unif B))
  refine ⟨T, c, planarNear_convexBody_affine T c hB, ?_, ?_⟩
  · change LogConcaveEntropy278.Affine.mean (unif ((fun y => T y + c) '' B)) = 0
    rw [planarNear_unif_affine, LogConcaveEntropy278.Affine.mean_transform T c hLaw hMom]
    exact add_neg_cancel (T (mean (unif B)))
  · change LogConcaveEntropy278.Affine.cov (unif ((fun y => T y + c) '' B)) = 1
    rw [planarNear_unif_affine, LogConcaveEntropy278.Affine.cov_transform T c hLaw hMom]
    have hmat : LogConcaveEntropy278.Affine.mat T = M :=
      LinearMap.toMatrix'_toLin' M
    rw [hmat]
    exact hMC

lemma planarNear_isotropic_dir_second_moment {B : Set (Vec 2)} (hB : ConvexBody B)
    (hmean : mean (unif B) = 0) (hcov : cov (unif B) = 1) (q : Vec 2) (u₀ u₁ : ℝ)
    (hu : u₀ ^ 2 + u₁ ^ 2 = 1) :
    Integrable (fun y => ((y 0 - q 0) * u₀ + (y 1 - q 1) * u₁) ^ 2 * unif B y) ∧
      1 ≤ ∫ y, ((y 0 - q 0) * u₀ + (y 1 - q 1) * u₁) ^ 2 * unif B y := by
  have hL := planarNear_logLaw_unif hB
  have hLaw := hL.law
  have hMom := hL.moments
  have h00 : Integrable (fun y => y 0 * y 0 * unif B y) :=
    LogConcaveEntropy278.Affine.integrable_coord_mul hLaw hMom 0 0
  have h01 : Integrable (fun y => y 0 * y 1 * unif B y) :=
    LogConcaveEntropy278.Affine.integrable_coord_mul hLaw hMom 0 1
  have h11 : Integrable (fun y => y 1 * y 1 * unif B y) :=
    LogConcaveEntropy278.Affine.integrable_coord_mul hLaw hMom 1 1
  have h0 : Integrable (fun y => y 0 * unif B y) :=
    LogConcaveEntropy278.Affine.integrable_coord hLaw hMom 0
  have h1 : Integrable (fun y => y 1 * unif B y) :=
    LogConcaveEntropy278.Affine.integrable_coord hLaw hMom 1
  have hc : Integrable (unif B) := (unif_facts hB).2.2.1
  have hm0 : (∫ y, y 0 * unif B y) = 0 := by
    have := congr_fun hmean 0
    simpa [mean] using this
  have hm1 : (∫ y, y 1 * unif B y) = 0 := by
    have := congr_fun hmean 1
    simpa [mean] using this
  have hc00 : (∫ y, y 0 * y 0 * unif B y) = 1 := by
    have := congr_fun (congr_fun hcov 0) 0
    simpa [cov, hmean] using this
  have hc01 : (∫ y, y 0 * y 1 * unif B y) = 0 := by
    have := congr_fun (congr_fun hcov 0) 1
    simpa [cov, hmean] using this
  have hc11 : (∫ y, y 1 * y 1 * unif B y) = 1 := by
    have := congr_fun (congr_fun hcov 1) 1
    simpa [cov, hmean] using this
  let c_q : ℝ := q 0 * u₀ + q 1 * u₁
  let f₁ : Vec 2 → ℝ := fun y =>
    (u₀ ^ 2 * (y 0 * y 0 * unif B y) + (2 * u₀ * u₁) * (y 0 * y 1 * unif B y)) +
      u₁ ^ 2 * (y 1 * y 1 * unif B y)
  let f₂ : Vec 2 → ℝ := fun y =>
    ((-2 * c_q * u₀) * (y 0 * unif B y) + (-2 * c_q * u₁) * (y 1 * unif B y)) +
      c_q ^ 2 * unif B y
  have hf₁ : Integrable f₁ :=
    ((h00.const_mul _).add (h01.const_mul _)).add (h11.const_mul _)
  have hf₂ : Integrable f₂ :=
    ((h0.const_mul _).add (h1.const_mul _)).add (hc.const_mul _)
  have hexp : (fun y : Vec 2 => ((y 0 - q 0) * u₀ + (y 1 - q 1) * u₁) ^ 2 * unif B y) =
      fun y => f₁ y + f₂ y := by
    ext y
    dsimp [f₁, f₂, c_q]
    ring
  refine ⟨by rw [hexp]; exact hf₁.add hf₂, ?_⟩
  rw [hexp, integral_add hf₁ hf₂]
  have hf₁a : Integrable (fun y =>
      u₀ ^ 2 * (y 0 * y 0 * unif B y) + 2 * u₀ * u₁ * (y 0 * y 1 * unif B y)) :=
    (h00.const_mul (u₀ ^ 2)).add (h01.const_mul (2 * u₀ * u₁))
  have hi₁ : (∫ y, f₁ y) = u₀ ^ 2 + u₁ ^ 2 := by
    dsimp [f₁]
    rw [integral_add hf₁a (h11.const_mul (u₁ ^ 2)),
      integral_add (h00.const_mul (u₀ ^ 2)) (h01.const_mul (2 * u₀ * u₁)),
      integral_const_mul, integral_const_mul, integral_const_mul, hc00, hc01, hc11]
    ring
  have hf₂a : Integrable (fun y =>
      -2 * c_q * u₀ * (y 0 * unif B y) + -2 * c_q * u₁ * (y 1 * unif B y)) :=
    (h0.const_mul (-2 * c_q * u₀)).add (h1.const_mul (-2 * c_q * u₁))
  have hi₂ : (∫ y, f₂ y) = c_q ^ 2 := by
    dsimp [f₂]
    rw [integral_add hf₂a (hc.const_mul (c_q ^ 2)),
      integral_add (h0.const_mul (-2 * c_q * u₀)) (h1.const_mul (-2 * c_q * u₁)),
      integral_const_mul, integral_const_mul, integral_const_mul, hm0, hm1, (unif_facts hB).2.2.2]
    ring
  rw [hi₁, hi₂, hu]
  nlinarith [sq_nonneg c_q]

lemma planarNear_exists_gt_of_integral_ge_one {B : Set (Vec 2)} (hB : ConvexBody B)
    {g : Vec 2 → ℝ} (hg_int : Integrable (fun y => g y ^ 2 * unif B y))
    (hg1 : 1 ≤ ∫ y, g y ^ 2 * unif B y) :
    ∃ r ∈ B, (1 / 2 : ℝ) < |g r| := by
  by_contra! h
  have hle : ∀ y : Vec 2, g y ^ 2 * unif B y ≤ (1 / 4 : ℝ) * unif B y := by
    intro y
    by_cases hy : y ∈ B
    · have hnn : 0 ≤ unif B y :=
        Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr measureReal_nonneg) y
      have hgy : g y ^ 2 ≤ 1 / 4 := by
        have habs := h y hy
        nlinarith [sq_abs (g y), abs_nonneg (g y)]
      exact mul_le_mul_of_nonneg_right hgy hnn
    · simp only [unif, Set.indicator_of_notMem hy, mul_zero, le_refl]
  have hint : ∫ y, g y ^ 2 * unif B y ≤ ∫ y, (1 / 4 : ℝ) * unif B y :=
    integral_mono hg_int (((unif_facts hB).2.2.1).const_mul (1 / 4)) hle
  rw [integral_const_mul, (unif_facts hB).2.2.2, mul_one] at hint
  linarith

lemma planarNear_isotropic_vol_lower {B : Set (Vec 2)} (hB : ConvexBody B)
    (hmean : mean (unif B) = 0) (hcov : cov (unif B) = 1) :
    (1 / 16 : ℝ) ≤ volume.real B := by
  obtain ⟨q, hq⟩ := hB.interior_nonempty.mono interior_subset
  have hdir1 := planarNear_isotropic_dir_second_moment hB hmean hcov q 1 0 (by norm_num)
  obtain ⟨r₁, hr₁, hr₁_gt⟩ := planarNear_exists_gt_of_integral_ge_one hB hdir1.1 hdir1.2
  let v₀ : ℝ := r₁ 0 - q 0
  let v₁ : ℝ := r₁ 1 - q 1
  have hv₀_gt : (1 / 2 : ℝ) < |v₀| := by
    simpa [v₀] using hr₁_gt
  have hv_sq : (1 / 4 : ℝ) < v₀ ^ 2 + v₁ ^ 2 := by
    nlinarith [sq_abs v₀, abs_nonneg v₀, sq_nonneg v₁]
  let L : ℝ := Real.sqrt (v₀ ^ 2 + v₁ ^ 2)
  have hL_gt : (1 / 2 : ℝ) < L := by
    have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by norm_num
    rw [hhalf]
    exact Real.sqrt_lt_sqrt (by norm_num) hv_sq
  have hL_pos : 0 < L := by linarith
  have hL_ne : L ≠ 0 := hL_pos.ne'
  have hL_sq : L ^ 2 = v₀ ^ 2 + v₁ ^ 2 := Real.sq_sqrt (by linarith)
  let u₀ : ℝ := -v₁ / L
  let u₁ : ℝ := v₀ / L
  have hu : u₀ ^ 2 + u₁ ^ 2 = 1 := by
    dsimp [u₀, u₁]
    rw [div_pow, div_pow, ← add_div, hL_sq]
    have hneg : (-v₁) ^ 2 + v₀ ^ 2 = v₀ ^ 2 + v₁ ^ 2 := by ring
    rw [hneg]
    exact div_self (by linarith)
  have hdir2 := planarNear_isotropic_dir_second_moment hB hmean hcov q u₀ u₁ hu
  obtain ⟨r₂, hr₂, hr₂_gt⟩ := planarNear_exists_gt_of_integral_ge_one hB hdir2.1 hdir2.2
  let w₀ : ℝ := r₂ 0 - q 0
  let w₁ : ℝ := r₂ 1 - q 1
  have hdet_id : (w₀ * u₀ + w₁ * u₁) * L = v₀ * w₁ - w₀ * v₁ := by
    calc (w₀ * u₀ + w₁ * u₁) * L
      _ = w₀ * ((-v₁ / L) * L) + w₁ * ((v₀ / L) * L) := by
        dsimp [u₀, u₁]; ring
      _ = v₀ * w₁ - w₀ * v₁ := by
        rw [div_mul_cancel₀ _ hL_ne, div_mul_cancel₀ _ hL_ne]; ring
  have hdet_gt : (1 / 4 : ℝ) < |v₀ * w₁ - w₀ * v₁| := by
    rw [← hdet_id, abs_mul, abs_of_pos hL_pos]
    have hw_gt : (1 / 2 : ℝ) < |w₀ * u₀ + w₁ * u₁| := hr₂_gt
    nlinarith [abs_nonneg (w₀ * u₀ + w₁ * u₁)]
  let A_mat : Mat 2 := Matrix.of fun i j =>
    if i = 0 then (if j = 0 then v₀ else w₀)
    else (if j = 0 then v₁ else w₁)
  let Ψ : Vec 2 →ₗ[ℝ] Vec 2 := Matrix.toLin' A_mat
  have hdet_Ψ : LinearMap.det Ψ = v₀ * w₁ - w₀ * v₁ := by
    rw [LinearMap.det_toLin', Matrix.det_fin_two]
    simp [A_mat]
  let boxHalf : Set (Vec 2) := Icc (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => (1 / 2 : ℝ))
  have hbox_vol : volume.real boxHalf = 1 / 4 := by
    rw [measureReal_def,
      Real.volume_Icc_pi_toReal (fun _ => by norm_num : (fun _ : Fin 2 => (0 : ℝ)) ≤ fun _ => 1 / 2)]
    norm_num [Fin.prod_univ_two]
  have hsub : (fun u => Ψ u + q) '' boxHalf ⊆ B := by
    rintro _ ⟨u, hu_mem, rfl⟩
    have hu0_lo : 0 ≤ u 0 := hu_mem.1 0
    have hu0_hi : u 0 ≤ 1 / 2 := hu_mem.2 0
    have hu1_lo : 0 ≤ u 1 := hu_mem.1 1
    have hu1_hi : u 1 ≤ 1 / 2 := hu_mem.2 1
    let p_a : Vec 2 := (1 - 2 * u 0) • q + (2 * u 0) • r₁
    let p_b : Vec 2 := (1 - 2 * u 1) • q + (2 * u 1) • r₂
    have hp_a : p_a ∈ B := hB.convex hq hr₁ (by linarith) (by linarith) (by ring)
    have hp_b : p_b ∈ B := hB.convex hq hr₂ (by linarith) (by linarith) (by ring)
    have hp_m : (1 / 2 : ℝ) • p_a + (1 / 2 : ℝ) • p_b ∈ B :=
      hB.convex hp_a hp_b (by norm_num) (by norm_num) (by norm_num)
    have heq : Ψ u + q = (1 / 2 : ℝ) • p_a + (1 / 2 : ℝ) • p_b := by
      ext i
      fin_cases i
      · simp [Ψ, A_mat, p_a, p_b, v₀, w₀, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
      · simp [Ψ, A_mat, p_a, p_b, v₁, w₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        ring
    change Ψ u + q ∈ B
    rw [heq]
    exact hp_m
  have hB_fin : volume B ≠ ⊤ := by
    intro htop
    have hpos := (unif_facts hB).1
    simp [measureReal_def, htop] at hpos
  have hmono : volume.real ((fun u => Ψ u + q) '' boxHalf) ≤ volume.real B :=
    measureReal_mono hsub hB_fin
  rw [planarNear_volume_affine_linearMap Ψ q boxHalf, hdet_Ψ, hbox_vol] at hmono
  linarith

lemma planarNear_gap_lower :
    ∃ M : ℝ, ∀ B : Set (Vec 2), ConvexBody B → -M ≤ bodyGap B := by
  refine ⟨-(2 * Real.log (1 / 16) - 2 * Real.log 12), fun B hB => ?_⟩
  obtain ⟨T, c, hB₀, hmean, hcov⟩ := planarNear_whiten hB
  have hvol : (1 / 16 : ℝ) ≤ volume.real ((fun y => T y + c) '' B) :=
    planarNear_isotropic_vol_lower hB₀ hmean hcov
  have hlog : Real.log (1 / 16) ≤ Real.log (volume.real ((fun y => T y + c) '' B)) :=
    Real.log_le_log (by norm_num) hvol
  rw [← bodyGap_image T c hB, planarNear_bodyGap_eq hB₀, hcov, Matrix.det_one, Real.log_one,
    sub_zero]
  linarith

lemma planarNear_tv_subset {A K : Set (Vec 2)} (hsub : A ⊆ K)
    (hA : ConvexBody A) (hK : ConvexBody K) :
    tv (unif K) (unif A) = 1 - volume.real A / volume.real K := by
  have hfA := unif_facts hA
  have hfK := unif_facts hK
  have hK_fin : volume K ≠ ⊤ := by
    intro htop
    have hpos := hfK.1
    simp [measureReal_def, htop] at hpos
  have hAK : volume.real A ≤ volume.real K := measureReal_mono hsub hK_fin
  have hinv : (volume.real K)⁻¹ ≤ (volume.real A)⁻¹ := by
    have h1 : volume.real A * ((volume.real K)⁻¹ * (volume.real A)⁻¹) ≤
        volume.real K * ((volume.real K)⁻¹ * (volume.real A)⁻¹) :=
      mul_le_mul_of_nonneg_right hAK
        (mul_nonneg (inv_nonneg.mpr hfK.1.le) (inv_nonneg.mpr hfA.1.le))
    have h2 : volume.real A * ((volume.real K)⁻¹ * (volume.real A)⁻¹) = (volume.real K)⁻¹ := by
      rw [mul_comm (volume.real K)⁻¹, ← mul_assoc, mul_inv_cancel₀ hfA.1.ne', one_mul]
    have h3 : volume.real K * ((volume.real K)⁻¹ * (volume.real A)⁻¹) = (volume.real A)⁻¹ := by
      rw [← mul_assoc, mul_inv_cancel₀ hfK.1.ne', one_mul]
    linarith
  have hpt : (fun z => |unif K z - unif A z|) =
      fun z => (1 - 2 * (volume.real A / volume.real K)) * unif A z + unif K z := by
    ext z
    by_cases hzA : z ∈ A
    · have hzK : z ∈ K := hsub hzA
      simp only [unif, Set.indicator_of_mem hzA, Set.indicator_of_mem hzK]
      rw [abs_of_nonpos (by linarith [hinv]), div_eq_mul_inv]
      have hA_inv : volume.real A * (volume.real A)⁻¹ = 1 := mul_inv_cancel₀ hfA.1.ne'
      linear_combination 2 * (volume.real K)⁻¹ * hA_inv
    · by_cases hzK : z ∈ K
      · simp only [unif, Set.indicator_of_notMem hzA, Set.indicator_of_mem hzK, sub_zero, mul_zero,
          zero_add]
        exact abs_of_nonneg (inv_nonneg.mpr hfK.1.le)
      · simp only [unif, Set.indicator_of_notMem hzA, Set.indicator_of_notMem hzK, sub_zero,
          abs_zero, mul_zero, add_zero]
  rw [tv, hpt, integral_add (hfA.2.2.1.const_mul _) hfK.2.2.1, integral_const_mul,
    hfA.2.2.2, hfK.2.2.2]
  ring

end CubeMarginal
