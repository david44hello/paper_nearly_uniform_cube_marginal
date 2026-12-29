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
public import CubeMarginal.Core.PlanarBoxSmall

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

/-- A set on which the densities differ by at least `a` has small area. -/
private lemma planarNearJoin_mass {A S : Set (Vec 2)} (hA : ConvexBody A) (hS : MeasurableSet S)
    (hfin : volume S ≠ ⊤) {a : ℝ} (h : ∀ z ∈ S, a ≤ |unif A z - unif (cube 2) z|) :
    a * volume.real S ≤ 2 * tv (unif A) (unif (cube 2)) := by
  have hf : Integrable (unif A) := (unif_facts hA).2.2.1
  have hg : Integrable (unif (cube 2)) := (unif_facts (convexBody_cube 2)).2.2.1
  have hd : Integrable (fun z => |unif A z - unif (cube 2) z|) := (hf.sub' hg).abs
  have hi : Integrable (S.indicator fun _ : Vec 2 => a) :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hfin)
  have hle : (∫ z, S.indicator (fun _ : Vec 2 => a) z) ≤
      ∫ z, |unif A z - unif (cube 2) z| := by
    refine integral_mono hi hd fun z => ?_
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]; exact h z hz
    · rw [Set.indicator_of_notMem hz]; exact abs_nonneg _
  rw [integral_indicator_const a hS, smul_eq_mul] at hle
  unfold tv
  linarith

private lemma planarNearJoin_out {A S : Set (Vec 2)} (hA : ConvexBody A) (hS : MeasurableSet S)
    (hSQ : S ⊆ cube 2) (hSA : ∀ z ∈ S, z ∉ A) :
    volume.real S ≤ 8 * tv (unif A) (unif (cube 2)) := by
  have hfin : volume S ≠ ⊤ := measure_ne_top_of_subset hSQ (isCompact_cube 2).measure_ne_top
  have h := planarNearJoin_mass hA hS hfin (a := 1 / 4) fun z hz => by
    simp only [unif]
    rw [Set.indicator_of_notMem (hSA z hz), Set.indicator_of_mem (hSQ hz), planarNear_cube_volume]
    norm_num
  linarith

private lemma planarNearJoin_volume_le {A : Set (Vec 2)} (hA : ConvexBody A)
    (ht : tv (unif A) (unif (cube 2)) ≤ 1 / 4) : volume.real A ≤ 8 := by
  obtain ⟨hpos, hm, -, -⟩ := unif_facts hA
  have hQ : MeasurableSet (cube 2) := (isCompact_cube 2).measurableSet
  have hAt : volume A ≠ ⊤ := hA.compact.measure_ne_top
  have hQt : volume (cube 2) ≠ ⊤ := (isCompact_cube 2).measure_ne_top
  have h := planarNearJoin_mass hA (hm.diff hQ) (measure_ne_top_of_subset diff_subset hAt)
    (a := (volume.real A)⁻¹) fun z hz => by
      simp only [unif]
      rw [Set.indicator_of_mem hz.1, Set.indicator_of_notMem hz.2, sub_zero]
      exact le_abs_self _
  have hsplit : volume.real A ≤ volume.real (A \ cube 2) + volume.real (cube 2) := by
    have hsub : A ⊆ (A \ cube 2) ∪ cube 2 := by
      rw [diff_union_self]; exact subset_union_left
    exact (measureReal_mono hsub (measure_union_ne_top
      (measure_ne_top_of_subset diff_subset hAt) hQt)).trans (measureReal_union_le _ _)
  rw [planarNear_cube_volume] at hsplit
  have h2 : volume.real (A \ cube 2) ≤ 1 / 2 * volume.real A := by
    have h3 : (volume.real A)⁻¹ * volume.real (A \ cube 2) ≤ 1 / 2 := by linarith
    rwa [inv_mul_le_iff₀ hpos, mul_comm] at h3
  linarith

private lemma planarNearJoin_in {A S : Set (Vec 2)} (hA : ConvexBody A) (hS : MeasurableSet S)
    (ht : tv (unif A) (unif (cube 2)) ≤ 1 / 4) (hSA : S ⊆ A) (hSQ : ∀ z ∈ S, z ∉ cube 2) :
    volume.real S ≤ 16 * tv (unif A) (unif (cube 2)) := by
  have hpos : 0 < volume.real A := (unif_facts hA).1
  have hfin : volume S ≠ ⊤ := measure_ne_top_of_subset hSA hA.compact.measure_ne_top
  have hV := planarNearJoin_volume_le hA ht
  have h := planarNearJoin_mass hA hS hfin (a := 1 / 8) fun z hz => by
    simp only [unif]
    rw [Set.indicator_of_mem (hSA hz), Set.indicator_of_notMem (hSQ z hz), sub_zero]
    refine le_trans ?_ (le_abs_self _)
    rw [one_div]
    exact inv_anti₀ hpos hV
  linarith

private lemma planarNearJoin_square (p : Vec 2) {s : ℝ} (hs : 0 ≤ s) :
    volume.real (Icc p fun i => p i + s) = s ^ 2 := by
  have hle : p ≤ fun i => p i + s := fun i => le_add_of_nonneg_right hs
  rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
  simp only [add_sub_cancel_left, Fin.prod_univ_two]
  ring

/-- A point of the smaller square lies in the body. -/
private lemma planarNearJoin_inner {A : Set (Vec 2)} (hA : ConvexBody A) {δ : ℝ} (hδ : 0 < δ)
    (ht : 8 * tv (unif A) (unif (cube 2)) < δ ^ 2) {x : Vec 2} (hx : ∀ i, |x i| ≤ 1 - δ) :
    x ∈ A := by
  by_contra hxA
  obtain ⟨f, u, hfx, hfA⟩ :=
    geometric_hahn_banach_point_closed hA.convex hA.compact.isClosed hxA
  have hform : ∀ z : Vec 2, f z = z 0 * f (Pi.single 0 1) + z 1 * f (Pi.single 1 1) := by
    intro z
    have hz : z = z 0 • (Pi.single 0 1 : Vec 2) + z 1 • (Pi.single 1 1 : Vec 2) := by
      ext i
      fin_cases i <;> simp
    conv_lhs => rw [hz]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  let p : Vec 2 := fun i => if f (Pi.single i 1) ≤ 0 then x i else x i - δ
  have hp : ∀ i, (f (Pi.single i 1) ≤ 0 ∧ p i = x i) ∨
      (0 < f (Pi.single i 1) ∧ p i = x i - δ) := by
    intro i
    by_cases hi : f (Pi.single i 1) ≤ 0
    · exact Or.inl ⟨hi, if_pos hi⟩
    · exact Or.inr ⟨not_le.mp hi, if_neg hi⟩
  have hterm : ∀ z ∈ Icc p (fun i => p i + δ), ∀ i,
      z i * f (Pi.single i 1) ≤ x i * f (Pi.single i 1) := by
    intro z hz i
    have h1 : p i ≤ z i := hz.1 i
    have h2 : z i ≤ p i + δ := hz.2 i
    rcases hp i with ⟨hi, hpi⟩ | ⟨hi, hpi⟩
    · exact mul_le_mul_of_nonpos_right (by linarith) hi
    · exact mul_le_mul_of_nonneg_right (by linarith) hi.le
  have hvol := planarNearJoin_out (S := Icc p fun i => p i + δ) hA measurableSet_Icc
    (fun z hz i => by
      have h1 : p i ≤ z i := hz.1 i
      have h2 : z i ≤ p i + δ := hz.2 i
      have h3 := abs_le.mp (hx i)
      rw [abs_le]
      rcases hp i with ⟨-, hpi⟩ | ⟨-, hpi⟩
      · exact ⟨by linarith [h3.1], by linarith [h3.2]⟩
      · exact ⟨by linarith [h3.1], by linarith [h3.2]⟩)
    (fun z hz hzA => by
      have h1 := hfA z hzA
      have h2 := hterm z hz 0
      have h3 := hterm z hz 1
      rw [hform x] at hfx
      rw [hform z] at h1
      linarith)
  rw [planarNearJoin_square p hδ.le] at hvol
  linarith

/-- The body lies in the larger square. -/
private lemma planarNearJoin_outer {A : Set (Vec 2)} (hA : ConvexBody A) {δ : ℝ} (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (ht : tv (unif A) (unif (cube 2)) ≤ δ ^ 2 / 200) {y : Vec 2} (hy : y ∈ A)
    (i : Fin 2) : |y i| ≤ 1 + δ := by
  by_contra! hi
  have hsq : δ ^ 2 ≤ 1 := by nlinarith
  have hsq0 : 0 < δ ^ 2 := by positivity
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = δ / 3 := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; positivity
  have hs1 : s ≤ 1 := by rw [hs]; linarith
  have hhalf : ∀ z : Vec 2, (∀ j, |z j| ≤ 1 - 1 / 2) → z ∈ A := fun z hz =>
    planarNearJoin_inner hA (by norm_num : (0 : ℝ) < 1 / 2) (by linarith) hz
  let p : Vec 2 := fun j => (1 - s) * y j - s / 2
  have hw : ∀ w ∈ Icc p (fun j => p j + s), ∀ j, |w j - (1 - s) * y j| ≤ s / 2 := by
    intro w hw j
    have h1 : (1 - s) * y j - s / 2 ≤ w j := hw.1 j
    have h2 : w j ≤ (1 - s) * y j - s / 2 + s := hw.2 j
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hvol := planarNearJoin_in (S := Icc p fun j => p j + s) hA measurableSet_Icc
    (by linarith)
    (fun w hwS => by
      have hz : (fun j => (w j - (1 - s) * y j) / s) ∈ A := by
        refine hhalf _ fun j => ?_
        rw [abs_div, abs_of_pos hs0, div_le_iff₀ hs0]
        linarith [hw w hwS j]
      have hc := hA.convex hy hz (sub_nonneg.mpr hs1) hs0.le (by ring)
      have he : (1 - s) • y + s • (fun j => (w j - (1 - s) * y j) / s) = w := by
        ext j
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [mul_div_cancel₀ _ hs0.ne']
        ring
      rwa [he] at hc)
    (fun w hwS hwQ => by
      have h1 : |w i| ≤ 1 := hwQ i
      have h2 := hw w hwS i
      have h3 : |(1 - s) * y i| ≤ |w i| + |w i - (1 - s) * y i| := by
        have h4 := abs_sub (w i) (w i - (1 - s) * y i)
        rwa [sub_sub_cancel] at h4
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hs1)] at h3
      have h5 : (1 - s) * (1 + δ) ≤ (1 - s) * |y i| :=
        mul_le_mul_of_nonneg_left hi.le (sub_nonneg.mpr hs1)
      have h6 : (1 - s) * (1 + δ) ≤ 1 + s / 2 := by linarith
      rw [hs] at h6
      nlinarith)
  rw [planarNearJoin_square p hs0.le, hs] at hvol
  nlinarith

private lemma planarNearJoin_nearSquare {A : Set (Vec 2)} (hA : ConvexBody A) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : tv (unif A) (unif (cube 2)) ≤ δ ^ 2 / 200) :
    NearSquare δ A := by
  have hsq0 : 0 < δ ^ 2 := by positivity
  refine ⟨hA, ?_, fun y hy => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    refine planarNearJoin_inner hA hδ (by linarith) fun i => ?_
    have h0 : 0 ≤ 1 - δ := sub_nonneg.mpr hδ1
    change |(1 - δ) * q i| ≤ 1 - δ
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_of_le_one_right h0 (hq i)
  · have h0 : 0 < 1 + δ := by linarith
    refine ⟨(1 + δ)⁻¹ • y, fun i => ?_, ?_⟩
    · change |(1 + δ)⁻¹ * y i| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.mpr h0), inv_mul_le_iff₀ h0, mul_one]
      exact planarNearJoin_outer hA hδ hδ1 ht hy i
    · change (1 + δ) • (1 + δ)⁻¹ • y = y
      rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]

/-- An almost optimal parallelogram becomes the square after an affine map. -/
private lemma planarNearJoin_map {B : Set (Vec 2)} (hB : 0 < boxDist B) :
    ∃ (T : Vec 2 ≃ₗ[ℝ] Vec 2) (c : Vec 2),
      tv (unif ((fun y => T y + c) '' B)) (unif (cube 2)) ≤ 2 * boxDist B := by
  have hlt : boxDist B < 2 * boxDist B := by linarith
  obtain ⟨T₀, hT₀⟩ := exists_lt_of_ciInf_lt hlt
  refine ⟨T₀.symm, -T₀.symm (mean (unif B)), ?_⟩
  have hQ : (fun y => T₀.symm y + -T₀.symm (mean (unif B))) ''
      ((fun x => T₀ x + mean (unif B)) '' cube 2) = cube 2 := by
    rw [image_image]
    simp only [map_add, LinearEquiv.symm_apply_apply, add_neg_cancel_right, image_id']
  have h := tv_unif_image T₀.symm (-T₀.symm (mean (unif B))) B
    ((fun x => T₀ x + mean (unif B)) '' cube 2)
  rw [hQ] at h
  rw [h]
  exact hT₀.le

/-- A planar body with small skewness and small gap is an affine image of a body near the
square, with the square almost optimal. The gap of planar bodies is bounded below. -/
theorem planar_near : (∃ M : ℝ, ∀ B : Set (Vec 2), ConvexBody B → -M ≤ bodyGap B) ∧
    ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∃ κ : ℝ, 0 < κ ∧ ∀ B : Set (Vec 2), ConvexBody B →
      bodyGap B ≤ κ → skew B ≤ κ → 0 < boxDist B →
        ∃ (T : Vec 2 ≃ₗ[ℝ] Vec 2) (c : Vec 2), NearSquare δ ((fun y => T y + c) '' B) ∧
          tv (unif ((fun y => T y + c) '' B)) (unif (cube 2)) ≤ 2 * boxDist B := by
  refine ⟨planarNear_gap_lower, fun δ hδ hδ1 => ?_⟩
  obtain ⟨κ, hκ, hsmall⟩ := planar_box_small (δ ^ 2 / 400) (by positivity)
  refine ⟨κ, hκ, fun B hB hgap hskew hpos => ?_⟩
  obtain ⟨T, c, hT⟩ := planarNearJoin_map hpos
  have hη := hsmall B hB hgap hskew
  exact ⟨T, c, planarNearJoin_nearSquare (hB.affine_image T c) hδ hδ1 (by linarith), hT⟩

end CubeMarginal
