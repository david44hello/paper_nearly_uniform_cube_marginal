-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.TvBasic
public import CubeMarginal.Core.BodiesLaw

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

private lemma distSum_one {X : Type*} [MeasureSpace X] {S : Set X}
    (hS : MeasurableSet S) :
    (∫ z, S.indicator (fun _ => (1 : ℝ)) z) = volume.real S := by
  rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_one]

private lemma distSum_unif_nonneg {X : Type*} [MeasureSpace X] (S : Set X) (z : X) :
    0 ≤ unif S z := by
  unfold unif
  by_cases hz : z ∈ S
  · rw [indicator_of_mem hz]
    exact inv_nonneg.mpr measureReal_nonneg
  · rw [indicator_of_notMem hz]

private lemma distSum_affine_body {m : ℕ} {S : Set (Vec m)} (hS : ConvexBody S)
    (T : Vec m ≃ₗ[ℝ] Vec m) (c : Vec m) :
    ConvexBody ((fun y => T y + c) '' S) := by
  let e := T.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight c)
  refine ⟨hS.compact.image e.continuous, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
    refine ⟨a • u + b • v, hS.convex hu hv ha hb hab, ?_⟩
    simp only [map_add, map_smul, smul_add]
    rw [add_add_add_comm (a • T u) (a • c) (b • T v) (b • c),
      ← add_smul, hab, one_smul]
  · change (interior (e '' S)).Nonempty
    exact (hS.interior_nonempty.image e).mono
      (interior_maximal (image_mono interior_subset) (e.isOpenMap _ isOpen_interior))

private lemma distSum_linear_body {m : ℕ} {S : Set (Vec m)} (hS : ConvexBody S)
    (T : Vec m ≃ₗ[ℝ] Vec m) : ConvexBody (T '' S) := by
  simpa using distSum_affine_body hS T 0

private lemma distSum_adjust_body {d m : ℕ} {F : Vec d → Set (Vec m)}
    {x : Vec d} (hF : ConvexBody (F x))
    (A : Vec m ≃ₗ[ℝ] Vec m) (L : Vec d →ₗ[ℝ] Vec m) :
    ConvexBody (adjust A L F x) := by
  simpa only [adjust, sub_eq_add_neg] using distSum_affine_body hF A (-(L x))

private def distSum_ref {d m : ℕ} (A B : Vec m ≃ₗ[ℝ] Vec m)
    (L : Vec d →ₗ[ℝ] Vec m) (R : Set (Vec m)) (x : Vec d) : Set (Vec m) :=
  (fun y => A.symm (B y + L x)) '' R

private lemma distSum_ref_body {d m : ℕ} (A B : Vec m ≃ₗ[ℝ] Vec m)
    (L : Vec d →ₗ[ℝ] Vec m) {R : Set (Vec m)} (hR : ConvexBody R) (x : Vec d) :
    ConvexBody (distSum_ref A B L R x) := by
  simpa only [distSum_ref, map_add, LinearEquiv.trans_apply] using
    distSum_affine_body hR (B.trans A.symm) (A.symm (L x))

private lemma distSum_factor {d m : ℕ} (A B : Vec m ≃ₗ[ℝ] Vec m)
    (L : Vec d →ₗ[ℝ] Vec m) (F : Vec d → Set (Vec m)) (R : Set (Vec m))
    (x : Vec d) :
    tv (unif (F x)) (unif (distSum_ref A B L R x)) =
      tv (unif (adjust A L F x)) (unif (B '' R)) := by
  have he : (fun y => A y + -(L x)) '' distSum_ref A B L R x = B '' R := by
    unfold distSum_ref
    rw [image_image]
    simp [Function.comp_def]
  rw [← tv_unif_image A (-(L x)) (F x) (distSum_ref A B L R x), he]
  simp only [adjust, sub_eq_add_neg]

private lemma distSum_compact_pi {ι : Type} [Fintype ι] {s : ι → ℕ}
    {C : (i : ι) → Set (Vec (s i))} (hC : ∀ i, ConvexBody (C i)) :
    IsCompact {w : Sum' s | ∀ i, w i ∈ C i} := by
  have he : {w : Sum' s | ∀ i, w i ∈ C i} = Set.pi Set.univ C := by
    ext w
    simp [Set.mem_pi]
  rw [he]
  exact isCompact_univ_pi fun i => (hC i).compact

private lemma distSum_cross_lintegral {ι : Type} [Fintype ι] {s : ι → ℕ} {k : ℕ}
    (E : Sum' s ≃ₗ[ℝ] Vec k) (f g : Vec k → ℝ≥0∞)
    (hf : Measurable f) (hg : Measurable g) :
    (∫⁻ w, f (E w)) * (∫⁻ y, g y) =
      (∫⁻ y, f y) * (∫⁻ w, g (-(E w))) := by
  have hE : Measurable (fun w => E w) :=
    E.toContinuousLinearEquiv.continuous.measurable
  have hp (y : Vec k) : (∫⁻ w, f (E w + y)) = ∫⁻ w, f (E w) := by
    simpa only [map_add, LinearEquiv.apply_symm_apply] using
      (lintegral_add_right_eq_self (μ := (volume : Measure (Sum' s)))
        (fun w => f (E w)) (E.symm y))
  have hm (y : Vec k) : (∫⁻ w, g (y - E w)) = ∫⁻ w, g (-(E w)) := by
    have heq : (fun w => g (y - E w)) =
        fun w => g (-(E (w + -(E.symm y)))) := by
      funext w
      apply congrArg g
      rw [map_add, map_neg, LinearEquiv.apply_symm_apply]
      abel
    rw [heq]
    exact lintegral_add_right_eq_self (μ := (volume : Measure (Sum' s)))
      (fun w => g (-(E w))) (-(E.symm y))
  calc
    _ = ∫⁻ y, ∫⁻ w, f (E w + y) * g y := by
      rw [← lintegral_const_mul _ hg]
      apply lintegral_congr_ae
      filter_upwards with y
      have hfm : Measurable (fun w => f (E w + y)) :=
        hf.comp (hE.add measurable_const)
      rw [lintegral_mul_const _ hfm, hp]
    _ = ∫⁻ w, ∫⁻ y, f (E w + y) * g y := by
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      exact (hf.comp ((hE.comp measurable_snd).add measurable_fst)).mul
        (hg.comp measurable_fst)
    _ = ∫⁻ w, ∫⁻ y, f y * g (y - E w) := by
      apply lintegral_congr_ae
      filter_upwards with w
      simpa only [add_sub_cancel_left] using
        (lintegral_add_left_eq_self (μ := (volume : Measure (Vec k)))
          (fun y => f y * g (y - E w)) (E w))
    _ = ∫⁻ y, ∫⁻ w, f y * g (y - E w) := by
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      exact (hf.comp measurable_snd).mul
        (hg.comp (measurable_snd.sub (hE.comp measurable_fst)))
    _ = _ := by
      rw [← lintegral_mul_const _ hf]
      apply lintegral_congr_ae
      filter_upwards with y
      have hgm : Measurable (fun w => g (y - E w)) :=
        hg.comp (measurable_const.sub hE)
      rw [lintegral_const_mul _ hgm, hm]

private lemma distSum_cross {ι : Type} [Fintype ι] {s : ι → ℕ} {k : ℕ}
    (E : Sum' s ≃ₗ[ℝ] Vec k) (f g : Vec k → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hnf : ∀ y, 0 ≤ f y) (hng : ∀ y, 0 ≤ g y) (hpos : 0 < ∫ y, g y) :
    (∫ w, f (E w)) * (∫ y, g y) = (∫ y, f y) * (∫ w, g (E w)) := by
  have hE : Measurable (fun w => E w) :=
    E.toContinuousLinearEquiv.continuous.measurable
  have aux (u : Vec k → ℝ) (hu : Measurable u) (hnu : ∀ y, 0 ≤ u y) :
      (∫ w, u (E w)) * (∫ y, g y) =
        (∫ y, u y) * (∫ w, g (-(E w))) := by
    have h := congrArg ENNReal.toReal
      (distSum_cross_lintegral E (fun y => ENNReal.ofReal (u y))
        (fun y => ENNReal.ofReal (g y)) hu.ennreal_ofReal hg.ennreal_ofReal)
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at h
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun w => hnu (E w))
          (hu.comp hE).aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hng)
          hg.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnu)
          hu.aestronglyMeasurable,
      integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun w => hng (-(E w)))
          (hg.comp hE.neg).aestronglyMeasurable]
    exact h
  have hgg := aux g hg hng
  rw [mul_comm (∫ w, g (E w))] at hgg
  have he := mul_left_cancel₀ hpos.ne' hgg
  rw [aux f hf hnf, ← he]

private lemma distSum_image_one {ι : Type} [Fintype ι] {s : ι → ℕ} {k : ℕ}
    (E : Sum' s ≃ₗ[ℝ] Vec k) (S : Set (Sum' s)) :
    (fun w => (E '' S).indicator (fun _ => (1 : ℝ)) (E w)) =
      S.indicator (fun _ => (1 : ℝ)) := by
  funext w
  by_cases hw : w ∈ S
  · rw [indicator_of_mem (mem_image_of_mem E hw), indicator_of_mem hw]
  · have hn : E w ∉ E '' S := by
      rintro ⟨v, hv, he⟩
      exact hw (E.injective he ▸ hv)
    rw [indicator_of_notMem hn, indicator_of_notMem hw]

private lemma distSum_scale {ι : Type} [Fintype ι] {s : ι → ℕ} {k : ℕ}
    (E : Sum' s ≃ₗ[ℝ] Vec k) {S : Set (Sum' s)} (hS : IsCompact S)
    (hES : ConvexBody (E '' S)) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : Vec k → ℝ, Measurable f → (∀ y, 0 ≤ f y) →
      (∫ w, f (E w)) = c * ∫ y, f y := by
  have hE : Continuous (fun w => E w) := E.toContinuousLinearEquiv.continuous
  have hpos : 0 < volume.real S := by
    have ho : IsOpen (E ⁻¹' interior (E '' S)) := isOpen_interior.preimage hE
    have hn : (E ⁻¹' interior (E '' S)).Nonempty := by
      obtain ⟨y, hy⟩ := hES.interior_nonempty
      exact ⟨E.symm y, by simpa using hy⟩
    have hs : E ⁻¹' interior (E '' S) ⊆ S := by
      intro w hw
      obtain ⟨v, hv, he⟩ := (show E w ∈ E '' S from interior_subset hw)
      exact E.injective he ▸ hv
    have hv : 0 < volume S :=
      lt_of_lt_of_le (ho.measure_pos volume hn) (measure_mono hs)
    exact ENNReal.toReal_pos hv.ne' hS.measure_lt_top.ne
  have hpos' := (unif_facts hES).1
  refine ⟨volume.real S / volume.real (E '' S), div_pos hpos hpos', ?_⟩
  intro f hf hnf
  have hc := distSum_cross E f ((E '' S).indicator (fun _ => (1 : ℝ))) hf
    (measurable_const.indicator hES.compact.measurableSet) hnf
    (by
      intro y
      by_cases hy : y ∈ E '' S
      · rw [indicator_of_mem hy]
        norm_num
      · rw [indicator_of_notMem hy])
    (by
      rw [distSum_one hES.compact.measurableSet]
      exact hpos')
  rw [distSum_one hES.compact.measurableSet, distSum_image_one,
    distSum_one hS.measurableSet] at hc
  rw [div_mul_eq_mul_div, eq_div_iff hpos'.ne', mul_comm (volume.real S)]
  exact hc

private lemma distSum_image_tv {ι : Type} [Fintype ι] {s : ι → ℕ} {k : ℕ}
    (E : Sum' s ≃ₗ[ℝ] Vec k) {S U : Set (Sum' s)}
    (hS : IsCompact S) (hU : IsCompact U) (hES : ConvexBody (E '' S)) :
    tv (unif (E '' S)) (unif (E '' U)) = tv (unif S) (unif U) := by
  have hE : Continuous (fun w => E w) := E.toContinuousLinearEquiv.continuous
  obtain ⟨c, hc, hscale⟩ := distSum_scale E hS hES
  have hv (Z : Set (Sum' s)) (hZ : IsCompact Z) :
      volume.real Z = c * volume.real (E '' Z) := by
    have hm := (hZ.image hE).measurableSet
    have ht := hscale ((E '' Z).indicator (fun _ => (1 : ℝ)))
      (measurable_const.indicator hm)
      (by
        intro y
        by_cases hy : y ∈ E '' Z
        · rw [indicator_of_mem hy]
          norm_num
        · rw [indicator_of_notMem hy])
    rw [distSum_image_one, distSum_one hZ.measurableSet, distSum_one hm] at ht
    exact ht
  have hu (Z : Set (Sum' s)) (hZ : IsCompact Z) (w : Sum' s) :
      unif (E '' Z) (E w) = c * unif Z w := by
    unfold unif
    by_cases hw : w ∈ Z
    · rw [indicator_of_mem (mem_image_of_mem E hw), indicator_of_mem hw,
        hv Z hZ, mul_inv, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    · have hn : E w ∉ E '' Z := by
        rintro ⟨v, hv', he⟩
        exact hw (E.injective he ▸ hv')
      rw [indicator_of_notMem hn, indicator_of_notMem hw, mul_zero]
  have hmS : Measurable (unif (E '' S)) :=
    measurable_const.indicator (hS.image hE).measurableSet
  have hmU : Measurable (unif (E '' U)) :=
    measurable_const.indicator (hU.image hE).measurableSet
  have ht := hscale (fun y => |unif (E '' S) y - unif (E '' U) y|)
    (hmS.sub hmU).abs (fun _ => abs_nonneg _)
  have heq :
      (fun w => |unif (E '' S) (E w) - unif (E '' U) (E w)|) =
        fun w => c * |unif S w - unif U w| := by
    funext w
    rw [hu S hS, hu U hU, ← mul_sub, abs_mul, abs_of_pos hc]
  rw [heq, integral_const_mul] at ht
  unfold tv
  exact congrArg (fun a : ℝ => a / 2) (mul_left_cancel₀ hc.ne' ht.symm)

private lemma distSum_cube (d : ℕ) :
    IsCompact (cube d) ∧ volume.real (cube d) = (2 : ℝ) ^ d ∧
      (∀ᵐ x ∂volume.restrict (cube d), x ∈ openCube d) := by
  have hclosed :
      cube d = Set.pi Set.univ (fun _ : Fin d => Icc (-1 : ℝ) 1) := by
    ext x
    simp only [cube, Set.mem_setOf_eq, Set.mem_pi, Set.mem_univ, true_implies,
      Set.mem_Icc, abs_le]
  have hopen :
      openCube d = Set.pi Set.univ (fun _ : Fin d => Ioo (-1 : ℝ) 1) := by
    ext x
    simp [openCube, Set.mem_pi, abs_lt]
  have hcomp : IsCompact (cube d) := by
    rw [hclosed]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have hmc : volume (cube d) = (2 : ℝ≥0∞) ^ d := by
    rw [hclosed]
    change Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) _ = _
    rw [Measure.pi_pi]
    norm_num [Real.volume_Icc]
  have hmo : volume (openCube d) = (2 : ℝ≥0∞) ^ d := by
    rw [hopen]
    change Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) _ = _
    rw [Measure.pi_pi]
    norm_num [Real.volume_Ioo]
  have hm : MeasurableSet (openCube d) := by
    simp only [openCube, setOf_forall]
    exact MeasurableSet.iInter fun i =>
      measurableSet_lt (measurable_pi_apply i).abs measurable_const
  have hsub : openCube d ⊆ cube d := fun _ hx i => (hx i).le
  have hfin : volume (openCube d) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hsub) hcomp.measure_lt_top).ne
  refine ⟨hcomp, ?_, ?_⟩
  · change (volume (cube d)).toReal = _
    rw [hmc, ENNReal.toReal_pow]
    norm_num
  · rw [ae_iff]
    change volume.restrict (cube d) (openCube d)ᶜ = 0
    rw [Measure.restrict_apply hm.compl, inter_comm]
    change volume (cube d \ openCube d) = 0
    rw [measure_diff hsub hm.nullMeasurableSet hfin, hmc, hmo, tsub_self]

private lemma distSum_expect {d : ℕ} (f : Vec d → ℝ) :
    (∫ x, f x ∂cubeProb d) = ((2 : ℝ) ^ d)⁻¹ * ∫ x in cube d, f x := by
  rw [cubeProb, integral_smul_measure, smul_eq_mul]
  simp [ENNReal.toReal_inv, ENNReal.toReal_pow]

private lemma distSum_section_meas {d m : ℕ} {J : Set (Vec d × Vec m)}
    (hJ : MeasurableSet J) (x : Vec d) : MeasurableSet (fiberSet J x) := by
  exact hJ.preimage
    (show Measurable (fun y : Vec m => (x, y)) from
      measurable_const.prodMk measurable_id)

private lemma distSum_section_one {d m : ℕ} {J : Set (Vec d × Vec m)}
    (hJ : MeasurableSet J) (x : Vec d) :
    (∫ y, J.indicator (fun _ => (1 : ℝ)) (x, y)) = volume.real (fiberSet J x) := by
  have he :
      (fun y => J.indicator (fun _ => (1 : ℝ)) (x, y)) =
        (fiberSet J x).indicator (fun _ => (1 : ℝ)) := by
    funext y
    by_cases hy : (x, y) ∈ J <;> simp [fiberSet, hy]
  rw [he, distSum_one (distSum_section_meas hJ x)]

private lemma distSum_meas_integral {d m : ℕ} {f : Vec d × Vec m → ℝ}
    (hf : Measurable f) : Measurable (fun x => ∫ y, f (x, y)) := by
  first
  | exact hf.stronglyMeasurable.integral_prod_right'.measurable
  | exact hf.stronglyMeasurable.integral_prod_left'.measurable
  | exact (StronglyMeasurable.integral_prod_right (f := fun x y => f (x, y))
      hf.stronglyMeasurable).measurable
  | exact (StronglyMeasurable.integral_prod_left (f := fun x y => f (x, y))
      hf.stronglyMeasurable).measurable

private lemma distSum_tv_meas {d m : ℕ} {J : Set (Vec d × Vec m)}
    {S : Set (Vec m)} (hJ : MeasurableSet J) (hS : MeasurableSet S) :
    Measurable (fun x => tv (unif (fiberSet J x)) (unif S)) := by
  have hv : Measurable (fun x => volume.real (fiberSet J x)) := by
    have he : (fun x => volume.real (fiberSet J x)) =
        fun x => ∫ y, J.indicator (fun _ => (1 : ℝ)) (x, y) :=
      funext fun x => (distSum_section_one hJ x).symm
    rw [he]
    exact distSum_meas_integral (measurable_const.indicator hJ)
  have hu : Measurable (fun z : Vec d × Vec m => unif (fiberSet J z.1) z.2) := by
    have he : (fun z : Vec d × Vec m => unif (fiberSet J z.1) z.2) =
        J.indicator (fun z => (volume.real (fiberSet J z.1))⁻¹) := by
      funext z
      by_cases hz : z ∈ J <;> simp [unif, fiberSet, hz]
    rw [he]
    exact (hv.comp measurable_fst).inv.indicator hJ
  have hs : Measurable (unif S) := measurable_const.indicator hS
  have hm : Measurable
      (fun z : Vec d × Vec m => |unif (fiberSet J z.1) z.2 - unif S z.2|) :=
    (hu.sub (hs.comp measurable_snd)).abs
  exact (distSum_meas_integral hm).div_const 2

private lemma distSum_projection {d k : ℕ} {K : Set (Vec d × Vec k)}
    (hK : IsCompact K) {ι : Type} [Fintype ι] {s : ι → ℕ}
    {E : Sum' s ≃ₗ[ℝ] Vec k} {F : (i : ι) → Vec d → Set (Vec (s i))}
    (hP : ProductSections K s E F) (hF : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x))
    (i : ι) (A : Vec (s i) ≃ₗ[ℝ] Vec (s i)) (L : Vec d →ₗ[ℝ] Vec (s i)) :
    ∃ J : Set (Vec d × Vec (s i)), IsCompact J ∧
      ∀ x ∈ openCube d, fiberSet J x = adjust A L (F i) x := by
  classical
  let φ : Vec d × Vec k → Vec d × Vec (s i) :=
    fun z => (z.1, A (E.symm z.2 i) - L z.1)
  have he : Continuous (fun y => E.symm y) :=
    E.symm.toContinuousLinearEquiv.continuous
  have ha : Continuous (fun y => A y) := A.toContinuousLinearEquiv.continuous
  have hl : Continuous (fun x => L x) := L.continuous_of_finiteDimensional
  have hφ : Continuous φ := by
    exact continuous_fst.prodMk
      ((ha.comp ((continuous_apply i).comp (he.comp continuous_snd))).sub
        (hl.comp continuous_fst))
  refine ⟨φ '' K, hK.image hφ, ?_⟩
  intro x hx
  ext y
  constructor
  · rintro ⟨⟨a, b⟩, hab, heq⟩
    have hax : a = x := congrArg Prod.fst heq
    subst a
    have hb : b ∈ fiberSet K x := hab
    rw [hP x hx] at hb
    obtain ⟨w, hw, rfl⟩ := hb
    refine ⟨w i, hw i, ?_⟩
    have hy := congrArg Prod.snd heq
    simpa [φ] using hy
  · rintro ⟨u, hu, rfl⟩
    have hn : ∀ j, (F j x).Nonempty := fun j =>
      (hF x hx j).interior_nonempty.mono interior_subset
    choose w hw using hn
    let v : Sum' s := Function.update w i u
    have hv : ∀ j, v j ∈ F j x := by
      intro j
      by_cases hj : j = i
      · subst j
        simpa [v] using hu
      · simpa [v, hj] using hw j
    have hk : E v ∈ fiberSet K x := by
      rw [hP x hx]
      exact ⟨v, hv, rfl⟩
    refine ⟨(x, E v), hk, ?_⟩
    simp [φ, v]

private lemma distSum_factor_integrable {d k : ℕ} {K : Set (Vec d × Vec k)}
    (hK : IsCompact K) {ι : Type} [Fintype ι] {s : ι → ℕ}
    {E : Sum' s ≃ₗ[ℝ] Vec k} {F : (i : ι) → Vec d → Set (Vec (s i))}
    (hP : ProductSections K s E F) (hF : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x))
    (i : ι) (A B : Vec (s i) ≃ₗ[ℝ] Vec (s i)) (L : Vec d →ₗ[ℝ] Vec (s i))
    {R : Set (Vec (s i))} (hR : ConvexBody R) :
    Integrable (fun x => tv (unif (adjust A L (F i) x)) (unif (B '' R)))
      (volume.restrict (cube d)) := by
  obtain ⟨J, hJ, he⟩ := distSum_projection hK hP hF i A L
  obtain ⟨hQ, _, hae⟩ := distSum_cube d
  have hb := distSum_linear_body hR B
  let μ := (volume : Measure (Vec d)).restrict (cube d)
  haveI : IsFiniteMeasure μ := by
    constructor
    dsimp [μ]
    rw [Measure.restrict_apply_univ]
    exact hQ.measure_lt_top
  have hm : AEStronglyMeasurable
      (fun x => tv (unif (adjust A L (F i) x)) (unif (B '' R))) μ := by
    apply (distSum_tv_meas hJ.measurableSet hb.compact.measurableSet).aestronglyMeasurable.congr
    filter_upwards [hae] with x hx
    rw [he x hx]
  refine (integrable_const (μ := μ) (1 : ℝ)).mono' hm ?_
  filter_upwards [hae] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (tv_nonneg _ _)]
  exact tv_unif_le_one (distSum_adjust_body (hF x hx i) A L) hb

private lemma distSum_equiv {d k : ℕ} {ι : Type} [Fintype ι] {s : ι → ℕ}
    (E : Sum' s ≃ₗ[ℝ] Vec k)
    (A B : (i : ι) → Vec (s i) ≃ₗ[ℝ] Vec (s i))
    (L : (i : ι) → Vec d →ₗ[ℝ] Vec (s i)) :
    ∃ T : (Vec d × Sum' s) ≃ₗ[ℝ] (Vec d × Vec k),
      ∀ x w, T (x, w) = (x, E (fun i => (A i).symm (B i (w i) + L i x))) := by
  let T : (Vec d × Sum' s) ≃ₗ[ℝ] (Vec d × Vec k) :=
    { toFun := fun z => (z.1, E (fun i => (A i).symm (B i (z.2 i) + L i z.1)))
      invFun := fun z =>
        (z.1, fun i => (B i).symm (A i (E.symm z.2 i) - L i z.1))
      left_inv := by
        rintro ⟨x, w⟩
        simp
      right_inv := by
        rintro ⟨x, y⟩
        simp
      map_add' := by
        rintro ⟨x, u⟩ ⟨y, v⟩
        apply Prod.ext
        · rfl
        · change E (fun i => (A i).symm (B i (u i + v i) + L i (x + y))) =
            E (fun i => (A i).symm (B i (u i) + L i x)) +
              E (fun i => (A i).symm (B i (v i) + L i y))
          rw [← map_add]
          apply congrArg E
          funext i
          simp only [Pi.add_apply, map_add]
          abel
      map_smul' := by
        rintro a ⟨x, w⟩
        apply Prod.ext
        · rfl
        · change E (fun i => (A i).symm (B i (a • w i) + L i (a • x))) =
            a • E (fun i => (A i).symm (B i (w i) + L i x))
          rw [← map_smul]
          apply congrArg E
          funext i
          simp only [Pi.smul_apply, map_smul, smul_add, map_add] }
  exact ⟨T, fun _ _ => rfl⟩

private lemma distSum_translate_volume {k : ℕ} {S U : Set (Vec k)}
    (hS : MeasurableSet S) (hU : MeasurableSet U) (b : Vec k)
    (he : ∀ y, y ∈ S ↔ y - b ∈ U) : volume.real S = volume.real U := by
  have hfun : S.indicator (fun _ => (1 : ℝ)) =
      fun y => U.indicator (fun _ => (1 : ℝ)) (y - b) := by
    funext y
    by_cases hy : y ∈ S
    · rw [indicator_of_mem hy, indicator_of_mem ((he y).mp hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem (mt (he y).mpr hy)]
  rw [← distSum_one hS, hfun, ← distSum_one hU]
  have ht := LogConcaveEntropy278.Affine.integral_transform
    (LinearEquiv.refl ℝ (Vec k)) b (U.indicator (fun _ => (1 : ℝ)))
  rw [LogConcaveEntropy278.Affine.transform_refl] at ht
  exact ht

private lemma distSum_candidate {d k : ℕ} {ι : Type} [Fintype ι] {s : ι → ℕ}
    (E : Sum' s ≃ₗ[ℝ] Vec k)
    (A B : (i : ι) → Vec (s i) ≃ₗ[ℝ] Vec (s i))
    (L : (i : ι) → Vec d →ₗ[ℝ] Vec (s i))
    {R : (i : ι) → Set (Vec (s i))} (hR : ∀ i, ConvexBody (R i)) :
    ∃ T : (Vec d × Sum' s) ≃ₗ[ℝ] (Vec d × Vec k),
      let D := T '' {w | w.1 ∈ cube d ∧ ∀ i, w.2 i ∈ R i}
      IsCompact D ∧
      (∀ x ∉ cube d, fiberSet D x = ∅) ∧
      (∀ x ∈ cube d, fiberSet D x =
        E '' {w | ∀ i, w i ∈ distSum_ref (A i) (B i) (L i) (R i) x}) ∧
      (∀ x ∈ cube d, volume.real (fiberSet D x) = volume.real (fiberSet D 0)) := by
  classical
  obtain ⟨T, hT⟩ := distSum_equiv E A B L
  let D := T '' {w | w.1 ∈ cube d ∧ ∀ i, w.2 i ∈ R i}
  let P : Vec d → Sum' s → Vec k :=
    fun x w => E (fun i => (A i).symm (B i (w i) + L i x))
  have hD : IsCompact D := by
    have hc : IsCompact (cube d ×ˢ {w : Sum' s | ∀ i, w i ∈ R i}) :=
      (distSum_cube d).1.prod (distSum_compact_pi hR)
    exact hc.image T.toContinuousLinearEquiv.continuous
  have hmem (x : Vec d) (y : Vec k) :
      y ∈ fiberSet D x ↔
        x ∈ cube d ∧ ∃ w : Sum' s, (∀ i, w i ∈ R i) ∧ P x w = y := by
    constructor
    · rintro ⟨⟨a, w⟩, ⟨ha, hw⟩, he⟩
      rw [hT] at he
      have hax : a = x := congrArg Prod.fst he
      subst a
      exact ⟨ha, w, hw, congrArg Prod.snd he⟩
    · rintro ⟨hx, w, hw, rfl⟩
      exact ⟨(x, w), ⟨hx, hw⟩, hT x w⟩
  have hsec (x : Vec d) (hx : x ∈ cube d) :
      fiberSet D x =
        E '' {w | ∀ i, w i ∈ distSum_ref (A i) (B i) (L i) (R i) x} := by
    ext y
    rw [hmem]
    constructor
    · rintro ⟨_, w, hw, rfl⟩
      exact ⟨fun i => (A i).symm (B i (w i) + L i x),
        fun i => ⟨w i, hw i, rfl⟩, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      change ∀ i, ∃ u ∈ R i, (A i).symm (B i u + L i x) = w i at hw
      choose u hu heu using hw
      exact ⟨hx, u, hu, congrArg E (funext heu)⟩
  refine ⟨T, hD, ?_, hsec, ?_⟩
  · intro x hx
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro y hy
    exact hx ((hmem x y).mp hy).1
  · intro x hx
    let b : Vec k := E (fun i => (A i).symm (L i x))
    have h0 : (0 : Vec d) ∈ cube d := by simp [cube]
    have hp (w : Sum' s) : P x w - b = P 0 w := by
      dsimp only [P, b]
      rw [← map_sub]
      apply congrArg E
      funext i
      simp
    apply distSum_translate_volume (distSum_section_meas hD.measurableSet x)
      (distSum_section_meas hD.measurableSet 0) b
    intro y
    rw [hmem, hmem]
    constructor
    · rintro ⟨_, w, hw, rfl⟩
      exact ⟨h0, w, hw, (hp w).symm⟩
    · rintro ⟨_, w, hw, he⟩
      refine ⟨hx, w, hw, ?_⟩
      have he' : P x w - b = y - b := (hp w).trans he
      simpa only [sub_add_cancel] using congrArg (fun z => z + b) he'

private lemma distSum_integrable_indicator {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasureSpace X] [BorelSpace X]
    [IsLocallyFiniteMeasure (volume : Measure X)] {S : Set X} (hS : IsCompact S)
    (a : ℝ) : Integrable (S.indicator (fun _ => a)) := by
  have hi : IntegrableOn (fun _ : X => a) S volume :=
    continuousOn_const.integrableOn_compact hS
  exact (integrable_indicator_iff hS.measurableSet).mpr hi

private lemma distSum_volume {d k : ℕ} {D : Set (Vec d × Vec k)}
    (hD : IsCompact D) (hout : ∀ x ∉ cube d, fiberSet D x = ∅)
    (hvol : ∀ x ∈ cube d, volume.real (fiberSet D x) = volume.real (fiberSet D 0)) :
    volume.real D = (2 : ℝ) ^ d * volume.real (fiberSet D 0) := by
  have hi : Integrable (D.indicator (fun _ => (1 : ℝ))) (volume.prod volume) :=
    distSum_integrable_indicator hD 1
  have he :
      (fun x => ∫ y, D.indicator (fun _ => (1 : ℝ)) (x, y)) =
        (cube d).indicator (fun _ => volume.real (fiberSet D 0)) := by
    funext x
    rw [distSum_section_one hD.measurableSet]
    by_cases hx : x ∈ cube d
    · rw [indicator_of_mem hx, hvol x hx]
    · rw [indicator_of_notMem hx, hout x hx]
      simp
  calc
    _ = ∫ z, D.indicator (fun _ => (1 : ℝ)) z ∂volume.prod volume :=
      (distSum_one hD.measurableSet).symm
    _ = ∫ x, ∫ y, D.indicator (fun _ => (1 : ℝ)) (x, y) :=
      integral_prod _ hi
    _ = _ := by
      rw [he, integral_indicator (distSum_cube d).1.measurableSet,
        setIntegral_const, smul_eq_mul, (distSum_cube d).2.1]

private lemma distSum_unif_section {d k : ℕ} {D : Set (Vec d × Vec k)}
    (hD : IsCompact D) (hout : ∀ x ∉ cube d, fiberSet D x = ∅)
    (hvol : ∀ x ∈ cube d, volume.real (fiberSet D x) = volume.real (fiberSet D 0))
    (x : Vec d) (hx : x ∈ cube d) (y : Vec k) :
    unif D (x, y) = ((2 : ℝ) ^ d)⁻¹ * unif (fiberSet D x) y := by
  unfold unif
  by_cases hy : (x, y) ∈ D
  · have hy' : y ∈ fiberSet D x := hy
    rw [indicator_of_mem hy, indicator_of_mem hy',
      distSum_volume hD hout hvol, hvol x hx, mul_inv]
  · have hy' : y ∉ fiberSet D x := hy
    rw [indicator_of_notMem hy, indicator_of_notMem hy', mul_zero]

private lemma distSum_slice {k : ℕ} {f g p q : Vec k → ℝ} {b r : ℝ}
    (hb : 0 ≤ b) (hf : Integrable f) (hg : Integrable g)
    (hn : ∀ y, 0 ≤ f y) (hm : (∫ y, f y) = 1)
    (hp : ∀ y, p y = b * (r * f y)) (hq : ∀ y, q y = b * g y) :
    tv p q ≤ b * (|r - 1| + tv f g) := by
  have hi : Integrable (fun y => |r - 1| * f y + |f y - g y|) :=
    (hf.const_mul _).add (hf.sub hg).abs
  have hle : (∫ y, |p y - q y|) ≤
      ∫ y, b * (|r - 1| * f y + |f y - g y|) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
      (hi.const_mul b) ?_
    filter_upwards with y
    calc
      |p y - q y| = |b * ((r - 1) * f y + (f y - g y))| := by
        rw [hp, hq]
        congr 1
        ring
      _ ≤ b * (|r - 1| * f y + |f y - g y|) := by
        rw [abs_mul, abs_of_nonneg hb]
        apply mul_le_mul_of_nonneg_left _ hb
        simpa only [abs_mul, abs_of_nonneg (hn y)] using
          abs_add_le ((r - 1) * f y) (f y - g y)
  have hdiff : Integrable (fun y => |f y - g y|) := (hf.sub hg).abs
  have hfirst : Integrable (fun y => |r - 1| * f y) := hf.const_mul _
  rw [integral_const_mul, integral_add hfirst hdiff,
    integral_const_mul, hm, mul_one] at hle
  unfold tv
  linarith only [hle, mul_nonneg hb (abs_nonneg (r - 1))]

private lemma distSum_weighted_integrable {d k : ℕ} {K : Set (Vec d × Vec k)}
    {V : Vec d → ℝ} (hd : 1 ≤ d) (hk : 1 ≤ k) (h : BodyData K V) :
    Integrable (weighted K V) (volume.prod volume) := by
  have hm : (∫ z, weighted K V z ∂volume.prod volume) = 1 :=
    (weighted_spec hd hk h).1.mass
  by_contra hn
  rw [integral_undef hn] at hm
  exact zero_ne_one hm

private lemma distSum_rel_integrable {d k : ℕ} {K : Set (Vec d × Vec k)}
    {V : Vec d → ℝ} (hd : 1 ≤ d) (hk : 1 ≤ k) (h : BodyData K V) :
    Integrable (fun x => |relDensity (weighted K V) x - 1|)
      (volume.restrict (cube d)) := by
  have hp := distSum_weighted_integrable hd hk h
  have hm : (∫ x, marginal (weighted K V) x) = 1 := by
    change (∫ x, ∫ y, weighted K V (x, y)) = 1
    rw [← integral_prod _ hp]
    exact (weighted_spec hd hk h).1.mass
  have hi : Integrable (marginal (weighted K V)) := by
    by_contra hn
    rw [integral_undef hn] at hm
    exact zero_ne_one hm
  haveI : IsFiniteMeasure ((volume : Measure (Vec d)).restrict (cube d)) := by
    constructor
    rw [Measure.restrict_apply_univ]
    exact (distSum_cube d).1.measure_lt_top
  exact ((hi.restrict.const_mul ((2 : ℝ) ^ d)).sub (integrable_const 1)).abs

private lemma distSum_joint_integral {d k : ℕ} {K D : Set (Vec d × Vec k)}
    {V : Vec d → ℝ} (hd : 1 ≤ d) (hk : 1 ≤ k) (h : BodyData K V)
    (hD : IsCompact D) (hout : ∀ x ∉ cube d, fiberSet D x = ∅) :
    tv (weighted K V) (unif D) =
      ∫ x in cube d, tv (fun y => weighted K V (x, y)) (fun y => unif D (x, y)) := by
  have hp := distSum_weighted_integrable hd hk h
  have hq : Integrable (unif D) (volume.prod volume) :=
    distSum_integrable_indicator hD _
  let a : Vec d → ℝ := fun x => ∫ y, |weighted K V (x, y) - unif D (x, y)|
  have ha (x : Vec d) (hx : x ∉ cube d) : a x = 0 := by
    have hx' : x ∉ openCube d := fun hx' => hx (fun i => (hx' i).le)
    have hp0 (y : Vec k) : weighted K V (x, y) = 0 := by
      have hn : (x, y) ∉ {z | z ∈ K ∧ z.1 ∈ openCube d} :=
        fun hz => hx' hz.2
      unfold weighted rawWeight
      rw [indicator_of_notMem hn, zero_div]
    have hq0 (y : Vec k) : unif D (x, y) = 0 := by
      have hn : (x, y) ∉ D := by
        intro hy
        have hy' : y ∈ fiberSet D x := hy
        rw [hout x hx] at hy'
        exact hy'
      exact indicator_of_notMem hn _
    simp [a, hp0, hq0]
  have he : (∫ x, a x) = ∫ x in cube d, a x := by
    rw [← integral_indicator (distSum_cube d).1.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ cube d
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx, ha x hx]
  change (∫ z, |weighted K V z - unif D z| ∂volume.prod volume) / 2 =
    ∫ x in cube d, a x / 2
  have hdiff : Integrable (fun z => |weighted K V z - unif D z|)
      (volume.prod volume) := (hp.sub hq).abs
  rw [integral_prod _ hdiff]
  change (∫ x, a x) / 2 = ∫ x in cube d, a x / 2
  simp only [div_eq_mul_inv, integral_mul_const, he]

private lemma distSum_joint {d k : ℕ} {K D : Set (Vec d × Vec k)}
    {V : Vec d → ℝ} (hd : 1 ≤ d) (hk : 1 ≤ k) (h : BodyData K V)
    (hD : IsCompact D) (hout : ∀ x ∉ cube d, fiberSet D x = ∅)
    (hvol : ∀ x ∈ cube d, volume.real (fiberSet D x) = volume.real (fiberSet D 0))
    (hc : ∀ x ∈ cube d, IsCompact (fiberSet D x))
    (u : Vec d → ℝ) (hu : Integrable u (volume.restrict (cube d)))
    (hle : ∀ x ∈ openCube d,
      tv (unif (fiberSet K x)) (unif (fiberSet D x)) ≤ u x) :
    tv (weighted K V) (unif D) ≤
      (∫ x, |relDensity (weighted K V) x - 1| ∂cubeProb d) +
        ∫ x, u x ∂cubeProb d := by
  obtain ⟨_, hb, hf, _⟩ := weighted_spec hd hk h
  have hr := distSum_rel_integrable hd hk h
  have hb' : 0 ≤ ((2 : ℝ) ^ d)⁻¹ := by positivity
  rw [distSum_joint_integral hd hk h hD hout, distSum_expect, distSum_expect,
    ← mul_add, ← integral_add hr hu, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => tv_nonneg _ _)
    ((hr.add hu).const_mul _) ?_
  filter_upwards [(distSum_cube d).2.2] with x hx
  have hx' : x ∈ cube d := fun i => (hx i).le
  obtain ⟨hfx, hfe⟩ := hf x hx
  obtain ⟨_, _, hfi, hfm⟩ := unif_facts hfx
  have hgi : Integrable (unif (fiberSet D x)) :=
    distSum_integrable_indicator (hc x hx') _
  have hp (y : Vec k) :
      weighted K V (x, y) =
        ((2 : ℝ) ^ d)⁻¹ * (relDensity (weighted K V) x * unif (fiberSet K x) y) := by
    have hy := congrFun hfe y
    change weighted K V (x, y) / marginal (weighted K V) x =
      unif (fiberSet K x) y at hy
    have hm := (hb.positive x hx).ne'
    have ht : (2 : ℝ) ^ d ≠ 0 := by positivity
    rw [← hy, relDensity]
    field_simp
  exact (distSum_slice hb' hfi hgi (distSum_unif_nonneg _) hfm hp
    (distSum_unif_section hD hout hvol x hx')).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hle x hx) _) hb')

private lemma distSum_inf {d k : ℕ} (p : Vec d × Vec k → ℝ)
    {ι : Type} [Fintype ι] {s : ι → ℕ} (R : (i : ι) → Set (Vec (s i)))
    (T : (Vec d × Sum' s) ≃ₗ[ℝ] (Vec d × Vec k)) :
    distImages p s R ≤ tv p (unif (T '' {w | w.1 ∈ cube d ∧ ∀ i, w.2 i ∈ R i})) := by
  unfold distImages
  apply ciInf_le
  refine ⟨0, ?_⟩
  rintro _ ⟨U, rfl⟩
  exact tv_nonneg _ _

/-- The distance to the linear images of a product is at most the sum of the distances of the
base law and of all factors, after any linear changes and shears of the factors. -/
theorem dist_le_sum {d k : ℕ} {K : Set (Vec d × Vec k)} {V : Vec d → ℝ} (hd : 1 ≤ d)
    (hk : 1 ≤ k) (h : BodyData K V) {ι : Type} [Fintype ι] {s : ι → ℕ}
    {E : Sum' s ≃ₗ[ℝ] Vec k} {F : (i : ι) → Vec d → Set (Vec (s i))}
    (hP : ProductSections K s E F) (hF : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x))
    (A B : (i : ι) → Vec (s i) ≃ₗ[ℝ] Vec (s i)) (L : (i : ι) → Vec d →ₗ[ℝ] Vec (s i))
    {R : (i : ι) → Set (Vec (s i))} (hR : ∀ i, ConvexBody (R i)) :
    distImages (weighted K V) s R ≤
      (∫ x, |relDensity (weighted K V) x - 1| ∂cubeProb d) +
        ∑ i, ∫ x, tv (unif (adjust (A i) (L i) (F i) x)) (unif (B i '' R i)) ∂cubeProb d := by
  classical
  obtain ⟨T, hD, hout, hsec, hvol⟩ := distSum_candidate E A B L hR
  let D := T '' {w | w.1 ∈ cube d ∧ ∀ i, w.2 i ∈ R i}
  let G : Vec d → (i : ι) → Set (Vec (s i)) :=
    fun x i => distSum_ref (A i) (B i) (L i) (R i) x
  let u : ι → Vec d → ℝ := fun i x =>
    tv (unif (adjust (A i) (L i) (F i) x)) (unif (B i '' R i))
  have hG (x : Vec d) (i : ι) : ConvexBody (G x i) :=
    distSum_ref_body (A i) (B i) (L i) (hR i) x
  have hu (i : ι) : Integrable (u i) (volume.restrict (cube d)) :=
    distSum_factor_integrable h.body.compact hP hF i (A i) (B i) (L i) (hR i)
  have hus : Integrable (fun x => ∑ i, u i x) (volume.restrict (cube d)) := by
    exact integrable_finsetSum _ (fun i _ => hu i)
  have hsum : (∫ x, ∑ i, u i x ∂cubeProb d) =
      ∑ i, ∫ x, u i x ∂cubeProb d := by
    simp only [distSum_expect]
    rw [integral_finsetSum _ (fun i _ => hu i), Finset.mul_sum]
  have hc (x : Vec d) (hx : x ∈ cube d) : IsCompact (fiberSet D x) := by
    rw [hsec x hx]
    exact (distSum_compact_pi (hG x)).image E.toContinuousLinearEquiv.continuous
  have hle (x : Vec d) (hx : x ∈ openCube d) :
      tv (unif (fiberSet K x)) (unif (fiberSet D x)) ≤ ∑ i, u i x := by
    have hx' : x ∈ cube d := fun i => (hx i).le
    have he : ConvexBody (E '' {w | ∀ i, w i ∈ F i x}) := by
      rw [← hP x hx]
      exact ((weighted_spec hd hk h).2.2.1 x hx).1
    rw [hP x hx, hsec x hx',
      distSum_image_tv E (distSum_compact_pi (hF x hx)) (distSum_compact_pi (hG x)) he]
    refine (tv_unif_pi (hF x hx) (hG x)).trans ?_
    apply Finset.sum_le_sum
    intro i _
    exact (distSum_factor (A i) (B i) (L i) (F i) (R i) x).le
  have hj := distSum_joint hd hk h hD hout hvol hc (fun x => ∑ i, u i x) hus hle
  rw [hsum] at hj
  exact (distSum_inf (weighted K V) R T).trans hj

end CubeMarginal
