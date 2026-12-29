-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Core.KernelChainDefs
public import CubeMarginal.Core.KernelSegLaw
public import CubeMarginal.Core.KernelSegGap
public import CubeMarginal.Core.KernelJoin

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CubeMarginal

/-! ## The family of intervals -/

private abbrev kernelLineLaw_I := Unit ⊕ (ℕ ⊕ ℕ)

private def kernelLineLaw_lo : kernelLineLaw_I → ℝ
  | .inl _ => -chainPoint 1
  | .inr (.inl j) => chainPoint j
  | .inr (.inr j) => -chainPoint (j + 2)

private def kernelLineLaw_hi : kernelLineLaw_I → ℝ
  | .inl _ => chainPoint 1
  | .inr (.inl j) => chainPoint (j + 2)
  | .inr (.inr j) => -chainPoint j

private def kernelLineLaw_mix : Measure (Four ℝ) :=
  Measure.sum fun i : kernelLineLaw_I =>
    ENNReal.ofReal ((kernelLineLaw_hi i - kernelLineLaw_lo i) / 4) •
      segLaw (kernelLineLaw_lo i) (kernelLineLaw_hi i)

private lemma kernelLineLaw_sum3 {α : Type*} [MeasurableSpace α]
    (m : kernelLineLaw_I → Measure α) :
    Measure.sum m = m (.inl ()) + Measure.sum (fun j => m (.inr (.inl j))) +
      Measure.sum (fun j => m (.inr (.inr j))) := by
  ext s hs
  rw [Measure.add_apply, Measure.add_apply, Measure.sum_apply _ hs, Measure.sum_apply _ hs,
    Measure.sum_apply _ hs,
    Summable.tsum_sum (f := fun i => m i s) ENNReal.summable ENNReal.summable,
    Summable.tsum_sum (f := fun i => m (.inr i) s) ENNReal.summable ENNReal.summable,
    tsum_fintype]
  simp [add_assoc]

private lemma kernelLineLaw_eq : lineLaw =
    (2 : ℝ≥0∞)⁻¹ • (unitProb.map fun x => ((x, x, x, x) : Four ℝ)) +
      (2 : ℝ≥0∞)⁻¹ • kernelLineLaw_mix := by
  have h1 : (chainPoint 1 - -chainPoint 1) / 4 = chainPoint 1 / 2 := by ring
  have h2 : ∀ j, (-chainPoint j - -chainPoint (j + 2)) / 4 =
      (chainPoint (j + 2) - chainPoint j) / 4 := by
    intro j; ring
  unfold lineLaw kernelLineLaw_mix
  rw [kernelLineLaw_sum3]
  simp only [kernelLineLaw_lo, kernelLineLaw_hi, h1, h2]

private lemma kernelLineLaw_chain (j : ℕ) : 0 ≤ chainPoint j ∧
    chainPoint j < chainPoint (j + 2) ∧
    15 * (chainPoint (j + 2) - chainPoint j) ≤ 1 - chainPoint (j + 2) := by
  have h0 : 0 < (31 / 32 : ℝ) ^ j := by positivity
  have h1 : (31 / 32 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h2 : (31 / 32 : ℝ) ^ (j + 2) = (31 / 32) ^ j * (961 / 1024) := by
    rw [pow_add]; norm_num
  unfold chainPoint
  rw [h2]
  refine ⟨by linarith, by linarith, by linarith⟩

private lemma kernelLineLaw_mono : StrictMono chainPoint := by
  intro a b hab
  unfold chainPoint
  exact sub_lt_sub_left (pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hab) 1

private lemma kernelLineLaw_geom (i : kernelLineLaw_I) :
    kernelLineLaw_lo i < kernelLineLaw_hi i ∧
      ∀ x ∈ Icc (kernelLineLaw_lo i) (kernelLineLaw_hi i),
        15 * (kernelLineLaw_hi i - kernelLineLaw_lo i) ≤ 1 - |x| := by
  rcases i with _ | j | j
  · have h : chainPoint 1 = 1 / 32 := by norm_num [chainPoint]
    simp only [kernelLineLaw_lo, kernelLineLaw_hi, h]
    refine ⟨by norm_num, fun x hx => ?_⟩
    have hx' : |x| ≤ 1 / 32 := abs_le.mpr ⟨hx.1, hx.2⟩
    linarith
  · obtain ⟨h0, h1, h2⟩ := kernelLineLaw_chain j
    simp only [kernelLineLaw_lo, kernelLineLaw_hi]
    refine ⟨h1, fun x hx => ?_⟩
    rw [abs_of_nonneg (h0.trans hx.1)]
    linarith [hx.2]
  · obtain ⟨h0, h1, h2⟩ := kernelLineLaw_chain j
    simp only [kernelLineLaw_lo, kernelLineLaw_hi]
    refine ⟨by linarith, fun x hx => ?_⟩
    rw [abs_of_nonpos (by linarith [hx.2])]
    linarith [hx.1]

private lemma kernelLineLaw_inside (i : kernelLineLaw_I) {x : ℝ}
    (hx : x ∈ Icc (kernelLineLaw_lo i) (kernelLineLaw_hi i)) : |x| < 1 := by
  have h := kernelLineLaw_geom i
  linarith [h.2 x hx, h.1]

/-! ## The intervals cover `(-1,1)` twice -/

private lemma kernelLineLaw_reach {x : ℝ} (hx : x < 1) : ∃ n, x < chainPoint n := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hx)
    (show (31 / 32 : ℝ) < 1 by norm_num)
  exact ⟨n, by unfold chainPoint; linarith⟩

private lemma kernelLineLaw_lt_one (j : ℕ) : chainPoint j < 1 := by
  have h0 : 0 < (31 / 32 : ℝ) ^ j := by positivity
  unfold chainPoint; linarith

private lemma kernelLineLaw_union (k : ℕ) :
    (⋃ j : ℕ, Ioc (chainPoint (j + k)) (chainPoint (j + 1 + k))) =
      Ioo (chainPoint k) 1 := by
  classical
  ext x
  simp only [mem_iUnion, mem_Ioc, mem_Ioo]
  constructor
  · rintro ⟨j, h1, h2⟩
    exact ⟨(kernelLineLaw_mono.monotone (Nat.le_add_left k j)).trans_lt h1,
      h2.trans_lt (kernelLineLaw_lt_one _)⟩
  · rintro ⟨h1, h2⟩
    have hex : ∃ n, x ≤ chainPoint n :=
      (kernelLineLaw_reach h2).imp fun n hn => hn.le
    have hs := Nat.find_spec hex
    have hk : k < Nat.find hex := by
      by_contra hc
      exact absurd (hs.trans (kernelLineLaw_mono.monotone (not_lt.mp hc))) (not_le.mpr h1)
    refine ⟨Nat.find hex - 1 - k, ?_, ?_⟩
    · have hm := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
      rw [show Nat.find hex - 1 - k + k = Nat.find hex - 1 by omega]
      exact not_le.mp hm
    · rw [show Nat.find hex - 1 - k + 1 + k = Nat.find hex by omega]
      exact hs

private lemma kernelLineLaw_pieces (k : ℕ) :
    Measure.sum (fun j : ℕ => (volume : Measure ℝ).restrict
      (Ioc (chainPoint (j + k)) (chainPoint (j + 1 + k)))) =
      volume.restrict (Ioo (chainPoint k) 1) := by
  rw [← kernelLineLaw_union k]
  refine (Measure.restrict_iUnion ?_ fun j => measurableSet_Ioc).symm
  have hm : Monotone fun j : ℕ => chainPoint (j + k) := fun a b hab =>
    kernelLineLaw_mono.monotone (Nat.add_le_add_right hab k)
  exact hm.pairwise_disjoint_on_Ioc_succ

private lemma kernelLineLaw_right :
    Measure.sum (fun j : ℕ => (volume : Measure ℝ).restrict
      (Icc (chainPoint j) (chainPoint (j + 2)))) =
      volume.restrict (Ioo 0 1) + volume.restrict (Ioo (chainPoint 1) 1) := by
  have h0 := kernelLineLaw_pieces 0
  have h1 := kernelLineLaw_pieces 1
  rw [show chainPoint 0 = 0 by norm_num [chainPoint]] at h0
  rw [← h0, ← h1, Measure.sum_add_sum]
  refine congrArg Measure.sum (funext fun j => ?_)
  rw [← Measure.restrict_congr_set (Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)))]
  have a1 : chainPoint j ≤ chainPoint (j + 1) := kernelLineLaw_mono.monotone (by omega)
  have a2 : chainPoint (j + 1) ≤ chainPoint (j + 2) := kernelLineLaw_mono.monotone (by omega)
  rw [← Ioc_union_Ioc_eq_Ioc a1 a2]
  exact Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc

private lemma kernelLineLaw_neg {s t : Set ℝ} (hs : MeasurableSet s)
    (h : ∀ x, x ∈ t ↔ -x ∈ s) :
    ((volume : Measure ℝ).restrict s).map (fun x => -x) = volume.restrict t := by
  have ht : t = (fun x : ℝ => -x) ⁻¹' s := by
    ext x; exact h x
  have hts : (fun x : ℝ => -x) ⁻¹' t = s := by
    ext x; simp [h]
  have hm : MeasurableSet t := by rw [ht]; exact measurable_neg hs
  have he := ((Measure.measurePreserving_neg (volume : Measure ℝ)).restrict_preimage hm).map_eq
  rw [← he]
  congr 1
  exact congrArg _ hts.symm

private lemma kernelLineLaw_left :
    Measure.sum (fun j : ℕ => (volume : Measure ℝ).restrict
      (Icc (-chainPoint (j + 2)) (-chainPoint j))) =
      volume.restrict (Ioo (-1) 0) + volume.restrict (Ioo (-1) (-chainPoint 1)) := by
  have h := congrArg (Measure.map fun x : ℝ => -x) kernelLineLaw_right
  rw [Measure.map_sum measurable_neg.aemeasurable, Measure.map_add _ _ measurable_neg,
    kernelLineLaw_neg (t := Ioo (-1) 0) measurableSet_Ioo
      (fun x => ⟨fun hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩,
        fun hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩),
    kernelLineLaw_neg (t := Ioo (-1) (-chainPoint 1)) measurableSet_Ioo
      (fun x => ⟨fun hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩,
        fun hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩)] at h
  rw [← h]
  refine congrArg Measure.sum (funext fun j => ?_)
  exact (kernelLineLaw_neg (s := Icc (chainPoint j) (chainPoint (j + 2)))
      (t := Icc (-chainPoint (j + 2)) (-chainPoint j)) measurableSet_Icc
      (fun x => ⟨fun hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩,
        fun hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩)).symm

private lemma kernelLineLaw_split_zero : (volume : Measure ℝ).restrict (Ioo (-1) 1) =
    volume.restrict (Ioo (-1) 0) + volume.restrict (Ioo 0 1) := by
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := (volume : Measure ℝ)) (a := -1) (b := 0)),
    ← Measure.restrict_union _ measurableSet_Ioo,
    Ioc_union_Ioo_eq_Ioo (by norm_num) (by norm_num)]
  exact Set.disjoint_left.mpr fun x hx hy => absurd hx.2 (not_le.mpr hy.1)

private lemma kernelLineLaw_split_mid : (volume : Measure ℝ).restrict (Ioo (-1) 1) =
    volume.restrict (Ioo (-1) (-chainPoint 1)) +
      volume.restrict (Icc (-chainPoint 1) (chainPoint 1)) +
      volume.restrict (Ioo (chainPoint 1) 1) := by
  have h : chainPoint 1 = 1 / 32 := by norm_num [chainPoint]
  rw [h, ← Measure.restrict_union _ measurableSet_Icc,
    ← Measure.restrict_union _ measurableSet_Ioo]
  · congr 1
    ext x
    simp only [mem_union, mem_Ioo, mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      rcases lt_or_ge x (-(1 / 32)) with h3 | h3
      · exact Or.inl (Or.inl ⟨h1, h3⟩)
      · rcases le_or_gt x (1 / 32) with h4 | h4
        · exact Or.inl (Or.inr ⟨h3, h4⟩)
        · exact Or.inr ⟨h4, h2⟩
    · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) <;> constructor <;> linarith
  · refine Set.disjoint_left.mpr ?_
    rintro x (hx | hx) hy
    · linarith [hx.2, hy.1]
    · linarith [hx.2, hy.1]
  · refine Set.disjoint_left.mpr ?_
    intro x hx hy
    linarith [hx.2, hy.1]

private lemma kernelLineLaw_cover :
    Measure.sum (fun i : kernelLineLaw_I => (volume : Measure ℝ).restrict
      (Icc (kernelLineLaw_lo i) (kernelLineLaw_hi i))) =
      (2 : ℝ≥0∞) • volume.restrict (Ioo (-1 : ℝ) 1) := by
  have h : (2 : ℝ≥0∞) • (volume : Measure ℝ).restrict (Ioo (-1 : ℝ) 1) =
      (volume.restrict (Ioo (-1) 0) + volume.restrict (Ioo 0 1)) +
      (volume.restrict (Ioo (-1) (-chainPoint 1)) +
        volume.restrict (Icc (-chainPoint 1) (chainPoint 1)) +
        volume.restrict (Ioo (chainPoint 1) 1)) := by
    rw [two_smul]
    exact congrArg₂ (· + ·) kernelLineLaw_split_zero kernelLineLaw_split_mid
  rw [h, kernelLineLaw_sum3]
  simp only [kernelLineLaw_lo, kernelLineLaw_hi]
  rw [kernelLineLaw_right, kernelLineLaw_left]
  abel

private lemma kernelLineLaw_weight {a b : ℝ} (h : a < b) :
    ENNReal.ofReal ((b - a) / 4) • segProb a b =
      (4 : ℝ≥0∞)⁻¹ • volume.restrict (Icc a b) := by
  unfold segProb
  rw [smul_smul]
  congr 1
  rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.div_eq_inv_mul, mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr h))
      ENNReal.ofReal_ne_top, mul_one]
  norm_num

private lemma kernelLineLaw_marg :
    Measure.sum (fun i : kernelLineLaw_I =>
      ENNReal.ofReal ((kernelLineLaw_hi i - kernelLineLaw_lo i) / 4) •
        segProb (kernelLineLaw_lo i) (kernelLineLaw_hi i)) = unitProb := by
  have h1 : (4 : ℝ≥0∞)⁻¹ * 2 = 2⁻¹ := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_assoc,
      ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
  have h2 : unitProb = (4 : ℝ≥0∞)⁻¹ •
      Measure.sum (fun i : kernelLineLaw_I => (volume : Measure ℝ).restrict
        (Icc (kernelLineLaw_lo i) (kernelLineLaw_hi i))) := by
    rw [kernelLineLaw_cover, smul_smul, h1]
    rfl
  rw [h2]
  ext s hs
  rw [smul_apply, Measure.sum_apply _ hs, Measure.sum_apply _ hs, smul_eq_mul,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [kernelLineLaw_weight (kernelLineLaw_geom i).1, smul_apply, smul_eq_mul]

/-! ## Measures and maps -/

private lemma kernelLineLaw_unit_prob : IsProbabilityMeasure unitProb := by
  refine ⟨?_⟩
  unfold unitProb
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma kernelLineLaw_seg_prob {a b : ℝ} (h : a < b) :
    IsProbabilityMeasure (segProb a b) := by
  refine ⟨?_⟩
  rw [segProb, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr h)) ENNReal.ofReal_ne_top

private lemma kernelLineLaw_meas_x : Measurable (Four.x (E := ℝ)) := measurable_fst
private lemma kernelLineLaw_meas_y : Measurable (Four.y (E := ℝ)) := by
  unfold Four.y; fun_prop
private lemma kernelLineLaw_meas_u : Measurable (Four.u (E := ℝ)) := by
  unfold Four.u; fun_prop
private lemma kernelLineLaw_meas_v : Measurable (Four.v (E := ℝ)) := by
  unfold Four.v; fun_prop
private lemma kernelLineLaw_meas_swap : Measurable (Four.swap (E := ℝ)) := by
  unfold Four.swap; fun_prop
private lemma kernelLineLaw_meas_flip : Measurable (Four.flip (E := ℝ)) := by
  unfold Four.flip; fun_prop
private lemma kernelLineLaw_meas_diag : Measurable (fun x : ℝ => ((x, x, x, x) : Four ℝ)) := by
  fun_prop

private lemma kernelLineLaw_mix_map {β : Type*} [MeasurableSpace β] {F : Four ℝ → β}
    (hF : Measurable F) : kernelLineLaw_mix.map F = Measure.sum fun i : kernelLineLaw_I =>
      ENNReal.ofReal ((kernelLineLaw_hi i - kernelLineLaw_lo i) / 4) •
        (segLaw (kernelLineLaw_lo i) (kernelLineLaw_hi i)).map F := by
  unfold kernelLineLaw_mix
  rw [Measure.map_sum hF.aemeasurable]
  refine congrArg Measure.sum (funext fun i => ?_)
  rw [Measure.map_smul _ hF.aemeasurable]

private lemma kernelLineLaw_mix_x : kernelLineLaw_mix.map Four.x = unitProb := by
  rw [kernelLineLaw_mix_map kernelLineLaw_meas_x, ← kernelLineLaw_marg]
  refine congrArg Measure.sum (funext fun i => ?_)
  rw [(segLaw_symm (kernelLineLaw_geom i).1).2.1]

private lemma kernelLineLaw_mix_prob : IsProbabilityMeasure kernelLineLaw_mix := by
  haveI := kernelLineLaw_unit_prob
  refine ⟨?_⟩
  have h : (kernelLineLaw_mix.map Four.x) univ = 1 := by
    rw [kernelLineLaw_mix_x]; exact measure_univ
  rwa [Measure.map_apply kernelLineLaw_meas_x MeasurableSet.univ, preimage_univ] at h

private lemma kernelLineLaw_mix_swap : kernelLineLaw_mix.map Four.swap = kernelLineLaw_mix := by
  rw [kernelLineLaw_mix_map kernelLineLaw_meas_swap]
  unfold kernelLineLaw_mix
  refine congrArg Measure.sum (funext fun i => ?_)
  rw [(segLaw_symm (kernelLineLaw_geom i).1).2.2.1]

private lemma kernelLineLaw_mix_flip : kernelLineLaw_mix.map Four.flip = kernelLineLaw_mix := by
  rw [kernelLineLaw_mix_map kernelLineLaw_meas_flip]
  unfold kernelLineLaw_mix
  refine congrArg Measure.sum (funext fun i => ?_)
  rw [(segLaw_symm (kernelLineLaw_geom i).1).2.2.2.1]

private lemma kernelLineLaw_map {β : Type*} [MeasurableSpace β] {F : Four ℝ → β}
    (hF : Measurable F) : lineLaw.map F =
      (2 : ℝ≥0∞)⁻¹ • (unitProb.map fun x => F (x, x, x, x)) +
        (2 : ℝ≥0∞)⁻¹ • kernelLineLaw_mix.map F := by
  rw [kernelLineLaw_eq, Measure.map_add _ _ hF, Measure.map_smul _ hF.aemeasurable,
    Measure.map_smul _ hF.aemeasurable,
    Measure.map_map hF kernelLineLaw_meas_diag]
  rfl

private lemma kernelLineLaw_halves {β : Type*} [MeasurableSpace β] (m : Measure β) :
    (2 : ℝ≥0∞)⁻¹ • m + (2 : ℝ≥0∞)⁻¹ • m = m := by
  rw [← add_smul, ENNReal.inv_two_add_inv_two, one_smul]

private lemma kernelLineLaw_fst : lineLaw.map Four.x = unitProb := by
  rw [kernelLineLaw_map kernelLineLaw_meas_x, kernelLineLaw_mix_x]
  have h : (unitProb.map fun x : ℝ => Four.x ((x, x, x, x) : Four ℝ)) = unitProb :=
    Measure.map_id
  rw [h, kernelLineLaw_halves]

private lemma kernelLineLaw_prob : IsProbabilityMeasure lineLaw := by
  haveI := kernelLineLaw_unit_prob
  refine ⟨?_⟩
  have h : (lineLaw.map Four.x) univ = 1 := by
    rw [kernelLineLaw_fst]; exact measure_univ
  rwa [Measure.map_apply kernelLineLaw_meas_x MeasurableSet.univ, preimage_univ] at h

private lemma kernelLineLaw_swap : lineLaw.map Four.swap = lineLaw := by
  rw [kernelLineLaw_map kernelLineLaw_meas_swap, kernelLineLaw_mix_swap, kernelLineLaw_eq]
  rfl

private lemma kernelLineLaw_flip : lineLaw.map Four.flip = lineLaw := by
  rw [kernelLineLaw_map kernelLineLaw_meas_flip, kernelLineLaw_mix_flip, kernelLineLaw_eq]
  rfl

/-! ## Almost sure properties -/

private lemma kernelLineLaw_unit_ae : ∀ᵐ x ∂unitProb, x ∈ Ioo (-1 : ℝ) 1 := by
  unfold unitProb
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioo) _

private lemma kernelLineLaw_mix_ae {p : Four ℝ → Prop}
    (hs : ∀ (i : kernelLineLaw_I) (z : Four ℝ), z.x + z.y = z.u + z.v →
      z.x ∈ Icc (kernelLineLaw_lo i) (kernelLineLaw_hi i) →
      z.y ∈ Icc (kernelLineLaw_lo i) (kernelLineLaw_hi i) → p z) :
    ∀ᵐ z ∂kernelLineLaw_mix, p z := by
  unfold kernelLineLaw_mix
  refine Measure.ae_sum_iff.mpr fun i => Measure.ae_smul_measure ?_ _
  filter_upwards [(segLaw_symm (kernelLineLaw_geom i).1).2.2.2.2] with z hz
  exact hs i z hz.1 hz.2.1 hz.2.2.1

private lemma kernelLineLaw_ae {p : Four ℝ → Prop}
    (hd : ∀ x ∈ Ioo (-1 : ℝ) 1, p (x, x, x, x))
    (hs : ∀ (i : kernelLineLaw_I) (z : Four ℝ), z.x + z.y = z.u + z.v →
      z.x ∈ Icc (kernelLineLaw_lo i) (kernelLineLaw_hi i) →
      z.y ∈ Icc (kernelLineLaw_lo i) (kernelLineLaw_hi i) → p z) :
    ∀ᵐ z ∂lineLaw, p z := by
  rw [kernelLineLaw_eq, ae_add_measure_iff]
  refine ⟨Measure.ae_smul_measure ?_ _, Measure.ae_smul_measure (kernelLineLaw_mix_ae hs) _⟩
  have hm : MeasurableSet {z : Four ℝ | z.1 ∈ Ioo (-1 : ℝ) 1 ∧ z.2.1 = z.1 ∧
      z.2.2.1 = z.1 ∧ z.2.2.2 = z.1} := by
    have m1 : MeasurableSet {z : Four ℝ | z.1 ∈ Ioo (-1 : ℝ) 1} :=
      measurable_fst measurableSet_Ioo
    have m2 : MeasurableSet {z : Four ℝ | z.2.1 = z.1} :=
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
    have m3 : MeasurableSet {z : Four ℝ | z.2.2.1 = z.1} :=
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
    have m4 : MeasurableSet {z : Four ℝ | z.2.2.2 = z.1} :=
      measurableSet_eq_fun (by fun_prop) (by fun_prop)
    exact m1.inter (m2.inter (m3.inter m4))
  have h : ∀ᵐ z ∂(unitProb.map fun x => ((x, x, x, x) : Four ℝ)),
      z.1 ∈ Ioo (-1 : ℝ) 1 ∧ z.2.1 = z.1 ∧ z.2.2.1 = z.1 ∧ z.2.2.2 = z.1 := by
    refine (ae_map_iff kernelLineLaw_meas_diag.aemeasurable hm).mpr ?_
    filter_upwards [kernelLineLaw_unit_ae] with x hx
    exact ⟨hx, rfl, rfl, rfl⟩
  filter_upwards [h] with z hz
  obtain ⟨x, y, u, v⟩ := z
  obtain ⟨h1, h2, h3, h4⟩ := hz
  simp only at h1 h2 h3 h4
  subst h2 h3 h4
  exact hd _ h1

private lemma kernelLineLaw_chord : ∀ᵐ z ∂lineLaw, ∀ s ∈ Icc (-2 : ℝ) 2,
    z.x + s * (z.y - z.x) ∈ Ioo (-1 : ℝ) 1 := by
  refine kernelLineLaw_ae ?_ ?_
  · intro x hx s _
    simpa [Four.x, Four.y] using hx
  · intro i z _ hx hy s hs
    have hg := kernelLineLaw_geom i
    have h1 := hg.2 _ hx
    have h2 : |z.y - z.x| ≤ kernelLineLaw_hi i - kernelLineLaw_lo i :=
      abs_le.mpr ⟨by linarith [hx.2, hy.1], by linarith [hx.1, hy.2]⟩
    have h3 : |s| ≤ 2 := abs_le.mpr ⟨hs.1, hs.2⟩
    have h4 : |s * (z.y - z.x)| ≤ 2 * (kernelLineLaw_hi i - kernelLineLaw_lo i) := by
      rw [abs_mul]
      exact mul_le_mul h3 h2 (abs_nonneg _) (by norm_num)
    have h5 := abs_le.mp h4
    have h6 := hg.1
    exact ⟨by linarith [neg_abs_le z.x], by linarith [le_abs_self z.x]⟩

/-! ## The pair `(x, y)` on one interval, and the midpoint -/

private lemma kernelLineLaw_pair {a b : ℝ} (h : a < b) :
    (segLaw a b).map (fun z => (z.x, z.y)) = (segProb a b).prod (segProb a b) := by
  haveI := kernelLineLaw_seg_prob h
  haveI := kernelLineLaw_seg_prob (zero_lt_one (α := ℝ))
  have hm : Measurable (fun z : Four ℝ => (z.x, z.y)) :=
    kernelLineLaw_meas_x.prodMk kernelLineLaw_meas_y
  unfold segLaw
  rw [Measure.map_map hm (by fun_prop)]
  have h1 : ((segProb a b).prod (segProb 0 1)).map Prod.fst = segProb a b := by
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have h2 := Measure.map_prod_map (segProb a b) ((segProb a b).prod (segProb 0 1))
    measurable_id (measurable_fst (α := ℝ) (β := ℝ))
  rw [h1, Measure.map_id] at h2
  rw [h2]
  rfl

private lemma kernelLineLaw_corr {a b : ℝ} (h : a < b) {f g : ℝ → ℝ} (hf : Measurable f)
    (hg : Measurable g) : (∫ z, f z.x * g z.y ∂segLaw a b) =
      (∫ x, f x ∂segProb a b) * ∫ y, g y ∂segProb a b := by
  haveI := kernelLineLaw_seg_prob h
  have hm : Measurable (fun z : Four ℝ => (z.x, z.y)) :=
    kernelLineLaw_meas_x.prodMk kernelLineLaw_meas_y
  have hk : Measurable (fun p : ℝ × ℝ => f p.1 * g p.2) := by fun_prop
  rw [← integral_prod_mul, ← kernelLineLaw_pair h,
    integral_map hm.aemeasurable hk.aestronglyMeasurable]

private lemma kernelLineLaw_shift (x : ℝ) (t : Set ℝ) :
    volume ((fun y : ℝ => (x + y) / 2) ⁻¹' t) = 2 * volume t := by
  have h1 : (fun y : ℝ => (x + y) / 2) ⁻¹' t =
      (fun y : ℝ => (1 / 2 : ℝ) * y) ⁻¹' ((fun y : ℝ => x / 2 + y) ⁻¹' t) := by
    ext y
    simp only [mem_preimage]
    rw [show (x + y) / 2 = x / 2 + 1 / 2 * y by ring]
  rw [h1, Real.volume_preimage_mul_left (by norm_num), measure_preimage_add]
  norm_num

private lemma kernelLineLaw_seg_mid {a b : ℝ} (h : a < b) {s : Set ℝ} (hs : MeasurableSet s) :
    ((segLaw a b).map fun z => (z.x + z.y) / 2) s ≤ 2 * segProb a b s := by
  haveI := kernelLineLaw_seg_prob h
  have hm : Measurable (fun z : Four ℝ => (z.x, z.y)) :=
    kernelLineLaw_meas_x.prodMk kernelLineLaw_meas_y
  have hk : Measurable (fun p : ℝ × ℝ => (p.1 + p.2) / 2) := by fun_prop
  have he : ((segLaw a b).map fun z => (z.x + z.y) / 2) =
      ((segProb a b).prod (segProb a b)).map fun p => (p.1 + p.2) / 2 := by
    rw [← kernelLineLaw_pair h, Measure.map_map hk hm]
    rfl
  rw [he, Measure.map_apply hk hs, Measure.prod_apply (hk hs)]
  have hmem : ∀ᵐ x ∂segProb a b, x ∈ Icc a b := by
    unfold segProb
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  calc _ ≤ ∫⁻ _x, 2 * segProb a b s ∂segProb a b := by
        refine lintegral_mono_ae ?_
        filter_upwards [hmem] with x hx
        have hy : Measurable (fun y : ℝ => (x + y) / 2) := by fun_prop
        change segProb a b ((fun y : ℝ => (x + y) / 2) ⁻¹' s) ≤ _
        unfold segProb
        rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
          Measure.restrict_apply (hy hs), Measure.restrict_apply hs, mul_left_comm]
        refine mul_le_mul_right ?_ _
        rw [← kernelLineLaw_shift x]
        refine measure_mono ?_
        rintro y ⟨h1, h2⟩
        exact ⟨h1, by linarith [hx.1, h2.1], by linarith [hx.2, h2.2]⟩
    _ = 2 * segProb a b s := by
        rw [lintegral_const, measure_univ, mul_one]

private lemma kernelLineLaw_mix_mid {s : Set ℝ} (hs : MeasurableSet s) :
    (kernelLineLaw_mix.map fun z => (z.x + z.y) / 2) s ≤ 2 * unitProb s := by
  have hm : Measurable (fun z : Four ℝ => (z.x + z.y) / 2) :=
    (kernelLineLaw_meas_x.add kernelLineLaw_meas_y).div_const 2
  rw [kernelLineLaw_mix_map hm, ← kernelLineLaw_marg, Measure.sum_apply _ hs,
    Measure.sum_apply _ hs, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun i => ?_
  rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, mul_left_comm]
  exact mul_le_mul_right (kernelLineLaw_seg_mid (kernelLineLaw_geom i).1 hs) _

private lemma kernelLineLaw_mid :
    lineLaw.map (fun z => (z.x + z.y) / 2) ≤ (2 : ℝ≥0∞) • unitProb := by
  have hm : Measurable (fun z : Four ℝ => (z.x + z.y) / 2) :=
    (kernelLineLaw_meas_x.add kernelLineLaw_meas_y).div_const 2
  refine Measure.le_iff.mpr fun s hs => ?_
  have hd : (unitProb.map fun x : ℝ =>
      (Four.x ((x, x, x, x) : Four ℝ) + Four.y ((x, x, x, x) : Four ℝ)) / 2) = unitProb := by
    have h1 : (fun x : ℝ =>
        (Four.x ((x, x, x, x) : Four ℝ) + Four.y ((x, x, x, x) : Four ℝ)) / 2) = id := by
      funext x
      simp [Four.x, Four.y]
    rw [h1, Measure.map_id]
  rw [kernelLineLaw_map hm, hd, Measure.add_apply, smul_apply, smul_apply,
    smul_apply, smul_eq_mul, smul_eq_mul, smul_eq_mul, two_mul]
  refine add_le_add ?_ ?_
  · exact mul_le_of_le_one_left (by positivity) (by norm_num)
  · calc _ ≤ (2 : ℝ≥0∞)⁻¹ * (2 * unitProb s) := mul_le_mul_right (kernelLineLaw_mix_mid hs) _
      _ = unitProb s := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

/-! ## Integrals -/

private lemma kernelLineLaw_integral {G : Four ℝ → ℝ} (hG : Measurable G)
    (h1 : Integrable (fun x : ℝ => G (x, x, x, x)) unitProb)
    (h2 : Integrable G kernelLineLaw_mix) :
    (∫ z, G z ∂lineLaw) = 1 / 2 * (∫ x, G (x, x, x, x) ∂unitProb) +
      1 / 2 * ∫ z, G z ∂kernelLineLaw_mix := by
  have hc : (2 : ℝ≥0∞)⁻¹ ≠ ⊤ := by norm_num
  have h1' : Integrable G (unitProb.map fun x => ((x, x, x, x) : Four ℝ)) :=
    (integrable_map_measure hG.aestronglyMeasurable
      kernelLineLaw_meas_diag.aemeasurable).mpr h1
  rw [kernelLineLaw_eq, integral_add_measure (h1'.smul_measure hc) (h2.smul_measure hc),
    integral_smul_measure, integral_smul_measure,
    integral_map kernelLineLaw_meas_diag.aemeasurable hG.aestronglyMeasurable]
  simp

private lemma kernelLineLaw_hasSum {G : Four ℝ → ℝ} (h2 : Integrable G kernelLineLaw_mix) :
    HasSum (fun i : kernelLineLaw_I => (kernelLineLaw_hi i - kernelLineLaw_lo i) / 4 *
      ∫ z, G z ∂segLaw (kernelLineLaw_lo i) (kernelLineLaw_hi i))
      (∫ z, G z ∂kernelLineLaw_mix) := by
  have h := hasSum_integral_measure (h2 : Integrable G (Measure.sum _))
  refine h.congr_fun ?_
  intro i
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal]
  linarith [(kernelLineLaw_geom i).1]

private lemma kernelLineLaw_unit_integrable {g : ℝ → ℝ} (hg : Measurable g) {C : ℝ}
    (h : ∀ x ∈ Ioo (-1 : ℝ) 1, |g x| ≤ C) : Integrable g unitProb := by
  haveI := kernelLineLaw_unit_prob
  refine Integrable.of_bound hg.aestronglyMeasurable C ?_
  filter_upwards [kernelLineLaw_unit_ae] with x hx
  exact h x hx

private lemma kernelLineLaw_bounded_mix {G : Four ℝ → ℝ} (hG : Measurable G) {C : ℝ}
    (h : ∀ z, |G z| ≤ C) : Integrable G kernelLineLaw_mix := by
  haveI := kernelLineLaw_mix_prob
  exact Integrable.of_bound hG.aestronglyMeasurable C (ae_of_all _ h)

private lemma kernelLineLaw_bounded_seg {a b : ℝ} (hab : a < b) {G : Four ℝ → ℝ}
    (hG : Measurable G) {C : ℝ} (h : ∀ z, |G z| ≤ C) : Integrable G (segLaw a b) := by
  haveI := (segLaw_symm hab).1
  exact Integrable.of_bound hG.aestronglyMeasurable C (ae_of_all _ h)

private lemma kernelLineLaw_average {a b : ℝ} (h : a < b) (f : ℝ → ℝ) :
    (b - a) / 4 * (∫ x, f x ∂segProb a b) = 1 / 4 * ∫ x in Icc a b, f x := by
  have h0 : b - a ≠ 0 := (sub_pos.mpr h).ne'
  rw [segProb, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h.le), smul_eq_mul]
  field_simp

private lemma kernelLineLaw_unit_int (f : ℝ → ℝ) :
    (∫ x, f x ∂unitProb) = 1 / 2 * ∫ x in Ioo (-1 : ℝ) 1, f x := by
  rw [unitProb, integral_smul_measure]
  simp

/-! ## Positivity -/

private lemma kernelLineLaw_prod_bound {f : ℝ → ℝ} {B : ℝ} (hB : ∀ x, |f x| ≤ B) (x y : ℝ) :
    |f x * f y| ≤ B * B := by
  rw [abs_mul]
  exact mul_le_mul (hB x) (hB y) (abs_nonneg _) ((abs_nonneg _).trans (hB x))

private lemma kernelLineLaw_pos_y {f : ℝ → ℝ} (hf : GoodFun f) :
    0 ≤ ∫ z, f z.x * f z.y ∂lineLaw := by
  obtain ⟨hm, B, hB⟩ := hf
  have hG : Measurable (fun z : Four ℝ => f z.x * f z.y) :=
    (hm.comp kernelLineLaw_meas_x).mul (hm.comp kernelLineLaw_meas_y)
  have hi := kernelLineLaw_bounded_mix hG (fun z => kernelLineLaw_prod_bound hB z.x z.y)
  rw [kernelLineLaw_integral hG (kernelLineLaw_unit_integrable (hm.mul hm)
    (fun x _ => kernelLineLaw_prod_bound hB x x)) hi]
  have h1 : 0 ≤ ∫ x, f (Four.x ((x, x, x, x) : Four ℝ)) *
      f (Four.y ((x, x, x, x) : Four ℝ)) ∂unitProb :=
    integral_nonneg fun x => mul_self_nonneg (f x)
  have h2 : 0 ≤ ∫ z, f z.x * f z.y ∂kernelLineLaw_mix := by
    refine (kernelLineLaw_hasSum hi).nonneg fun i => ?_
    have hg := (kernelLineLaw_geom i).1
    rw [kernelLineLaw_corr hg hm hm]
    exact mul_nonneg (by linarith) (mul_self_nonneg _)
  linarith

private lemma kernelLineLaw_pos_u {f : ℝ → ℝ} (hf : GoodFun f) :
    0 ≤ ∫ z, f z.x * f z.u ∂lineLaw := by
  have hf' := hf
  obtain ⟨hm, B, hB⟩ := hf
  have hG : Measurable (fun z : Four ℝ => f z.x * f z.u) :=
    (hm.comp kernelLineLaw_meas_x).mul (hm.comp kernelLineLaw_meas_u)
  have hi := kernelLineLaw_bounded_mix hG (fun z => kernelLineLaw_prod_bound hB z.x z.u)
  rw [kernelLineLaw_integral hG (kernelLineLaw_unit_integrable (hm.mul hm)
    (fun x _ => kernelLineLaw_prod_bound hB x x)) hi]
  have h1 : 0 ≤ ∫ x, f (Four.x ((x, x, x, x) : Four ℝ)) *
      f (Four.u ((x, x, x, x) : Four ℝ)) ∂unitProb :=
    integral_nonneg fun x => mul_self_nonneg (f x)
  have h2 : 0 ≤ ∫ z, f z.x * f z.u ∂kernelLineLaw_mix := by
    refine (kernelLineLaw_hasSum hi).nonneg fun i => ?_
    have hg := (kernelLineLaw_geom i).1
    exact mul_nonneg (by linarith) (segLaw_pos hg hf')
  linarith

/-! ## The two gaps -/

private lemma kernelLineLaw_join : ∃ K : ℝ, 0 < K ∧ ∀ (f : ℝ → ℝ), GoodFun f →
    ∀ (c d : kernelLineLaw_I → ℝ) (G : Four ℝ → ℝ), Integrable G kernelLineLaw_mix →
      (∀ i, (∫ x, (f x - c i - d i * x) ^ 2
          ∂segProb (kernelLineLaw_lo i) (kernelLineLaw_hi i)) ≤
        ∫ z, G z ∂segLaw (kernelLineLaw_lo i) (kernelLineLaw_hi i)) →
      (∫ x, (f x - c (.inl ()) - d (.inl ()) * x) ^ 2 ∂unitProb) ≤
        K * ∫ z, G z ∂kernelLineLaw_mix := by
  obtain ⟨C, hC, hj⟩ := chain_join
  refine ⟨2 * C, by linarith, ?_⟩
  intro f hf c d G hG h
  have hs := kernelLineLaw_hasSum hG
  obtain ⟨T, hT⟩ : ∃ T : kernelLineLaw_I → ℝ, T = fun i =>
      ∫ x in Icc (kernelLineLaw_lo i) (kernelLineLaw_hi i), (f x - c i - d i * x) ^ 2 :=
    ⟨_, rfl⟩
  have hT0 : ∀ i, 0 ≤ T i := by
    intro i
    rw [hT]
    exact integral_nonneg fun x => sq_nonneg _
  have hle : ∀ i, T i ≤ 4 * ((kernelLineLaw_hi i - kernelLineLaw_lo i) / 4 *
      ∫ z, G z ∂segLaw (kernelLineLaw_lo i) (kernelLineLaw_hi i)) := by
    intro i
    have hg := (kernelLineLaw_geom i).1
    have h1 := kernelLineLaw_average hg (fun x => (f x - c i - d i * x) ^ 2)
    have h2 := mul_le_mul_of_nonneg_left (h i)
      (show 0 ≤ (kernelLineLaw_hi i - kernelLineLaw_lo i) / 4 by linarith)
    rw [h1] at h2
    rw [hT]
    linarith
  have hsum : Summable T := Summable.of_nonneg_of_le hT0 hle (hs.summable.mul_left 4)
  have htot : ∑' i, T i ≤ 4 * ∫ z, G z ∂kernelLineLaw_mix := by
    have h1 := hsum.tsum_le_tsum hle (hs.summable.mul_left 4)
    rwa [tsum_mul_left, hs.tsum_eq] at h1
  have hr : Summable (fun i => T (.inr i)) := hsum.comp_injective Sum.inr_injective
  have hr1 : Summable (fun j => T (.inr (.inl j))) := hr.comp_injective Sum.inl_injective
  have hr2 : Summable (fun j => T (.inr (.inr j))) := hr.comp_injective Sum.inr_injective
  have hsplit : ∑' i, T i = T (.inl ()) + ∑' j, T (.inr (.inl j)) +
      ∑' j, T (.inr (.inr j)) := by
    rw [Summable.tsum_sum (f := T) (hsum.comp_injective Sum.inl_injective) hr,
      Summable.tsum_sum (f := fun i => T (.inr i)) hr1 hr2, tsum_fintype]
    simp [add_assoc]
  rw [hT] at hr1 hr2
  have hfin := hj f hf (fun j => c (.inr (.inl j))) (fun j => d (.inr (.inl j)))
    (fun j => c (.inr (.inr j))) (fun j => d (.inr (.inr j))) (c (.inl ())) (d (.inl ()))
    hr1 hr2
  have hfin' : (∫ x in Ioo (-1 : ℝ) 1, (f x - c (.inl ()) - d (.inl ()) * x) ^ 2) ≤
      C * (T (.inl ()) + ∑' j, T (.inr (.inl j)) + ∑' j, T (.inr (.inr j))) := by
    rw [hT]
    exact hfin
  rw [← hsplit] at hfin'
  rw [kernelLineLaw_unit_int]
  have := mul_le_mul_of_nonneg_left htot hC.le
  linarith

private lemma kernelLineLaw_unit_id : (∫ x, x ∂unitProb) = 0 := by
  rw [kernelLineLaw_unit_int, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num), integral_id]
  norm_num

private lemma kernelLineLaw_unit_sq : (∫ x, x ^ 2 ∂unitProb) = 1 / 3 := by
  rw [kernelLineLaw_unit_int, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by norm_num), integral_pow]
  norm_num

private lemma kernelLineLaw_expand {f : ℝ → ℝ} (hf : GoodFun f) (a b : ℝ) :
    (∫ x, (f x - a - b * x) ^ 2 ∂unitProb) =
      (∫ x, f x ^ 2 ∂unitProb) - 2 * a * (∫ x, f x ∂unitProb) -
        2 * b * (∫ x, x * f x ∂unitProb) + a ^ 2 + b ^ 2 / 3 := by
  haveI := kernelLineLaw_unit_prob
  obtain ⟨hm, B, hB⟩ := hf
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have i1 : Integrable (fun x => f x ^ 2) unitProb := by
    refine kernelLineLaw_unit_integrable (hm.pow_const 2) (C := B * B) fun x _ => ?_
    rw [pow_two]
    exact kernelLineLaw_prod_bound hB x x
  have i2 : Integrable (fun x => (-2 * a) * f x) unitProb :=
    (kernelLineLaw_unit_integrable hm fun x _ => hB x).const_mul _
  have i3 : Integrable (fun x => (-2 * b) * (x * f x)) unitProb := by
    refine (kernelLineLaw_unit_integrable (measurable_id.mul hm) (C := 1 * B)
      fun x hx => ?_).const_mul _
    change |x * f x| ≤ 1 * B
    rw [abs_mul]
    exact mul_le_mul (abs_le.mpr ⟨hx.1.le, hx.2.le⟩) (hB x) (abs_nonneg _) zero_le_one
  have i4 : Integrable (fun x => (2 * a * b) * x) unitProb :=
    (kernelLineLaw_unit_integrable measurable_id (C := 1) fun x hx =>
      abs_le.mpr ⟨hx.1.le, hx.2.le⟩).const_mul _
  have i5 : Integrable (fun x => b ^ 2 * x ^ 2) unitProb := by
    refine (kernelLineLaw_unit_integrable (measurable_id.pow_const 2) (C := 1)
      fun x hx => ?_).const_mul _
    change |x ^ 2| ≤ 1
    rw [abs_of_nonneg (sq_nonneg x)]
    nlinarith [hx.1, hx.2]
  have i6 : Integrable (fun _ : ℝ => a ^ 2) unitProb := integrable_const _
  have j2 : Integrable (fun x => f x ^ 2 + (-2 * a) * f x) unitProb := i1.add i2
  have j3 : Integrable (fun x => f x ^ 2 + (-2 * a) * f x + (-2 * b) * (x * f x)) unitProb :=
    j2.add i3
  have j4 : Integrable (fun x => f x ^ 2 + (-2 * a) * f x + (-2 * b) * (x * f x) +
      (2 * a * b) * x) unitProb := j3.add i4
  have j5 : Integrable (fun x => f x ^ 2 + (-2 * a) * f x + (-2 * b) * (x * f x) +
      (2 * a * b) * x + b ^ 2 * x ^ 2) unitProb := j4.add i5
  have he : (fun x => (f x - a - b * x) ^ 2) = fun x => f x ^ 2 + (-2 * a) * f x +
      (-2 * b) * (x * f x) + (2 * a * b) * x + b ^ 2 * x ^ 2 + a ^ 2 := by
    funext x; ring
  rw [he, integral_add j5 i6, integral_add j4 i5, integral_add j3 i4, integral_add j2 i3,
    integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, kernelLineLaw_unit_id, kernelLineLaw_unit_sq]
  simp
  ring

private lemma kernelLineLaw_variance {a b : ℝ} (h : a < b) {f : ℝ → ℝ} (hf : GoodFun f) :
    (∫ x, (f x - (∫ y, f y ∂segProb a b) - 0 * x) ^ 2 ∂segProb a b) ≤
      ∫ z, (f z.x - f z.y) ^ 2 ∂segLaw a b := by
  haveI := kernelLineLaw_seg_prob h
  obtain ⟨hm, B, hB⟩ := hf
  obtain ⟨m, hmm⟩ : ∃ m, m = ∫ y, f y ∂segProb a b := ⟨_, rfl⟩
  rw [← hmm]
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun x => f x - m := ⟨_, rfl⟩
  have hgm : Measurable g := by rw [hg]; exact hm.sub_const m
  have hgB : ∀ x, |g x| ≤ B + |m| := by
    intro x
    rw [hg]
    exact (abs_sub _ _).trans (by linarith [hB x])
  have hg0 : (∫ x, g x ∂segProb a b) = 0 := by
    have hfi : Integrable f (segProb a b) :=
      Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ hB)
    rw [hg, integral_sub hfi (integrable_const m), ← hmm]
    simp
  have hsq : Measurable (fun x => g x ^ 2) := hgm.pow_const 2
  have hsB : ∀ x, |g x ^ 2| ≤ (B + |m|) * (B + |m|) := by
    intro x
    rw [pow_two]
    exact kernelLineLaw_prod_bound hgB x x
  have c1 : (∫ z, g z.x ^ 2 ∂segLaw a b) = ∫ x, g x ^ 2 ∂segProb a b := by
    have := kernelLineLaw_corr h hsq (measurable_const (a := (1 : ℝ)))
    simpa using this
  have c2 : (∫ z, g z.y ^ 2 ∂segLaw a b) = ∫ x, g x ^ 2 ∂segProb a b := by
    have := kernelLineLaw_corr h (measurable_const (a := (1 : ℝ))) hsq
    simpa using this
  have c3 : (∫ z, g z.x * g z.y ∂segLaw a b) = 0 := by
    rw [kernelLineLaw_corr h hgm hgm, hg0, zero_mul]
  have i1 : Integrable (fun z : Four ℝ => g z.x ^ 2) (segLaw a b) :=
    kernelLineLaw_bounded_seg h (hsq.comp kernelLineLaw_meas_x) fun z => hsB z.x
  have i2 : Integrable (fun z : Four ℝ => g z.y ^ 2) (segLaw a b) :=
    kernelLineLaw_bounded_seg h (hsq.comp kernelLineLaw_meas_y) fun z => hsB z.y
  have i3 : Integrable (fun z : Four ℝ => (-2) * (g z.x * g z.y)) (segLaw a b) :=
    (kernelLineLaw_bounded_seg h ((hgm.comp kernelLineLaw_meas_x).mul
      (hgm.comp kernelLineLaw_meas_y))
      fun z => kernelLineLaw_prod_bound hgB z.x z.y).const_mul _
  have i4 : Integrable (fun z : Four ℝ => g z.x ^ 2 + g z.y ^ 2) (segLaw a b) := i1.add i2
  have he : (fun z : Four ℝ => (f z.x - f z.y) ^ 2) =
      fun z => g z.x ^ 2 + g z.y ^ 2 + (-2) * (g z.x * g z.y) := by
    funext z
    rw [hg]
    ring
  have hl : (fun x => (f x - m - 0 * x) ^ 2) = fun x => g x ^ 2 := by
    funext x
    rw [hg]
    ring
  rw [he, hl, integral_add i4 i3, integral_add i1 i2, integral_const_mul, c1, c2, c3]
  have : 0 ≤ ∫ x, g x ^ 2 ∂segProb a b := integral_nonneg fun x => sq_nonneg _
  linarith

private lemma kernelLineLaw_double {G : Four ℝ → ℝ} (hG : Measurable G)
    (h0 : ∀ x : ℝ, G (x, x, x, x) = 0) (h2 : Integrable G kernelLineLaw_mix) :
    (∫ z, G z ∂kernelLineLaw_mix) = 2 * ∫ z, G z ∂lineLaw := by
  have hz : (fun x : ℝ => G (x, x, x, x)) = fun _ => 0 := funext h0
  have h1 : Integrable (fun x : ℝ => G (x, x, x, x)) unitProb := by
    rw [hz]; exact integrable_zero _ _ _
  rw [kernelLineLaw_integral hG h1 h2, hz]
  simp

private lemma kernelLineLaw_gaps : ∃ κ : ℝ, 0 < κ ∧ ∀ f, GoodFun f →
    (κ * ∫ x, (f x - ∫ y, f y ∂unitProb) ^ 2 ∂unitProb ≤ ∫ z, (f z.x - f z.y) ^ 2 ∂lineLaw) ∧
    κ * ∫ x, (f x - (∫ y, f y ∂unitProb) -
        3 * (∫ y, y * f y ∂unitProb) * x) ^ 2 ∂unitProb ≤
      ∫ z, (f z.x + f z.y - f z.u - f z.v) ^ 2 ∂lineLaw := by
  obtain ⟨K, hK, hj⟩ := kernelLineLaw_join
  refine ⟨(2 * K)⁻¹, by positivity, fun f hf => ⟨?_, ?_⟩⟩
  · have hf' := hf
    obtain ⟨hm, B, hB⟩ := hf
    have hG : Measurable (fun z : Four ℝ => (f z.x - f z.y) ^ 2) :=
      ((hm.comp kernelLineLaw_meas_x).sub (hm.comp kernelLineLaw_meas_y)).pow_const 2
    have hGi : Integrable (fun z : Four ℝ => (f z.x - f z.y) ^ 2) kernelLineLaw_mix := by
      refine kernelLineLaw_bounded_mix hG (C := (2 * B) ^ 2) fun z => ?_
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 := abs_le.mp (hB z.x)
      have h2 := abs_le.mp (hB z.y)
      exact sq_le_sq' (by linarith) (by linarith)
    have h := hj f hf' (fun i => ∫ y, f y ∂segProb (kernelLineLaw_lo i) (kernelLineLaw_hi i))
      (fun _ => 0) _ hGi (fun i => kernelLineLaw_variance (kernelLineLaw_geom i).1 hf')
    rw [kernelLineLaw_double hG (fun x => by simp [Four.x, Four.y]) hGi,
      kernelLineLaw_expand hf'] at h
    have he := kernelLineLaw_expand hf' (∫ y, f y ∂unitProb) 0
    simp only [zero_mul, sub_zero] at he
    rw [inv_mul_le_iff₀ (by positivity), he]
    generalize (∫ y, f y ∂segProb (kernelLineLaw_lo (.inl ())) (kernelLineLaw_hi (.inl ()))) = q
      at h
    nlinarith [sq_nonneg (q - ∫ y, f y ∂unitProb)]
  · have hf' := hf
    obtain ⟨hm, B, hB⟩ := hf
    have hG : Measurable (fun z : Four ℝ => (f z.x + f z.y - f z.u - f z.v) ^ 2) :=
      ((((hm.comp kernelLineLaw_meas_x).add (hm.comp kernelLineLaw_meas_y)).sub
        (hm.comp kernelLineLaw_meas_u)).sub (hm.comp kernelLineLaw_meas_v)).pow_const 2
    have hGi : Integrable (fun z : Four ℝ => (f z.x + f z.y - f z.u - f z.v) ^ 2)
        kernelLineLaw_mix := by
      refine kernelLineLaw_bounded_mix hG (C := (4 * B) ^ 2) fun z => ?_
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 := abs_le.mp (hB z.x)
      have h2 := abs_le.mp (hB z.y)
      have h3 := abs_le.mp (hB z.u)
      have h4 := abs_le.mp (hB z.v)
      exact sq_le_sq' (by linarith) (by linarith)
    choose c d hcd using fun i => segLaw_gap (kernelLineLaw_geom i).1 hf'
    have h := hj f hf' c d _ hGi (fun i => by
      refine le_trans ?_ (hcd i)
      have : 0 ≤ ∫ x, (f x - c i - d i * x) ^ 2
          ∂segProb (kernelLineLaw_lo i) (kernelLineLaw_hi i) :=
        integral_nonneg fun x => sq_nonneg _
      linarith)
    rw [kernelLineLaw_double hG (fun x => by simp [Four.x, Four.y, Four.u, Four.v]) hGi,
      kernelLineLaw_expand hf'] at h
    rw [inv_mul_le_iff₀ (by positivity), kernelLineLaw_expand hf']
    generalize c (.inl ()) = q at h
    generalize d (.inl ()) = r at h
    nlinarith [sq_nonneg (q - ∫ y, f y ∂unitProb),
      sq_nonneg (r - 3 * ∫ y, y * f y ∂unitProb)]

/-! ## The drift -/

private def kernelLineLaw_phi (i : kernelLineLaw_I) (x : ℝ) : ℝ :=
  (Ioo (kernelLineLaw_lo i) (kernelLineLaw_hi i)).indicator
    (fun x => (kernelLineLaw_lo i + kernelLineLaw_hi i) / 2 - x) x

private def kernelLineLaw_h (x : ℝ) : ℝ := 1 / 8 * ∑' i, kernelLineLaw_phi i x

private lemma kernelLineLaw_phi_meas (i : kernelLineLaw_I) :
    Measurable (kernelLineLaw_phi i) :=
  (measurable_const.sub measurable_id).indicator measurableSet_Ioo

private lemma kernelLineLaw_phi_abs (i : kernelLineLaw_I) (x : ℝ) :
    |kernelLineLaw_phi i x| ≤ kernelLineLaw_hi i - kernelLineLaw_lo i := by
  have hg := (kernelLineLaw_geom i).1
  unfold kernelLineLaw_phi
  by_cases hx : x ∈ Ioo (kernelLineLaw_lo i) (kernelLineLaw_hi i)
  · rw [indicator_of_mem hx]
    exact abs_le.mpr ⟨by linarith [hx.1, hx.2], by linarith [hx.1, hx.2]⟩
  · rw [indicator_of_notMem hx, abs_zero]
    linarith

private lemma kernelLineLaw_width (i : kernelLineLaw_I) :
    kernelLineLaw_hi i - kernelLineLaw_lo i ≤ 1 := by
  have hg := kernelLineLaw_geom i
  have := hg.2 _ (left_mem_Icc.mpr hg.1.le)
  linarith [abs_nonneg (kernelLineLaw_lo i), hg.1]

private lemma kernelLineLaw_widths : Summable fun i : kernelLineLaw_I =>
    kernelLineLaw_hi i - kernelLineLaw_lo i := by
  haveI := kernelLineLaw_mix_prob
  have h := (kernelLineLaw_hasSum (integrable_const (1 : ℝ))).summable.mul_left 4
  refine h.congr fun i => ?_
  haveI := (segLaw_symm (kernelLineLaw_geom i).1).1
  rw [integral_const, probReal_univ]
  simp
  ring

private lemma kernelLineLaw_phi_summable (x : ℝ) :
    Summable fun i => kernelLineLaw_phi i x :=
  Summable.of_norm_bounded kernelLineLaw_widths fun i => kernelLineLaw_phi_abs i x

private lemma kernelLineLaw_h_meas : Measurable kernelLineLaw_h := by
  have h : Measurable fun x => ∑' i, kernelLineLaw_phi i x := by
    refine measurable_of_tendsto_metrizable' Filter.atTop
      (f := fun (s : Finset kernelLineLaw_I) x => ∑ i ∈ s, kernelLineLaw_phi i x)
      (fun s => Finset.measurable_fun_sum s fun i _ => kernelLineLaw_phi_meas i) ?_
    exact tendsto_pi_nhds.mpr fun x => (kernelLineLaw_phi_summable x).hasSum
  exact h.const_mul _

private lemma kernelLineLaw_h_odd (x : ℝ) : kernelLineLaw_h (-x) = -kernelLineLaw_h x := by
  let σ : kernelLineLaw_I ≃ kernelLineLaw_I :=
    Equiv.sumCongr (Equiv.refl Unit) (Equiv.sumComm ℕ ℕ)
  have h : ∀ i, kernelLineLaw_phi i (-x) = -kernelLineLaw_phi (σ i) x := by
    intro i
    have h1 : kernelLineLaw_lo (σ i) = -kernelLineLaw_hi i := by
      rcases i with _ | j | j <;> simp [σ, kernelLineLaw_lo, kernelLineLaw_hi]
    have h2 : kernelLineLaw_hi (σ i) = -kernelLineLaw_lo i := by
      rcases i with _ | j | j <;> simp [σ, kernelLineLaw_lo, kernelLineLaw_hi]
    unfold kernelLineLaw_phi
    rw [h1, h2]
    by_cases hx : -x ∈ Ioo (kernelLineLaw_lo i) (kernelLineLaw_hi i)
    · have hx' : x ∈ Ioo (-kernelLineLaw_hi i) (-kernelLineLaw_lo i) :=
        ⟨by linarith [hx.2], by linarith [hx.1]⟩
      rw [indicator_of_mem hx, indicator_of_mem hx']
      ring
    · have hx' : x ∉ Ioo (-kernelLineLaw_hi i) (-kernelLineLaw_lo i) := fun hc =>
        hx ⟨by linarith [hc.2], by linarith [hc.1]⟩
      rw [indicator_of_notMem hx, indicator_of_notMem hx', neg_zero]
  unfold kernelLineLaw_h
  rw [tsum_congr h, tsum_neg, σ.tsum_eq (fun i => kernelLineLaw_phi i x)]
  ring

private lemma kernelLineLaw_locate {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    ∃ S : Finset kernelLineLaw_I, S.card ≤ 3 ∧ ∀ i ∉ S, kernelLineLaw_phi i x = 0 := by
  classical
  have hex := kernelLineLaw_reach h1
  have hs := Nat.find_spec hex
  have hn : Nat.find hex ≠ 0 := by
    intro hc
    rw [hc] at hs
    rw [show chainPoint 0 = 0 by norm_num [chainPoint]] at hs
    linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hj1 : x < chainPoint (j + 1) := by
    rw [hj] at hs; exact hs
  have hj0 : chainPoint j ≤ x := not_lt.mp (Nat.find_min hex (m := j) (by omega))
  refine ⟨{.inl (), .inr (.inl j), .inr (.inl (j - 1))}, Finset.card_le_three, ?_⟩
  intro i hi
  unfold kernelLineLaw_phi
  refine indicator_of_notMem ?_ _
  rcases i with u | k | k
  · exact absurd (by simp) hi
  · rintro ⟨h2, h3⟩
    simp only [kernelLineLaw_lo, kernelLineLaw_hi] at h2 h3
    have h4 : k < j + 1 := kernelLineLaw_mono.lt_iff_lt.mp (h2.trans hj1)
    have h5 : j < k + 2 := kernelLineLaw_mono.lt_iff_lt.mp (hj0.trans_lt h3)
    apply hi
    have h6 : k = j ∨ k = j - 1 := by omega
    rcases h6 with h6 | h6 <;> simp [h6]
  · rintro ⟨h2, h3⟩
    simp only [kernelLineLaw_lo, kernelLineLaw_hi] at h2 h3
    linarith [(kernelLineLaw_chain k).1]

private lemma kernelLineLaw_phi_neg {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) (i : kernelLineLaw_I) :
    -kernelLineLaw_phi i x ≤ x ∧ -kernelLineLaw_phi i x ≤ (1 - x) / 30 := by
  unfold kernelLineLaw_phi
  by_cases hx : x ∈ Ioo (kernelLineLaw_lo i) (kernelLineLaw_hi i)
  · rw [indicator_of_mem hx]
    have hg := (kernelLineLaw_geom i).2 x ⟨hx.1.le, hx.2.le⟩
    rw [abs_of_nonneg h0] at hg
    refine ⟨?_, by linarith [hx.1, hx.2]⟩
    have hc : 0 ≤ kernelLineLaw_lo i + kernelLineLaw_hi i := by
      rcases i with u | k | k
      · simp [kernelLineLaw_lo, kernelLineLaw_hi]
      · simp only [kernelLineLaw_lo, kernelLineLaw_hi]
        linarith [(kernelLineLaw_chain k).1, (kernelLineLaw_chain (k + 2)).1]
      · have h3 := hx.2
        simp only [kernelLineLaw_hi] at h3
        linarith [(kernelLineLaw_chain k).1]
    linarith
  · rw [indicator_of_notMem hx]
    constructor <;> linarith

private lemma kernelLineLaw_h_low {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    -kernelLineLaw_h x ≤ 2 * x * (1 - x ^ 2) := by
  obtain ⟨S, hS, hz⟩ := kernelLineLaw_locate h0 h1
  have hc : (S.card : ℝ) ≤ 3 := by exact_mod_cast hS
  have hb : ∀ M : ℝ, 0 ≤ M → (∀ i, -kernelLineLaw_phi i x ≤ M) →
      -kernelLineLaw_h x ≤ 3 / 8 * M := by
    intro M hM hi
    have h2 : ∑ i ∈ S, -kernelLineLaw_phi i x ≤ S.card • M :=
      Finset.sum_le_card_nsmul S _ M fun i _ => hi i
    rw [Finset.sum_neg_distrib, nsmul_eq_mul] at h2
    unfold kernelLineLaw_h
    rw [tsum_eq_sum hz]
    have h3 : (S.card : ℝ) * M ≤ 3 * M := mul_le_mul_of_nonneg_right hc hM
    linarith
  rcases le_or_gt x (1 / 2) with hx | hx
  · have h2 := hb x h0 fun i => (kernelLineLaw_phi_neg h0 h1 i).1
    have h3 : 0 ≤ x * (1 / 4 - x ^ 2) := mul_nonneg h0 (by nlinarith)
    nlinarith
  · have h2 := hb ((1 - x) / 30) (by linarith) fun i => (kernelLineLaw_phi_neg h0 h1 i).2
    have h3 : 0 ≤ (1 - x) * (x * (1 + x) - 3 / 4) := mul_nonneg (by linarith) (by nlinarith)
    nlinarith

private lemma kernelLineLaw_h_abs_nonneg {x : ℝ} (h0 : 0 ≤ x) : |kernelLineLaw_h x| ≤ 1 := by
  rcases lt_or_ge x 1 with h1 | h1
  · obtain ⟨S, hS, hz⟩ := kernelLineLaw_locate h0 h1
    have hc : (S.card : ℝ) ≤ 3 := by exact_mod_cast hS
    have h2 : |∑ i ∈ S, kernelLineLaw_phi i x| ≤ S.card • (1 : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_card_nsmul S _ 1 fun i _ =>
        (kernelLineLaw_phi_abs i x).trans (kernelLineLaw_width i))
    rw [nsmul_eq_mul, mul_one] at h2
    unfold kernelLineLaw_h
    rw [tsum_eq_sum hz, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    linarith
  · have hz : ∀ i, kernelLineLaw_phi i x = 0 := by
      intro i
      unfold kernelLineLaw_phi
      refine indicator_of_notMem (fun hx => ?_) _
      have := kernelLineLaw_inside i ⟨hx.1.le, hx.2.le⟩
      linarith [le_abs_self x]
    unfold kernelLineLaw_h
    rw [tsum_congr hz]
    simp

private lemma kernelLineLaw_h_abs (x : ℝ) : |kernelLineLaw_h x| ≤ 1 := by
  rcases le_total 0 x with h | h
  · exact kernelLineLaw_h_abs_nonneg h
  · have h1 := kernelLineLaw_h_abs_nonneg (neg_nonneg.mpr h)
    rwa [kernelLineLaw_h_odd, abs_neg] at h1

private lemma kernelLineLaw_seg_mean {a b : ℝ} (h : a < b) :
    (∫ x, x ∂segProb a b) = (a + b) / 2 := by
  have h1 := kernelLineLaw_average h (fun x => x)
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h.le, integral_id] at h1
  have h2 : (b - a) * (∫ x, x ∂segProb a b) = (b - a) * ((a + b) / 2) := by
    linear_combination 4 * h1
  exact mul_left_cancel₀ (sub_pos.mpr h).ne' h2

private lemma kernelLineLaw_seg_drift (i : kernelLineLaw_I) {f : ℝ → ℝ} (hf : GoodFun f) :
    (kernelLineLaw_hi i - kernelLineLaw_lo i) / 4 *
      (∫ z, f z.x * ((z.x + z.y) / 2 - z.x)
        ∂segLaw (kernelLineLaw_lo i) (kernelLineLaw_hi i)) =
      1 / 4 * ∫ x, f x * kernelLineLaw_phi i x ∂unitProb := by
  have hab := (kernelLineLaw_geom i).1
  have hin := fun x => kernelLineLaw_inside i (x := x)
  have hphi : ∀ x, f x * kernelLineLaw_phi i x =
      (Ioo (kernelLineLaw_lo i) (kernelLineLaw_hi i)).indicator
        (fun x => f x * ((kernelLineLaw_lo i + kernelLineLaw_hi i) / 2 - x)) x := by
    intro x
    unfold kernelLineLaw_phi
    by_cases hx : x ∈ Ioo (kernelLineLaw_lo i) (kernelLineLaw_hi i)
    · rw [indicator_of_mem hx, indicator_of_mem hx]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
  have hr : (∫ x, f x * kernelLineLaw_phi i x ∂unitProb) =
      1 / 2 * ∫ x in Icc (kernelLineLaw_lo i) (kernelLineLaw_hi i),
        f x * ((kernelLineLaw_lo i + kernelLineLaw_hi i) / 2 - x) := by
    simp_rw [hphi]
    rw [kernelLineLaw_unit_int, setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right, integral_Icc_eq_integral_Ioo]
    intro x hx
    exact abs_lt.mp (hin x ⟨hx.1.le, hx.2.le⟩)
  rw [hr, ← mul_assoc, mul_comm (1 / 4 : ℝ) (1 / 2), mul_assoc, ← kernelLineLaw_average hab]
  generalize kernelLineLaw_lo i = a at *
  generalize kernelLineLaw_hi i = b at *
  haveI := kernelLineLaw_seg_prob hab
  haveI := (segLaw_symm hab).1
  obtain ⟨hm, B, hB⟩ := hf
  have hmem : ∀ᵐ x ∂segProb a b, x ∈ Icc a b := by
    unfold segProb
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  have hb : ∀ x y, y ∈ Icc a b → |f x * y| ≤ B * 1 := by
    intro x y hy
    rw [abs_mul]
    exact mul_le_mul (hB x) (hin y hy).le (abs_nonneg _) ((abs_nonneg _).trans (hB x))
  have i1 : Integrable (fun z : Four ℝ => (1 / 2) * (f z.x * z.y)) (segLaw a b) := by
    refine Integrable.const_mul (Integrable.of_bound ((hm.comp kernelLineLaw_meas_x).mul
      kernelLineLaw_meas_y).aestronglyMeasurable (B * 1) ?_) _
    filter_upwards [(segLaw_symm hab).2.2.2.2] with z hz
    exact hb _ _ hz.2.2.1
  have i2 : Integrable (fun z : Four ℝ => (1 / 2) * (f z.x * z.x)) (segLaw a b) := by
    refine Integrable.const_mul (Integrable.of_bound ((hm.comp kernelLineLaw_meas_x).mul
      kernelLineLaw_meas_x).aestronglyMeasurable (B * 1) ?_) _
    filter_upwards [(segLaw_symm hab).2.2.2.2] with z hz
    exact hb _ _ hz.2.1
  have i3 : Integrable (fun x : ℝ => f x * ((a + b) / 2)) (segProb a b) :=
    (Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ hB)).mul_const _
  have i4 : Integrable (fun x : ℝ => f x * x) (segProb a b) := by
    refine Integrable.of_bound (hm.mul measurable_id).aestronglyMeasurable (B * 1) ?_
    filter_upwards [hmem] with x hx
    exact hb _ _ hx
  have c1 : (∫ z, f z.x * z.x ∂segLaw a b) = ∫ x, f x * x ∂segProb a b := by
    have := kernelLineLaw_corr hab (hm.mul measurable_id) (measurable_const (a := (1 : ℝ)))
    simpa using this
  have c2 : (∫ z, f z.x * z.y ∂segLaw a b) = (∫ x, f x ∂segProb a b) * ((a + b) / 2) := by
    rw [← kernelLineLaw_seg_mean hab]
    exact kernelLineLaw_corr hab hm measurable_id
  have e1 : (fun z : Four ℝ => f z.x * ((z.x + z.y) / 2 - z.x)) =
      fun z => (1 / 2) * (f z.x * z.y) - (1 / 2) * (f z.x * z.x) := by
    funext z; ring
  have e2 : (fun x : ℝ => f x * ((a + b) / 2 - x)) =
      fun x => f x * ((a + b) / 2) - f x * x := by
    funext x; ring
  rw [e1, e2, integral_sub i1 i2, integral_sub i3 i4, integral_const_mul, integral_const_mul,
    integral_mul_const, c1, c2]
  ring

private lemma kernelLineLaw_drift {f : ℝ → ℝ} (hf : GoodFun f) :
    (∫ z, f z.x * ((z.x + z.y) / 2 - z.x) ∂lineLaw) =
      ∫ x, f x * kernelLineLaw_h x ∂unitProb := by
  haveI := kernelLineLaw_unit_prob
  haveI := kernelLineLaw_mix_prob
  have hf' := hf
  obtain ⟨hm, B, hB⟩ := hf
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hG : Measurable (fun z : Four ℝ => f z.x * ((z.x + z.y) / 2 - z.x)) :=
    (hm.comp kernelLineLaw_meas_x).mul
      (((kernelLineLaw_meas_x.add kernelLineLaw_meas_y).div_const 2).sub kernelLineLaw_meas_x)
  have hGi : Integrable (fun z : Four ℝ => f z.x * ((z.x + z.y) / 2 - z.x))
      kernelLineLaw_mix := by
    refine Integrable.of_bound hG.aestronglyMeasurable (B * 1) ?_
    refine kernelLineLaw_mix_ae fun i z _ hx hy => ?_
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (hB _) ?_ (abs_nonneg _) hB0
    have h1 := abs_lt.mp (kernelLineLaw_inside i hx)
    have h2 := abs_lt.mp (kernelLineLaw_inside i hy)
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have h1 := kernelLineLaw_double hG (fun x => by simp [Four.x, Four.y]) hGi
  have h2 := kernelLineLaw_hasSum hGi
  have h3 : HasSum (fun i => 1 / 4 * ∫ x, f x * kernelLineLaw_phi i x ∂unitProb)
      (∫ z, f z.x * ((z.x + z.y) / 2 - z.x) ∂kernelLineLaw_mix) :=
    h2.congr_fun fun i => (kernelLineLaw_seg_drift i hf').symm
  have hb : ∀ i x, |f x * kernelLineLaw_phi i x| ≤
      B * (kernelLineLaw_hi i - kernelLineLaw_lo i) := by
    intro i x
    rw [abs_mul]
    exact mul_le_mul (hB x) (kernelLineLaw_phi_abs i x) (abs_nonneg _) hB0
  have hFi : ∀ i, Integrable (fun x => f x * kernelLineLaw_phi i x) unitProb := fun i =>
    kernelLineLaw_unit_integrable (hm.mul (kernelLineLaw_phi_meas i)) fun x _ => hb i x
  have hFs : Summable fun i => ∫ x, ‖f x * kernelLineLaw_phi i x‖ ∂unitProb := by
    refine Summable.of_nonneg_of_le (fun i => integral_nonneg fun x => norm_nonneg _)
      (fun i => ?_) (kernelLineLaw_widths.mul_left B)
    have h4 := integral_mono (hFi i).norm (integrable_const _) (hb i)
    simpa using h4
  have h5 := (hasSum_integral_of_summable_integral_norm hFi hFs).mul_left (1 / 4)
  have h6 := h3.unique h5
  have h7 : (∫ x, f x * kernelLineLaw_h x ∂unitProb) =
      1 / 8 * ∫ x, (∑' i, f x * kernelLineLaw_phi i x) ∂unitProb := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [kernelLineLaw_h]
    rw [tsum_mul_left]
    ring
  rw [h7]
  linarith

/-- The one-dimensional part of Lemma 3.1. -/
theorem lineLaw_spec : ∃ κ : ℝ, 0 < κ ∧ LineLaw κ lineLaw := by
  obtain ⟨κ, hκ, hg⟩ := kernelLineLaw_gaps
  refine ⟨κ, hκ, ?_⟩
  exact
    { prob := kernelLineLaw_prob
      fst := kernelLineLaw_fst
      swap := kernelLineLaw_swap
      flip := kernelLineLaw_flip
      sum := kernelLineLaw_ae (fun _ _ => rfl) (fun _ _ h _ _ => h)
      chord := kernelLineLaw_chord
      mid_le := kernelLineLaw_mid
      pos_y := fun _ hf => kernelLineLaw_pos_y hf
      pos_u := fun _ hf => kernelLineLaw_pos_u hf
      gap_const := fun f hf => (hg f hf).1
      gap_affine := fun f hf => (hg f hf).2
      drift := ⟨kernelLineLaw_h, kernelLineLaw_h_meas, kernelLineLaw_h_odd,
        kernelLineLaw_h_abs, fun _ hx => kernelLineLaw_h_low hx.1 hx.2,
        fun _ hf => kernelLineLaw_drift hf⟩ }

end CubeMarginal
