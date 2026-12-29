-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.KernelJoin
public import CubeMarginal.Core.KernelLineLaw
public import CubeMarginal.Core.KernelDefs
public import CubeMarginal.Core.KernelProduct
public import CubeMarginal.Core.KernelPower
public import CubeMarginal.Core.KernelDrift

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CubeMarginal

private lemma kernel_isOpen (d : ℕ) : IsOpen (openCube d) := by
  rw [openCube, setOf_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_apply i).abs continuous_const

private lemma kernel_mid_continuous (d : ℕ) : Continuous (@mid d) := by
  unfold mid
  fun_prop

private lemma kernel_chord {d : ℕ} {π : Measure (Vec d × Vec d)}
    (h : ∀ s ∈ Icc (-2 : ℝ) 2,
      ∀ᵐ z ∂π, z.1 + s • (z.2 - z.1) ∈ openCube d) :
    ∀ᵐ z ∂π, ∀ s ∈ Icc (-2 : ℝ) 2,
      z.1 + s • (z.2 - z.1) ∈ openCube d := by
  filter_upwards [h (-2) (by norm_num [mem_Icc]),
    h 2 (by norm_num [mem_Icc])] with z hl hr
  intro s hs i
  have hL : |z.1 i + (-2 : ℝ) * (z.2 i - z.1 i)| < 1 := hl i
  have hR : |z.1 i + (2 : ℝ) * (z.2 i - z.1 i)| < 1 := hr i
  change |z.1 i + s * (z.2 i - z.1 i)| < 1
  rw [abs_lt] at hL hR ⊢
  rcases le_total (0 : ℝ) (z.2 i - z.1 i) with hd | hd
  · constructor
    · exact hL.1.trans_le (add_le_add le_rfl (mul_le_mul_of_nonneg_right hs.1 hd))
    · exact lt_of_le_of_lt (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hs.2 hd)) hR.2
  · constructor
    · exact hR.1.trans_le (add_le_add le_rfl (mul_le_mul_of_nonpos_right hs.2 hd))
    · exact lt_of_le_of_lt (add_le_add le_rfl
        (mul_le_mul_of_nonpos_right hs.1 hd)) hL.2

private lemma kernel_defect_measurable {d : ℕ} {π : Measure (Vec d × Vec d)}
    (hc : ∀ᵐ z ∂π, ∀ s ∈ Icc (-2 : ℝ) 2,
      z.1 + s • (z.2 - z.1) ∈ openCube d)
    {u : Vec d → ℝ} (hu : ConcaveOn ℝ (openCube d) u) :
    AEStronglyMeasurable
      (fun z : Vec d × Vec d => u (mid z) - (u z.1 + u z.2) / 2) π := by
  have ho := kernel_isOpen d
  have hu' : ContinuousOn u (openCube d) := by
    simpa only [ho.interior_eq] using hu.continuousOn_interior
  let S : Set (Vec d × Vec d) :=
    {z | mid z ∈ openCube d ∧ z.1 ∈ openCube d ∧ z.2 ∈ openCube d}
  have hm := kernel_mid_continuous d
  have hs : MeasurableSet S :=
    (ho.measurableSet.preimage hm.measurable).inter
      ((ho.measurableSet.preimage measurable_fst).inter
        (ho.measurableSet.preimage measurable_snd))
  have hS : ∀ᵐ z ∂π, z ∈ S := by
    filter_upwards [hc] with z hz
    refine ⟨?_, ?_, ?_⟩
    · have he : mid z = z.1 + (1 / 2 : ℝ) • (z.2 - z.1) := by
        funext i
        change (1 / 2 : ℝ) * (z.1 i + z.2 i) =
          z.1 i + (1 / 2 : ℝ) * (z.2 i - z.1 i)
        ring
      rw [he]
      exact hz (1 / 2) (by norm_num [mem_Icc])
    · simpa only [zero_smul, add_zero] using hz 0 (by norm_num [mem_Icc])
    · have hy := hz 1 (by norm_num [mem_Icc])
      rw [one_smul, add_comm, sub_add_cancel] at hy
      exact hy
  have cm : ContinuousOn (fun z : Vec d × Vec d => u (mid z)) S :=
    hu'.comp hm.continuousOn (fun _ hz => hz.1)
  have c₁ : ContinuousOn (fun z : Vec d × Vec d => u z.1) S :=
    hu'.comp continuous_fst.continuousOn (fun _ hz => hz.2.1)
  have c₂ : ContinuousOn (fun z : Vec d × Vec d => u z.2) S :=
    hu'.comp continuous_snd.continuousOn (fun _ hz => hz.2.2)
  have hcont : ContinuousOn
      (fun z : Vec d × Vec d => u (mid z) - (u z.1 + u z.2) / 2) S :=
    cm.sub ((c₁.add c₂).div_const 2)
  rw [← Measure.restrict_eq_self_of_ae_mem hS]
  exact hcont.aestronglyMeasurable hs

private lemma kernel_inv_bound {κ a b : ℝ} (hκ : 0 < κ) (h : κ * a ≤ b) :
    a ≤ κ⁻¹ * b := by
  rw [← div_eq_inv_mul, le_div_iff₀ hκ, mul_comm]
  exact h

/-- Lemma 3.1: the random chord of the cube. -/
theorem exists_chordLaw : ∃ p₀ C : ℝ, 2 < p₀ ∧ p₀ ≤ 3 ∧ 0 < C ∧
    ∀ d : ℕ, ∃ π : Measure (Vec d × Vec d), ChordLaw p₀ C d π := by
  obtain ⟨κ, hκ, hline⟩ := lineLaw_spec
  obtain ⟨κ', hκ', hspace⟩ := productLaw_spec hκ hline
  obtain ⟨p₀, C, hp₀, hp₃, hC, haff⟩ := spaceLaw_affine hκ'
  refine ⟨p₀, max κ'⁻¹ C, hp₀, hp₃, hC.trans_le (le_max_right _ _), ?_⟩
  intro d
  let Q := productLaw d lineLaw
  have hQ : SpaceLaw κ' d Q := hspace d
  letI : IsProbabilityMeasure Q := hQ.prob
  let proj : Four (Vec d) → Vec d × Vec d := fun z => (z.x, z.y)
  have hp : Measurable proj := by
    unfold proj Four.x Four.y
    fun_prop
  have hm : Measurable (@mid d) := (kernel_mid_continuous d).measurable
  have hc : ∀ᵐ z ∂Q.map proj, ∀ s ∈ Icc (-2 : ℝ) 2,
      z.1 + s • (z.2 - z.1) ∈ openCube d := by
    apply kernel_chord
    intro s hs
    have hmeas : Measurable (fun z : Vec d × Vec d =>
        z.1 + s • (z.2 - z.1)) := by
      fun_prop
    rw [ae_map_iff hp.aemeasurable]
    · filter_upwards [hQ.chord] with z hz
      exact hz s hs
    · exact (kernel_isOpen d).measurableSet.preimage hmeas
  refine ⟨Q.map proj, ?_, ?_, ?_, hc, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_⟩
    rw [Measure.map_apply hp MeasurableSet.univ, preimage_univ, measure_univ]
  · rw [Measure.map_map measurable_fst hp]
    exact hQ.fst
  · have hswap : Measurable (Four.swap (E := Vec d)) := by
      unfold Four.swap
      fun_prop
    have hswap' : Measurable (Prod.swap : Vec d × Vec d → Vec d × Vec d) := by
      fun_prop
    rw [Measure.map_map hswap' hp]
    change Q.map (proj ∘ Four.swap) = Q.map proj
    rw [← Measure.map_map hp hswap, hQ.swap]
  · refine ⟨(2 : ℝ≥0∞) ^ d, by finiteness, ?_⟩
    rw [Measure.map_map hm hp]
    exact hQ.mid_le
  · intro f hf hb
    have hi : Measurable (fun z : Vec d × Vec d => (f z.1 - f z.2) ^ 2) := by
      fun_prop
    rw [integral_map hp.aemeasurable hi.aestronglyMeasurable]
    refine (kernel_inv_bound hκ' (hQ.gap_const f hf hb)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_max_left _ _)
      (integral_nonneg fun _ => sq_nonneg _)
  · intro m f hf hb p hpp
    have hg : Measurable (fun z : Vec d × Vec d =>
        f z.1 + f z.2 - (2 : ℝ) • f (mid z)) := by
      fun_prop
    have hn : Measurable (@sqNorm m) := by
      unfold sqNorm
      fun_prop
    have hi : Measurable (fun z : Vec d × Vec d =>
        sqNorm (f z.1 + f z.2 - (2 : ℝ) • f (mid z)) ^ (p / 2)) :=
      (hn.comp hg).pow_const (p / 2)
    rw [integral_map hp.aemeasurable hi.aestronglyMeasurable]
    refine (haff d Q hQ m f hf hb p hpp).trans ?_
    apply mul_le_mul_of_nonneg_right (le_max_right _ _)
    apply integral_nonneg
    intro z
    apply Real.rpow_nonneg
    unfold sqNorm
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  · intro u hu hb
    rw [integral_map hp.aemeasurable (kernel_defect_measurable hc hu)]
    exact productLaw_defect hline d hu hb

end CubeMarginal
