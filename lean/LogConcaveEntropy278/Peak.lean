-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Basic
public import LogConcaveEntropy278.Affine
public import LogConcaveEntropy278.Port.TauCeti.Analysis.Convex.Measure

@[expose] public section
noncomputable section

open MeasureTheory Filter Set
open scoped Topology

namespace LogConcaveEntropy278

variable {n : ℕ} {f : Affine.Vec n → ℝ}

private theorem positive_set_interior_nonempty (hn : ∀ x, 0 ≤ f x) (hm : (∫ x, f x) = 1)
    (hc : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x))) :
    (interior {x | 0 < f x}).Nonempty := by
  have hi : Integrable f volume := Integrable.of_integral_ne_zero (hm ▸ one_ne_zero)
  apply (hc.1.addHaar_pos_iff_interior_nonempty (μ := volume)).mp
  have hs : Function.support f = {x | 0 < f x} := by
    ext x
    exact (hn x).lt_iff_ne'.symm
  rw [← hs, ← integral_pos_iff_support_of_nonneg hn hi, hm]
  exact zero_lt_one

private theorem compact_superlevel_of_interior (hi : Integrable f volume)
    (hu : UpperSemicontinuous f)
    (hc : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x)))
    {x : Affine.Vec n} (hx : x ∈ interior {y | 0 < f y})
    {s : ℝ} (hs : 0 < s) (hsx : s < f x) : IsCompact {y | s ≤ f y} := by
  have he : {y | s ≤ f y} = {y | 0 < f y ∧ Real.log s ≤ Real.log (f y)} := by
    ext y
    exact ⟨fun h => ⟨hs.trans_le h, Real.log_le_log hs h⟩,
      fun h => (Real.log_le_log_iff hs h.1).mp h.2⟩
  have hconv : Convex ℝ {y | s ≤ f y} := by
    rw [he]
    exact hc.convex_ge (Real.log s)
  have hint : (interior {y | s ≤ f y}).Nonempty := by
    refine ⟨x, mem_interior_iff_mem_nhds.mpr ?_⟩
    have hlog := hc.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx)
    filter_upwards [mem_interior_iff_mem_nhds.mp hx,
      hlog.eventually (lt_mem_nhds (Real.log_lt_log hs hsx))] with y hy hy'
    exact (Real.log_le_log_iff hs hy).mp hy'.le
  have hb := (Measure.isBounded_iff_measure_ne_top_of_convex volume hconv hint).mpr
    (hi.measure_ge_lt_top hs).ne
  exact Metric.isCompact_iff_isClosed_bounded.mpr ⟨hu.isClosed_preimage s, hb⟩

/-- Every positive superlevel is compact, including at the maximum. -/
theorem compact_superlevel (hn : ∀ x, 0 ≤ f x) (hm : (∫ x, f x) = 1)
    (hu : UpperSemicontinuous f)
    (hc : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x)))
    {t : ℝ} (ht : 0 < t) : IsCompact {x | t ≤ f x} := by
  obtain ⟨x, hx⟩ := positive_set_interior_nonempty hn hm hc
  have hx' : 0 < f x := interior_subset hx
  have hi : Integrable f volume := Integrable.of_integral_ne_zero (hm ▸ one_ne_zero)
  have hk := compact_superlevel_of_interior hi hu hc hx
    (lt_min ht (half_pos hx')) ((min_le_right _ _).trans_lt (div_two_lt_of_pos hx'))
  exact hk.of_isClosed_subset (hu.isClosed_preimage t) fun z (hz : t ≤ f z) =>
    (min_le_left t (f x / 2)).trans hz

/-- An upper semicontinuous log-concave probability density attains a positive maximum. -/
theorem exists_mode (hn : ∀ x, 0 ≤ f x) (hm : (∫ x, f x) = 1)
    (hu : UpperSemicontinuous f)
    (hc : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x))) :
    ∃ x₀, 0 < f x₀ ∧ ∀ x, f x ≤ f x₀ := by
  obtain ⟨y, hy⟩ := positive_set_interior_nonempty hn hm hc
  have hy' : 0 < f y := interior_subset hy
  have hk := compact_superlevel hn hm hu hc (half_pos hy')
  have hne : {x | f y / 2 ≤ f x}.Nonempty := ⟨y, (div_two_lt_of_pos hy').le⟩
  obtain ⟨x₀, hx₀, hmax⟩ := UpperSemicontinuousOn.exists_isMaxOn hne hk
    (hu.upperSemicontinuousOn _)
  refine ⟨x₀, (half_pos hy').trans_le hx₀, fun x => ?_⟩
  rcases le_total (f y / 2) (f x) with hx | hx
  · exact hmax hx
  · exact hx.trans hx₀

end LogConcaveEntropy278
