-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Basic
public import LogConcaveEntropy278.Box
public import LogConcaveEntropy278.Port.TauCeti.Analysis.Convex.Measure

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology

namespace LogConcaveEntropy278.Cube

open LogConcaveEntropy278.Affine

variable {n k : ℕ} {f : Vec n → ℝ} {M : ℝ}

/-- In positive fiber dimension, the cube constraint is a single sup-norm inequality. -/
theorem mem_region_roof_iff (hk : 0 < k) (z : Vec n × Vec k) :
    z ∈ region (roof f M k) k ↔ 0 < f z.1 ∧
      Real.log M - k + k * ‖z.2‖ ≤ Real.log (f z.1) := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hbox : z ∈ region (roof f M k) k ↔ ‖z.2‖ ≤ roof f M k z.1 :=
    (pi_norm_le_iff_of_nonempty z.2).symm
  rw [hbox, roof]
  split_ifs with hx
  · rw [and_iff_right hx, le_sub_comm, div_le_iff₀ hk']
    constructor <;> intro h <;> linarith only [h]
  · simp [hx, show ¬ ‖z.2‖ ≤ -1 by linarith [norm_nonneg z.2]]

theorem isClosed_region_roof (hu : UpperSemicontinuous f) (hk : 0 < k) :
    IsClosed (region (roof f M k) k) := by
  let g (z : Vec n × Vec k) := (z.1, Real.exp (Real.log M - k + k * ‖z.2‖))
  have hg : Continuous g := by unfold g; fun_prop
  have he : region (roof f M k) k = g ⁻¹' {p : Vec n × ℝ | p.2 ≤ f p.1} := by
    ext z
    rw [mem_region_roof_iff hk]
    change _ ↔ Real.exp (Real.log M - k + k * ‖z.2‖) ≤ f z.1
    exact ⟨fun h => (Real.le_log_iff_exp_le h.1).mp h.2, fun h =>
      let hx := (Real.exp_pos _).trans_le h
      ⟨hx, (Real.le_log_iff_exp_le hx).mpr h⟩⟩
  rw [he]
  exact hu.isClosed_hypograph.preimage hg

theorem convex_region_roof
    (hc : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x))) (hk : 0 < k) :
    Convex ℝ (region (roof f M k) k) := by
  intro x hx y hy s t hs ht hst
  rw [mem_region_roof_iff hk] at hx hy ⊢
  refine ⟨hc.1 hx.1 hy.1 hs ht hst, ?_⟩
  have hlog := hc.2 hx.1 hy.1 hs ht hst
  simp only [smul_eq_mul] at hlog
  have hn := norm_add_le (s • x.2) (t • y.2)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hs, abs_of_nonneg ht] at hn
  have hw := add_le_add (mul_le_mul_of_nonneg_left hx.2 hs)
    (mul_le_mul_of_nonneg_left hy.2 ht)
  change Real.log M - k + k * ‖s • x.2 + t • y.2‖ ≤ Real.log (f (s • x.1 + t • y.1))
  linarith only [hlog, hw, mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg k : (0 : ℝ) ≤ k),
    congrArg (fun a : ℝ => a * (Real.log M - k)) hst]

/-- The lift lies over a positive superlevel set and has vertical radius at most one. -/
theorem measure_region_roof_lt_top (hf : Law volume f) (hM : 0 < M)
    (hbound : ∀ x, f x ≤ M) (hk : 0 < k) :
    (volume.prod volume) (region (roof f M k) k) < ⊤ := by
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hsub : region (roof f M k) k ⊆
      {x | Real.exp (Real.log M - k) ≤ f x} ×ˢ Metric.closedBall (0 : Vec k) 1 := by
    intro z hz
    obtain ⟨hx, h⟩ := (mem_region_roof_iff hk z).mp hz
    constructor
    · exact (Real.le_log_iff_exp_le hx).mp
        ((le_add_of_nonneg_right (mul_nonneg hk'.le (norm_nonneg z.2))).trans h)
    · rw [Metric.mem_closedBall, dist_zero_right]
      apply le_of_mul_le_mul_left _ hk'
      have hlog := (Real.log_le_log_iff hx hM).mpr (hbound z.1)
      linarith only [h, hlog]
  refine lt_of_le_of_lt (measure_mono hsub) ?_
  rw [Measure.prod_prod]
  exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top
    (hf.integrable.measure_ge_lt_top (Real.exp_pos _)).ne measure_closedBall_lt_top.ne)

/-- Any interior point of the positive set gives an interior point of the lift
once the fiber dimension exceeds its log-density deficit. -/
theorem mem_interior_region_roof
    (hc : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x)))
    {x : Vec n} (hx : x ∈ interior {u | 0 < f u}) (hk : 0 < k)
    (hgap : Real.log M - Real.log (f x) < k) :
    (x, (0 : Vec k)) ∈ interior (region (roof f M k) k) := by
  have hfst : ContinuousAt (Prod.fst : Vec n × Vec k → Vec n) (x, 0) :=
    continuous_fst.continuousAt
  have hlog : ContinuousAt (fun u => Real.log (f u)) x :=
    hc.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hx)
  have hlog' : ContinuousAt (fun z : Vec n × Vec k => Real.log (f z.1)) (x, 0) :=
    hlog.tendsto.comp hfst.tendsto
  have hnorm : ContinuousAt (fun z : Vec n × Vec k =>
      Real.log M - k + k * ‖z.2‖) (x, 0) := by fun_prop
  have hlt : Real.log M - k + k * ‖(0 : Vec k)‖ < Real.log (f x) := by
    rw [norm_zero, mul_zero, add_zero]
    exact sub_lt_comm.mp hgap
  apply mem_interior_iff_mem_nhds.mpr
  filter_upwards [hfst (mem_interior_iff_mem_nhds.mp hx), hnorm.eventually_lt hlog' hlt]
    with z hz hz'
  exact (mem_region_roof_iff hk z).mpr ⟨hz, hz'.le⟩

/-- For all sufficiently large fiber dimensions the cube lift is a compact convex
set of positive volume. The positive set of the density may be asymmetric. -/
theorem eventually_region_roof_body (hf : Law volume f) (hu : UpperSemicontinuous f)
    (hc : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x)))
    (hM : 0 < M) (hbound : ∀ x, f x ≤ M) :
    ∀ᶠ k : ℕ in atTop, let K := region (roof f M k) k
      IsCompact K ∧ Convex ℝ K ∧ 0 < (volume.prod volume).real K := by
  have hfull : (interior {x | 0 < f x}).Nonempty := by
    apply (hc.1.addHaar_pos_iff_interior_nonempty (μ := volume)).mp
    have hs : Function.support f = {x | 0 < f x} := by
      ext x
      exact (lt_iff_le_and_ne.trans (and_iff_right (hf.nonneg x)) |>.trans ne_comm).symm
    rw [← hs, ← integral_pos_iff_support_of_nonneg hf.nonneg hf.integrable, hf.mass]
    exact zero_lt_one
  obtain ⟨x, hx⟩ := hfull
  filter_upwards [eventually_gt_atTop 0, tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (Real.log M - Real.log (f x)))] with k hk hgap
  let K := region (roof f M k) k
  have hi : (interior K).Nonempty := ⟨(x, 0), mem_interior_region_roof hc hx hk hgap⟩
  have hconv : Convex ℝ K := convex_region_roof hc hk
  have hfin := (measure_region_roof_lt_top hf hM hbound hk).ne
  have hb := (Measure.isBounded_iff_measure_ne_top_of_convex
    (volume.prod volume) hconv hi).mpr hfin
  have hpos : 0 < (volume.prod volume) K := hconv.addHaar_pos_iff_interior_nonempty.mpr hi
  exact ⟨Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_region_roof hu hk, hb⟩,
    hconv, ENNReal.toReal_pos hpos.ne' hfin⟩

end LogConcaveEntropy278.Cube
