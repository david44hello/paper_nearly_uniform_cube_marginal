-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.FiberMarginal
public import CubeMarginal.Core.FiberLaw
public import CubeMarginal.Core.FiberContinuity
public import CubeMarginal.Core.MatrixLogFirst
public import CubeMarginal.Core.MatrixLogContinuous
public import CubeMarginal.Core.MatrixLogSecond

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

variable {d m : ℕ} {r : ℝ} {F : Vec d → Set (Vec m)}

/-- The indicator of the total body of a moving family. -/
def movingWeight (r : ℝ) (F : Vec d → Set (Vec m)) : Vec d × Vec m → ℝ :=
  {z | z.1 ∈ box d r ∧ z.2 ∈ F z.1}.indicator fun _ => 1

private lemma movingRegular_box (hr : 1 < r) :
    box d r = Metric.ball (0 : Vec d) r := by
  ext x
  simp only [box, mem_setOf_eq, mem_ball_zero_iff,
    pi_norm_lt_iff (zero_lt_one.trans hr), Real.norm_eq_abs]

private lemma movingRegular_open (hr : 1 < r) : IsOpen (box d r) := by
  rw [movingRegular_box hr]
  exact Metric.isOpen_ball

private lemma movingRegular_zero (hr : 1 < r) : (0 : Vec d) ∈ box d r := by
  rw [movingRegular_box hr]
  exact Metric.mem_ball_self (zero_lt_one.trans hr)

private lemma movingRegular_neg {x : Vec d} (hx : x ∈ box d r) :
    -x ∈ box d r := by
  intro i
  simpa only [Pi.neg_apply, abs_neg] using hx i

private lemma movingRegular_convex (hr : 1 < r) (h : MovingBody r F) :
    Convex ℝ {z : Vec d × Vec m | z.1 ∈ box d r ∧ z.2 ∈ F z.1} := by
  have hb : Convex ℝ (box d r) := by
    rw [movingRegular_box hr]
    exact convex_ball _ _
  intro u hu v hv a b ha h_b hab
  refine ⟨hb hu.1 hv.1 ha h_b hab, ?_⟩
  change a • u.2 + b • v.2 ∈ F (a • u.1 + b • v.1)
  rw [show a = 1 - b by linarith]
  exact h.moving u.1 hu.1 v.1 hv.1 b ⟨h_b, by linarith⟩ u.2 hu.2 v.2 hv.2

-- The frontier of the total convex set is null. Fubini and the positive
-- volume of each section give a point of the set outside its frontier.
private lemma movingRegular_interior_nonempty (hr : 1 < r) (h : MovingBody r F) :
    (interior {z : Vec d × Vec m | z.1 ∈ box d r ∧ z.2 ∈ F z.1}).Nonempty := by
  let C := {z : Vec d × Vec m | z.1 ∈ box d r ∧ z.2 ∈ F z.1}
  have hnull := (movingRegular_convex hr h).addHaar_frontier
    ((volume : Measure (Vec d)).prod (volume : Measure (Vec m)))
  have hae := Measure.ae_ae_of_ae_prod (measure_eq_zero_iff_ae_notMem.mp hnull)
  have hb : volume (box d r) ≠ 0 :=
    (movingRegular_open (d := d) hr).measure_ne_zero volume
      ⟨0, movingRegular_zero hr⟩
  obtain ⟨x, hx, hx'⟩ := ((frequently_ae_mem_iff.mpr hb).and_eventually hae).exists
  have hpos : 0 < volume (F x) :=
    Measure.measure_pos_of_nonempty_interior volume (h.body x hx).interior_nonempty
  obtain ⟨y, hy, hy'⟩ :=
    ((frequently_ae_mem_iff.mpr hpos.ne').and_eventually hx').exists
  have hxy : (x, y) ∈ C := ⟨hx, hy⟩
  exact ⟨(x, y), (mem_interior_iff_notMem_frontier hxy).mpr hy'⟩

-- Extend the segment from a through an interior point x slightly past x.
private lemma movingRegular_extend {S : Set (Vec d)} {x : Vec d}
    (hx : x ∈ interior S) (a : Vec d) :
    ∃ b ∈ S, x ∈ openSegment ℝ a b := by
  have h1 := AffineMap.lineMap_apply_one (k := ℝ) a x
  obtain ⟨t, ht, htS⟩ := AffineMap.lineMap_continuous.tendsto' _ _ h1
    |>.eventually_mem (mem_interior_iff_mem_nhds.mp hx) |>.exists_gt
  have him : x ∈ (AffineMap.lineMap (k := ℝ) a x) '' openSegment ℝ 0 t :=
    ⟨1, Ioo_subset_openSegment ⟨zero_lt_one, ht⟩, h1⟩
  rw [image_openSegment, AffineMap.lineMap_apply_zero] at him
  exact ⟨_, htS, him⟩

-- Every point of the open base has an interior point of the total set above it.
private lemma movingRegular_above (hr : 1 < r) (h : MovingBody r F)
    {x : Vec d} (hx : x ∈ box d r) :
    ∃ y : Vec m, (x, y) ∈
      interior {z : Vec d × Vec m | z.1 ∈ box d r ∧ z.2 ∈ F z.1} := by
  let C := {z : Vec d × Vec m | z.1 ∈ box d r ∧ z.2 ∈ F z.1}
  obtain ⟨⟨a, w⟩, haw⟩ := movingRegular_interior_nonempty hr h
  have hxi : x ∈ interior (box d r) := by
    rwa [(movingRegular_open (d := d) hr).interior_eq]
  obtain ⟨b, hb, s, t, hs, ht, hst, heq⟩ := movingRegular_extend hxi a
  obtain ⟨v, hv⟩ := (h.body b hb).interior_nonempty
  have hbv : (b, v) ∈ C := ⟨hb, interior_subset hv⟩
  have hi := (movingRegular_convex hr h).combo_interior_self_mem_interior
    haw hbv hs ht.le hst
  change (s • a + t • b, s • w + t • v) ∈ interior C at hi
  rw [heq] at hi
  exact ⟨_, hi⟩

private lemma movingRegular_vertical (hr : 1 < r) (h : MovingBody r F)
    {x : Vec d} {u v : Vec m}
    (hu : (x, u) ∈ interior {z : Vec d × Vec m | z.1 ∈ box d r ∧ z.2 ∈ F z.1})
    (hv : (x, v) ∈ closure {z : Vec d × Vec m | z.1 ∈ box d r ∧ z.2 ∈ F z.1}) :
    ∀ y ∈ openSegment ℝ u v, (x, y) ∈
      interior {z : Vec d × Vec m | z.1 ∈ box d r ∧ z.2 ∈ F z.1} := by
  let C := {z : Vec d × Vec m | z.1 ∈ box d r ∧ z.2 ∈ F z.1}
  rintro y ⟨a, b, ha, hb, hab, rfl⟩
  have hi := (movingRegular_convex hr h).combo_interior_closure_mem_interior
    hu hv ha hb.le hab
  change (a • x + b • x, a • u + b • v) ∈ interior C at hi
  rwa [← add_smul, hab, one_smul] at hi

private lemma movingRegular_interior (hr : 1 < r) (h : MovingBody r F)
    {x : Vec d} (hx : x ∈ box d r) {y : Vec m} (hy : y ∈ interior (F x)) :
    (x, y) ∈ interior {z : Vec d × Vec m | z.1 ∈ box d r ∧ z.2 ∈ F z.1} := by
  obtain ⟨u, hu⟩ := movingRegular_above hr h hx
  obtain ⟨v, hv, hseg⟩ := movingRegular_extend hy u
  have hv' : (x, v) ∈ {z : Vec d × Vec m | z.1 ∈ box d r ∧ z.2 ∈ F z.1} :=
    ⟨hx, hv⟩
  exact movingRegular_vertical hr h hu (subset_closure hv') y hseg

private lemma movingRegular_closed (hr : 1 < r) (h : MovingBody r F)
    {x : Vec d} (hx : x ∈ box d r) {y : Vec m}
    (hy : (x, y) ∈ closure {z : Vec d × Vec m | z.1 ∈ box d r ∧ z.2 ∈ F z.1}) :
    y ∈ F x := by
  obtain ⟨u, hu⟩ := movingRegular_above hr h hx
  have hseg : openSegment ℝ u y ⊆ F x := by
    intro v hv
    exact (interior_subset (movingRegular_vertical hr h hu hy v hv)).2
  exact closure_minimal hseg (h.body x hx).compact.isClosed
    (segment_subset_closure_openSegment (right_mem_segment ℝ u y))

private lemma movingRegular_measurableSet (hr : 1 < r) (h : MovingBody r F) :
    MeasurableSet {z : Vec d × Vec m | z.1 ∈ box d r ∧ z.2 ∈ F z.1} := by
  let C := {z : Vec d × Vec m | z.1 ∈ box d r ∧ z.2 ∈ F z.1}
  have heq : C = closure C ∩ Prod.fst ⁻¹' box d r := by
    apply Set.ext
    rintro ⟨x, y⟩
    constructor
    · intro hz
      exact ⟨subset_closure hz, hz.1⟩
    · intro hz
      exact ⟨hz.2, movingRegular_closed hr h hz.2 hz.1⟩
  change MeasurableSet C
  rw [heq]
  exact isClosed_closure.measurableSet.inter
    ((movingRegular_open (d := d) hr).measurableSet.preimage measurable_fst)

private lemma movingRegular_measurable (hr : 1 < r) (h : MovingBody r F) :
    Measurable (movingWeight r F) := by
  unfold movingWeight
  exact measurable_const.indicator (movingRegular_measurableSet hr h)

-- Fix an interior point (0,w). For a sufficiently small fixed t > 0,
-- (-t • x,w) belongs to the total set for every x in the box.
-- Interpolating with (x,y) gives a fixed affine image of y in F 0.
private lemma movingRegular_cover (hr : 1 < r) (h : MovingBody r F) :
    ∃ K : Set (Vec m), IsCompact K ∧ ∀ x ∈ box d r, F x ⊆ K := by
  let C := {z : Vec d × Vec m | z.1 ∈ box d r ∧ z.2 ∈ F z.1}
  have h0 : (0 : Vec d) ∈ box d r := movingRegular_zero hr
  obtain ⟨w, hw⟩ := movingRegular_above hr h h0
  have hn : ∀ᶠ a in 𝓝 (0 : Vec d), (a, w) ∈ C :=
    ((Continuous.prodMk_left w).tendsto (0 : Vec d)).eventually_mem
      (mem_interior_iff_mem_nhds.mp hw)
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff_ball.mp hn
  have hr0 : 0 < r := zero_lt_one.trans hr
  let t := δ / r
  have ht : 0 < t := div_pos hδ hr0
  let s := t / (1 + t)
  have ht1 : 0 < 1 + t := by linarith
  have hs : 0 < s := div_pos ht ht1
  have hs1 : s < 1 := (div_lt_one ht1).mpr (by linarith)
  have hst : (1 - s) * t = s := by
    have he : s * (1 + t) = t := div_mul_cancel₀ t ht1.ne'
    linarith
  let g : Vec m → Vec m := fun z => s⁻¹ • (z - (1 - s) • w)
  have hg : Continuous g := by
    unfold g
    fun_prop
  refine ⟨g '' F 0, (h.body 0 h0).compact.image hg, ?_⟩
  intro x hx y hy
  have hxn : ‖x‖ < r := by
    rw [← mem_ball_zero_iff, ← movingRegular_box hr]
    exact hx
  have ha : -(t • x) ∈ box d r ∧ w ∈ F (-(t • x)) := by
    apply hd
    rw [mem_ball_zero_iff, norm_neg, norm_smul, Real.norm_of_nonneg ht.le]
    exact (mul_lt_mul_of_pos_left hxn ht).trans_eq (div_mul_cancel₀ δ hr0.ne')
  have hm := h.moving _ ha.1 x hx s ⟨hs.le, hs1.le⟩ w ha.2 y hy
  rw [smul_neg, smul_smul, hst, neg_add_cancel] at hm
  refine ⟨_, hm, ?_⟩
  unfold g
  rw [add_sub_cancel_left, inv_smul_smul₀ hs.ne']

private lemma movingRegular_integrable (hr : 1 < r) (h : MovingBody r F) :
    Integrable (movingWeight r F) := by
  let C := {z : Vec d × Vec m | z.1 ∈ box d r ∧ z.2 ∈ F z.1}
  obtain ⟨K, hK, hcover⟩ := movingRegular_cover hr h
  have hsub : C ⊆ Metric.closedBall (0 : Vec d) r ×ˢ K := by
    rintro ⟨x, y⟩ hz
    refine ⟨Metric.ball_subset_closedBall ?_, hcover x hz.1 hz.2⟩
    change x ∈ Metric.ball (0 : Vec d) r
    rw [← movingRegular_box hr]
    exact hz.1
  have hfin : volume C < ⊤ :=
    (measure_mono hsub).trans_lt
      ((isCompact_closedBall (0 : Vec d) r).prod hK).measure_lt_top
  unfold movingWeight
  rw [integrable_indicator_iff (movingRegular_measurableSet hr h)]
  exact integrableOn_const hfin.ne

private lemma movingRegular_logConcave {C : Set (Vec d × Vec m)} (hc : Convex ℝ C) :
    LogConcave (C.indicator fun _ => (1 : ℝ)) := by
  have hn : ∀ z, 0 ≤ C.indicator (fun _ => (1 : ℝ)) z :=
    Set.indicator_nonneg (fun _ _ => zero_le_one)
  intro x y t ht ht'
  by_cases hx : x ∈ C
  · by_cases hy : y ∈ C
    · have hz := hc hx hy (sub_pos.mpr ht').le ht.le (sub_add_cancel 1 t)
      simp only [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hz,
        Real.one_rpow, one_mul, le_refl]
    · rw [indicator_of_notMem hy, Real.zero_rpow ht.ne', mul_zero]
      exact hn _
  · rw [indicator_of_notMem hx, Real.zero_rpow (sub_pos.mpr ht').ne', zero_mul]
    exact hn _

private lemma movingRegular_even (h : MovingBody r F) :
    ∀ z, movingWeight r F (-z) = movingWeight r F z := by
  let C := {z : Vec d × Vec m | z.1 ∈ box d r ∧ z.2 ∈ F z.1}
  have hneg : ∀ z ∈ C, -z ∈ C := by
    intro z hz
    exact ⟨movingRegular_neg hz.1, (h.symm z.1 hz.1 z.2).mp hz.2⟩
  intro z
  change C.indicator (fun _ => (1 : ℝ)) (-z) = C.indicator (fun _ => (1 : ℝ)) z
  by_cases hz : z ∈ C
  · rw [indicator_of_mem (hneg z hz), indicator_of_mem hz]
  · have hn : -z ∉ C := by
      intro hn
      exact hz (by simpa only [neg_neg] using hneg _ hn)
    rw [indicator_of_notMem hn, indicator_of_notMem hz]

private lemma movingRegular_slice {x : Vec d} (hx : x ∈ box d r) (y : Vec m) :
    movingWeight r F (x, y) = (F x).indicator (fun _ => (1 : ℝ)) y := by
  by_cases hy : y ∈ F x <;> simp [movingWeight, Set.indicator, hx, hy]

private lemma movingRegular_pos (h : MovingBody r F) {x : Vec d} (hx : x ∈ box d r) :
    0 < volume.real (F x) := by
  exact ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior volume
      (h.body x hx).interior_nonempty).ne'
    (h.body x hx).compact.measure_ne_top

private lemma movingRegular_section (h : MovingBody r F) {x : Vec d}
    (hx : x ∈ box d r) :
    marginal (movingWeight r F) x = volume.real (F x) ∧ 0 < volume.real (F x) ∧
      fiber (movingWeight r F) x = unif (F x) := by
  have hm : marginal (movingWeight r F) x = volume.real (F x) := by
    unfold marginal
    simp_rw [movingRegular_slice (F := F) hx]
    exact integral_indicator_one (h.body x hx).compact.measurableSet
  refine ⟨hm, movingRegular_pos h hx, ?_⟩
  funext y
  unfold fiber unif
  rw [hm, movingRegular_slice hx]
  by_cases hy : y ∈ F x <;> simp [hy, one_div]

private lemma movingRegular_concave (h : MovingBody r F)
    (hp : Regular (movingWeight r F) r) :
    ConcaveOn ℝ (box d r) (volLog F) := by
  let c := (∫ z, Real.log (relDensity (movingWeight r F) z) ∂cubeProb d) -
    Real.log ((2 : ℝ) ^ d)
  apply (hp.logRatio_concave.add_const c).congr
  intro x hx
  obtain ⟨hm, hpos, _⟩ := movingRegular_section h hx
  change logRatio (movingWeight r F) x + c = volLog F x
  dsimp only [logRatio, relDensity, volLog, c]
  rw [hm, Real.log_mul (by positivity) hpos.ne']
  ring

private lemma movingRegular_posDef (h : MovingBody r F)
    (hp : Regular (movingWeight r F) r) {x : Vec d} (hx : x ∈ box d r) :
    (cov (unif (F x))).PosDef := by
  rw [← (movingRegular_section h hx).2.2]
  exact (hp.fiber_law hx).2.2.2.2.2.2

private lemma movingRegular_mean_continuous (h : MovingBody r F)
    (hp : Regular (movingWeight r F) r) :
    ContinuousOn (secMean F) (box d r) := by
  apply hp.mean_continuous.congr
  intro x hx
  exact congrArg mean (movingRegular_section h hx).2.2.symm

private lemma movingRegular_log_continuous (h : MovingBody r F)
    (hp : Regular (movingWeight r F) r) :
    ContinuousOn (secLog F) (box d r) := by
  have hc : ContinuousOn (fun x => cov (unif (F x))) (box d r) := by
    apply hp.cov_continuous.congr
    intro x hx
    exact congrArg cov (movingRegular_section h hx).2.2.symm
  have hl : ContinuousOn (fun x => matLog (cov (unif (F x)))) (box d r) :=
    matLog_continuousOn.comp' hc (fun _ hx => movingRegular_posDef h hp hx)
  have hf : Continuous (flat (m := m)) := by
    apply continuous_pi
    intro p
    exact (continuous_id : Continuous (fun A : Mat m => A)).matrix_elem
      (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2
  exact hf.comp_continuousOn' hl

-- Inside the box the frontier of the total set meets a section only
-- on the frontier of that section.
private lemma movingRegular_ae_continuous (hr : 1 < r) (h : MovingBody r F)
    {x : Vec d} (hx : x ∈ box d r) :
    ∀ᵐ y : Vec m, ContinuousAt (fun a => movingWeight r F (a, y)) x := by
  let C := {z : Vec d × Vec m | z.1 ∈ box d r ∧ z.2 ∈ F z.1}
  have hnull := (h.body x hx).convex.addHaar_frontier volume
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with y hy
  have hxy : (x, y) ∉ frontier C := by
    intro hf
    exact hy ⟨subset_closure (movingRegular_closed hr h hx hf.1),
      fun hi => hf.2 (movingRegular_interior hr h hx hi)⟩
  have hc : ContinuousOn (fun _ : Vec d × Vec m => (1 : ℝ)) (interior C) :=
    continuousOn_const
  have hw : ContinuousAt (movingWeight r F) (x, y) :=
    hc.continuousAt_indicator hxy
  exact hw.comp' (f := fun a : Vec d => (a, y)) (x := x)
    (Continuous.prodMk_left y).continuousAt

-- A continuous integrand is bounded on the product of a compact
-- neighbourhood of x and the common compact set containing the sections.
private lemma movingRegular_integral (hr : 1 < r) (h : MovingBody r F)
    {g : Vec d × Vec m → ℝ} (hg : ContinuousOn g (Prod.fst ⁻¹' box d r)) :
    ContinuousOn (fun x => ∫ y : Vec m, g (x, y) * movingWeight r F (x, y))
      (box d r) := by
  obtain ⟨K, hK, hcover⟩ := movingRegular_cover hr h
  intro x hx
  obtain ⟨L, hL, hxL, hsub⟩ :=
    exists_compact_subset (movingRegular_open (d := d) hr) hx
  have hg' : ContinuousOn g (L ×ˢ K) :=
    hg.mono (fun _ hz => hsub hz.1)
  obtain ⟨B, hB⟩ := (hL.prod hK).exists_bound_of_continuousOn hg'
  let bound : Vec m → ℝ := K.indicator fun _ => |B|
  have hbound : Integrable bound := by
    unfold bound
    rw [integrable_indicator_iff hK.measurableSet]
    exact integrableOn_const hK.measure_ne_top
  let φ : Vec d → Vec m → ℝ := fun a y => g (a, y) * movingWeight r F (a, y)
  refine MeasureTheory.continuousWithinAt_of_dominated
    (μ := volume) (F := φ) (s := box d r) (x₀ := x) (bound := bound)
    ?_ ?_ hbound ?_
  · filter_upwards [self_mem_nhdsWithin] with a ha
    have hga : Continuous (fun y : Vec m => g (a, y)) :=
      hg.comp_continuous (Continuous.prodMk_right a) (fun _ => ha)
    have hwa : Measurable (fun y : Vec m => movingWeight r F (a, y)) :=
      (movingRegular_measurable hr h).comp (Continuous.prodMk_right a).measurable
    exact (hga.measurable.mul hwa).aestronglyMeasurable
  · have hLn : L ∈ 𝓝[box d r] x :=
      mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hxL)
    filter_upwards [hLn] with a ha
    refine ae_of_all _ fun y => ?_
    change ‖g (a, y) * movingWeight r F (a, y)‖ ≤ K.indicator (fun _ => |B|) y
    rw [movingRegular_slice (hsub ha)]
    by_cases hy : y ∈ F a
    · have hyK := hcover a (hsub ha) hy
      rw [indicator_of_mem hy, mul_one, indicator_of_mem hyK]
      exact (hB (a, y) ⟨ha, hyK⟩).trans (le_abs_self B)
    · rw [indicator_of_notMem hy, mul_zero, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => abs_nonneg B) y
  · filter_upwards [movingRegular_ae_continuous hr h hx] with y hy
    have hgy : ContinuousOn (fun a : Vec d => g (a, y)) (box d r) :=
      hg.comp' (Continuous.prodMk_left y).continuousOn (fun _ ha => ha)
    exact (hgy x hx).mul hy.continuousWithinAt

private lemma movingRegular_fourth_continuous (hr : 1 < r) (h : MovingBody r F)
    (hv : ContinuousOn (volLog F) (box d r))
    (hm : ContinuousOn (secMean F) (box d r)) :
    ContinuousOn (fun x => fourth (F x)) (box d r) := by
  have hinv : ContinuousOn (fun x => (volume.real (F x))⁻¹) (box d r) := by
    apply hv.neg.rexp.congr
    intro x hx
    change (volume.real (F x))⁻¹ = Real.exp (-(volLog F x))
    rw [volLog, Real.exp_neg, Real.exp_log (movingRegular_pos h hx)]
  let U : Set (Vec d × Vec m) := Prod.fst ⁻¹' box d r
  have hm' : ContinuousOn (fun z : Vec d × Vec m => secMean F z.1) U :=
    hm.comp' continuous_fst.continuousOn (fun _ hz => hz)
  have hinv' : ContinuousOn (fun z : Vec d × Vec m => (volume.real (F z.1))⁻¹) U :=
    hinv.comp' continuous_fst.continuousOn (fun _ hz => hz)
  apply continuousOn_pi.mpr
  intro p
  let i : Fin 4 → Fin m := finFunctionFinEquiv.symm p
  have hprod : ContinuousOn (fun z : Vec d × Vec m =>
      ∏ j : Fin 4, (z.2 (i j) - secMean F z.1 (i j))) U := by
    apply continuousOn_finsetProd
    intro j _
    have he : Continuous (fun y : Vec m => y (i j)) := continuous_apply _
    exact (he.comp continuous_snd).continuousOn.sub (he.comp_continuousOn hm')
  let g : Vec d × Vec m → ℝ := fun z =>
    (∏ j : Fin 4, (z.2 (i j) - secMean F z.1 (i j))) * (volume.real (F z.1))⁻¹
  have hg : ContinuousOn g U := hprod.mul hinv'
  apply (movingRegular_integral hr h hg).congr
  intro x hx
  change (∫ y : Vec m, (∏ j : Fin 4, (y (i j) - secMean F x (i j))) *
      unif (F x) y) = ∫ y : Vec m, g (x, y) * movingWeight r F (x, y)
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  change (∏ j : Fin 4, (y (i j) - secMean F x (i j))) * unif (F x) y =
    g (x, y) * movingWeight r F (x, y)
  rw [movingRegular_slice (F := F) hx y]
  by_cases hy : y ∈ F x <;> simp [unif, hy, g]

private lemma movingRegular_fourth_neg {B D : Set (Vec m)}
    (hm : mean (unif D) = -mean (unif B))
    (hf : ∀ y, unif D (-y) = unif B y) :
    fourth D = fourth B := by
  funext p
  let i : Fin 4 → Fin m := finFunctionFinEquiv.symm p
  let f : Vec m → ℝ := fun y =>
    (∏ j : Fin 4, (y (i j) - mean (unif D) (i j))) * unif D y
  change (∫ y, f y) = ∫ y : Vec m,
    (∏ j : Fin 4, (y (i j) - mean (unif B) (i j))) * unif B y
  rw [← integral_neg_eq_self f volume]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  have hn (a b : ℝ) : -a - -b = -(a - b) := by ring
  simp only [f, hf, hm, Pi.neg_apply, hn, Finset.prod_neg, Finset.card_univ,
    Fintype.card_fin] <;> norm_num

private lemma movingRegular_symmetries (h : MovingBody r F)
    (hp : Regular (movingWeight r F) r) {x : Vec d} (hx : x ∈ box d r) :
    volLog F (-x) = volLog F x ∧ secMean F (-x) = -secMean F x ∧
      secLog F (-x) = secLog F x ∧ fourth (F (-x)) = fourth (F x) := by
  have hnx := movingRegular_neg hx
  have hs := movingRegular_section h hx
  have hsn := movingRegular_section h hnx
  have he : marginal (movingWeight r F) (-x) = marginal (movingWeight r F) x := by
    unfold marginal
    rw [← integral_neg_eq_self (fun y : Vec m => movingWeight r F (-x, y)) volume]
    exact integral_congr_ae (ae_of_all _ fun y => hp.even (x, y))
  have hf : ∀ y, unif (F (-x)) (-y) = unif (F x) y := by
    intro y
    rw [← hsn.2.2, ← hs.2.2]
    unfold fiber
    rw [he, show movingWeight r F (-x, -y) = movingWeight r F (x, y)
      from hp.even (x, y)]
  have hv : volLog F (-x) = volLog F x := by
    unfold volLog
    rw [← hsn.1, ← hs.1, he]
  have hm := hp.symmetries.2.1 x
  have hc := hp.symmetries.2.2 x
  rw [hsn.2.2, hs.2.2] at hm hc
  refine ⟨hv, hm, ?_, movingRegular_fourth_neg hm hf⟩
  unfold secLog
  rw [hc]

theorem moving_regular (hr : 1 < r) (h : MovingBody r F) :
    Regular (movingWeight r F) r ∧ ∀ x ∈ box d r,
      marginal (movingWeight r F) x = volume.real (F x) ∧ 0 < volume.real (F x) ∧
        fiber (movingWeight r F) x = unif (F x) := by
  refine ⟨⟨hr, ?_, movingRegular_measurable hr h,
    movingRegular_logConcave (movingRegular_convex hr h), movingRegular_even h,
    movingRegular_integrable hr h, ?_⟩, fun _ hx => movingRegular_section h hx⟩
  · intro z
    unfold movingWeight
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) z
  · intro x hx
    rw [(movingRegular_section h hx).1]
    exact movingRegular_pos h hx

theorem moving_facts (hr : 1 < r) (h : MovingBody r F) :
    ConcaveOn ℝ (box d r) (volLog F) ∧ ContinuousOn (volLog F) (box d r) ∧
      ContinuousOn (secMean F) (box d r) ∧ ContinuousOn (secLog F) (box d r) ∧
      ContinuousOn (fun x => fourth (F x)) (box d r) ∧
      ∀ x ∈ box d r, (cov (unif (F x))).PosDef ∧ volLog F (-x) = volLog F x ∧
        secMean F (-x) = -secMean F x ∧ secLog F (-x) = secLog F x ∧
        fourth (F (-x)) = fourth (F x) := by
  have hp := (moving_regular hr h).1
  have hc := movingRegular_concave h hp
  have hv : ContinuousOn (volLog F) (box d r) :=
    hc.continuousOn (movingRegular_open hr)
  have hm := movingRegular_mean_continuous h hp
  exact ⟨hc, hv, hm, movingRegular_log_continuous h hp,
    movingRegular_fourth_continuous hr h hv hm,
    fun _ hx => ⟨movingRegular_posDef h hp hx, movingRegular_symmetries h hp hx⟩⟩

end CubeMarginal
