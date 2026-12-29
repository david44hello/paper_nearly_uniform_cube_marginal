-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Definitions
public import CubeMarginal.Core.LossFinite
public import CubeMarginal.Core.LossIdentity
public import CubeMarginal.Core.LossZero

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CubeMarginal

variable {d k : ℕ} {K : Set (Vec d × Vec k)} {V : Vec d → ℝ}

private lemma bodiesLaw_open_iff (x : Vec d) :
    x ∈ openCube d ↔ ‖x‖ < 1 := by
  rw [pi_norm_lt_iff (by norm_num : (0 : ℝ) < 1)]
  simp only [openCube, mem_setOf_eq, Real.norm_eq_abs]

private lemma bodiesLaw_isOpen (d : ℕ) : IsOpen (openCube d) := by
  have he : openCube d = {x : Vec d | ‖x‖ < 1} := by
    ext x
    exact bodiesLaw_open_iff x
  rw [he]
  exact isOpen_lt continuous_norm continuous_const

private lemma bodiesLaw_cubeNorm (x : Vec d) {r : ℝ} (hr : 0 ≤ r) :
    x ∈ LogConcaveEntropy278.verticalCube d r ↔ ‖x‖ ≤ r := by
  rw [pi_norm_le_iff_of_nonneg hr]
  simp only [LogConcaveEntropy278.verticalCube, mem_setOf_eq, Real.norm_eq_abs]

private lemma bodiesLaw_open_subset (d : ℕ) : openCube d ⊆ cube d := by
  intro x hx i
  exact (hx i).le

private lemma bodiesLaw_cube_measurable (d : ℕ) : MeasurableSet (cube d) :=
  LogConcaveEntropy278.measurableSet_verticalCube d 1

private lemma bodiesLaw_cube_volume (d : ℕ) :
    volume (cube d) = ENNReal.ofReal ((2 : ℝ) ^ d) := by
  change volume (LogConcaveEntropy278.verticalCube d 1) = _
  rw [LogConcaveEntropy278.volume_verticalCube d (by norm_num : (0 : ℝ) ≤ 1)]
  simp

private lemma bodiesLaw_ball (h : BodyData K V) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : Vec d × Vec k, ‖z‖ ≤ r → z ∈ K := by
  obtain ⟨z, hz⟩ := h.body.interior_nonempty
  obtain ⟨r, hr, hsub⟩ :=
    Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  refine ⟨r / 4, by positivity, ?_⟩
  intro w hw
  have hz' : z + (2 : ℝ) • w ∈ K := by
    apply hsub
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hh := h.body.convex hz' (h.symm z (interior_subset hz))
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have he : (1 / 2 : ℝ) • (z + (2 : ℝ) • w) + (1 / 2 : ℝ) • (-z) = w := by
    module
  rwa [he] at hh

private lemma bodiesLaw_nonneg (K : Set (Vec d × Vec k)) (V : Vec d → ℝ)
    (z : Vec d × Vec k) : 0 ≤ rawWeight K V z := by
  by_cases hz : z ∈ {w : Vec d × Vec k | w ∈ K ∧ w.1 ∈ openCube d}
  · rw [rawWeight, Set.indicator_of_mem hz]
    exact (Real.exp_pos _).le
  · rw [rawWeight, Set.indicator_of_notMem hz]

private lemma bodiesLaw_measurable (h : BodyData K V) :
    Measurable (rawWeight K V) := by
  let S := {z : Vec d × Vec k | z ∈ K ∧ z.1 ∈ openCube d}
  have hs : MeasurableSet S :=
    h.body.compact.measurableSet.inter
      ((bodiesLaw_isOpen d).measurableSet.preimage measurable_fst)
  have hv : ContinuousOn V (openCube d) :=
    h.convex.continuousOn (bodiesLaw_isOpen d)
  let U : Set (Vec d × Vec k) := Prod.fst ⁻¹' openCube d
  let f := fun z : Vec d × Vec k => Real.exp (-V z.1)
  have ho : IsOpen U := (bodiesLaw_isOpen d).preimage continuous_fst
  have hf : ContinuousOn f U := by
    have hm : MapsTo (Prod.fst : Vec d × Vec k → Vec d) U (openCube d) :=
      fun _ hz => hz
    exact Real.continuous_exp.comp_continuousOn
      (hv.comp continuous_fst.continuousOn hm).neg
  refine measurable_of_isOpen fun T hT => ?_
  have hu : IsOpen (U ∩ f ⁻¹' T) := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    have hz' : ContinuousAt f z := hf.continuousAt (ho.mem_nhds hz.1)
    exact Filter.inter_mem (ho.mem_nhds hz.1) (hz' (hT.mem_nhds hz.2))
  have he : rawWeight K V ⁻¹' T =
      K ∩ (U ∩ f ⁻¹' T) ∪ (Sᶜ ∩ (fun _ : Vec d × Vec k => (0 : ℝ)) ⁻¹' T) := by
    ext z
    change S.indicator f z ∈ T ↔
      (z ∈ K ∧ z ∈ U ∧ f z ∈ T) ∨ (z ∉ S ∧ (0 : ℝ) ∈ T)
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem hz]
      exact ⟨fun ht => Or.inl ⟨hz.1, hz.2, ht⟩,
        fun ht => ht.elim (fun h' => h'.2.2) (fun h' => (h'.1 hz).elim)⟩
    · rw [Set.indicator_of_notMem hz]
      exact ⟨fun ht => Or.inr ⟨hz, ht⟩,
        fun ht => ht.elim (fun h' => (hz ⟨h'.1, h'.2.1⟩).elim) (fun h' => h'.2)⟩
  rw [he]
  exact (h.body.compact.measurableSet.inter hu.measurableSet).union
    (hs.compl.inter (hT.measurableSet.preimage measurable_const))

private lemma bodiesLaw_integrable (h : BodyData K V) :
    Integrable (rawWeight K V) := by
  obtain ⟨B, hB⟩ := h.bounded
  have hi : Integrable (K.indicator (fun _ => Real.exp B)) := by
    rw [integrable_indicator_iff h.body.compact.measurableSet]
    haveI : IsFiniteMeasure (volume.restrict K) := ⟨by
      rw [Measure.restrict_apply_univ]
      exact h.body.compact.measure_lt_top⟩
    exact integrable_const (μ := volume.restrict K) (Real.exp B)
  refine hi.mono' (bodiesLaw_measurable h).aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_eq_abs, abs_of_nonneg (bodiesLaw_nonneg K V z)]
  by_cases hz : z ∈ {w : Vec d × Vec k | w ∈ K ∧ w.1 ∈ openCube d}
  · rw [rawWeight, Set.indicator_of_mem hz, Set.indicator_of_mem hz.1]
    exact Real.exp_le_exp.mpr (le_trans (neg_le_abs _) (hB z.1 hz.2))
  · rw [rawWeight, Set.indicator_of_notMem hz]
    by_cases hk : z ∈ K
    · rw [Set.indicator_of_mem hk]
      exact (Real.exp_pos _).le
    · rw [Set.indicator_of_notMem hk]

private lemma bodiesLaw_mass_pos (h : BodyData K V) :
    0 < ∫ z, rawWeight K V z := by
  obtain ⟨r, hr, hball⟩ := bodiesLaw_ball h
  let U : Set (Vec d × Vec k) :=
    Metric.ball 0 r ∩ Prod.fst ⁻¹' openCube d
  have hu : IsOpen U :=
    Metric.isOpen_ball.inter ((bodiesLaw_isOpen d).preimage continuous_fst)
  have hu0 : (0 : Vec d × Vec k) ∈ U := by
    refine ⟨Metric.mem_ball_self hr, ?_⟩
    change (0 : Vec d) ∈ openCube d
    rw [bodiesLaw_open_iff]
    simp
  have hsub : U ⊆ Function.support (rawWeight K V) := by
    intro z hz
    have hzk : z ∈ K := by
      apply hball
      have hzr := hz.1
      rw [Metric.mem_ball, dist_zero_right] at hzr
      exact hzr.le
    have hs : z ∈ {w : Vec d × Vec k | w ∈ K ∧ w.1 ∈ openCube d} :=
      ⟨hzk, hz.2⟩
    change rawWeight K V z ≠ 0
    rw [rawWeight, Set.indicator_of_mem hs]
    exact (Real.exp_pos _).ne'
  rw [integral_pos_iff_support_of_nonneg (bodiesLaw_nonneg K V)
    (bodiesLaw_integrable h)]
  exact lt_of_lt_of_le (hu.measure_pos volume ⟨0, hu0⟩) (measure_mono hsub)

private lemma bodiesLaw_raw_even (h : BodyData K V) (z : Vec d × Vec k) :
    rawWeight K V (-z) = rawWeight K V z := by
  let S := {w : Vec d × Vec k | w ∈ K ∧ w.1 ∈ openCube d}
  have hn : ∀ w ∈ S, -w ∈ S := by
    intro w hw
    refine ⟨h.symm w hw.1, ?_⟩
    change -w.1 ∈ openCube d
    rw [bodiesLaw_open_iff, norm_neg]
    exact (bodiesLaw_open_iff _).mp hw.2
  by_cases hz : z ∈ S
  · unfold rawWeight
    rw [Set.indicator_of_mem (hn z hz), Set.indicator_of_mem hz]
    change Real.exp (-V (-z.1)) = Real.exp (-V z.1)
    rw [h.even z.1 hz.2]
  · have hnz : -z ∉ S := by
      intro hw
      exact hz (by simpa only [neg_neg] using hn (-z) hw)
    unfold rawWeight
    rw [Set.indicator_of_notMem hnz, Set.indicator_of_notMem hz]

private lemma bodiesLaw_weighted_logConcave (h : BodyData K V) :
    LogConcave (weighted K V) := by
  let S := {w : Vec d × Vec k | w ∈ K ∧ w.1 ∈ openCube d}
  let M := ∫ w, rawWeight K V w
  have hM : 0 < M := bodiesLaw_mass_pos h
  have hpos : ∀ z, 0 ≤ weighted K V z := fun z =>
    div_nonneg (bodiesLaw_nonneg K V z) hM.le
  have hin : ∀ z ∈ S, weighted K V z = Real.exp (-V z.1 - Real.log M) := by
    intro z hz
    rw [Real.exp_sub, Real.exp_log hM]
    change rawWeight K V z / M = _
    rw [rawWeight, Set.indicator_of_mem hz]
  have hout : ∀ z ∉ S, weighted K V z = 0 := by
    intro z hz
    change rawWeight K V z / M = 0
    rw [rawWeight, Set.indicator_of_notMem hz, zero_div]
  intro x y t ht ht'
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · have ha : 0 ≤ 1 - t := sub_nonneg.mpr ht'.le
      have hab : 1 - t + t = 1 := sub_add_cancel _ _
      have hz : (1 - t) • x + t • y ∈ S := by
        refine ⟨h.body.convex hx.1 hy.1 ha ht.le hab, ?_⟩
        exact h.convex.1 hx.2 hy.2 ha ht.le hab
      rw [hin x hx, hin y hy, hin _ hz, Real.rpow_def_of_pos (Real.exp_pos _),
        Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, Real.log_exp,
        ← Real.exp_add, Real.exp_le_exp]
      change (-V x.1 - Real.log M) * (1 - t) + (-V y.1 - Real.log M) * t ≤
        -V ((1 - t) • x.1 + t • y.1) - Real.log M
      have hv := h.convex.2 hx.2 hy.2 ha ht.le hab
      simp only [smul_eq_mul] at hv
      linarith
    · rw [hout y hy, Real.zero_rpow ht.ne', mul_zero]
      exact hpos _
  · rw [hout x hx, Real.zero_rpow (sub_pos.mpr ht').ne', zero_mul]
    exact hpos _

private lemma bodiesLaw_density (h : BodyData K V) :
    EvenLogConcaveDensity (weighted K V) := by
  have hM := bodiesLaw_mass_pos h
  refine ⟨fun z => div_nonneg (bodiesLaw_nonneg K V z) hM.le,
    (bodiesLaw_measurable h).div_const _, bodiesLaw_weighted_logConcave h, ?_, ?_⟩
  · intro z
    simp only [weighted, bodiesLaw_raw_even h]
  · simp only [weighted, div_eq_mul_inv, integral_mul_const]
    exact mul_inv_cancel₀ hM.ne'

private lemma bodiesLaw_fiber_compact (h : BodyData K V) (x : Vec d) :
    IsCompact (fiberSet K x) := by
  have hclosed : IsClosed (fiberSet K x) := by
    change IsClosed ((fun y : Vec k => (x, y)) ⁻¹' K)
    exact h.body.compact.isClosed.preimage (continuous_const.prodMk continuous_id)
  apply (h.body.compact.image continuous_snd).of_isClosed_subset hclosed
  intro y hy
  exact ⟨(x, y), hy, rfl⟩

private lemma bodiesLaw_fiber_convex (h : BodyData K V) (x : Vec d) :
    Convex ℝ (fiberSet K x) := by
  intro y hy z hz a b ha hb hab
  have hh := h.body.convex (show (x, y) ∈ K from hy)
    (show (x, z) ∈ K from hz) ha hb hab
  change (a • x + b • x, a • y + b • z) ∈ K at hh
  rw [← add_smul, hab, one_smul] at hh
  exact hh

private lemma bodiesLaw_fiber_volume_upper (h : BodyData K V) (x : Vec d) :
    volume.real (fiberSet K x) ≤ volume.real (Prod.snd '' K) := by
  apply measureReal_mono _ (h.body.compact.image continuous_snd).measure_lt_top.ne
  intro y hy
  exact ⟨(x, y), hy, rfl⟩

private lemma bodiesLaw_radial (x : Vec d) :
    ∃ u ∈ cube d, ‖x‖ • u = x := by
  let t := ‖x‖
  let u := t⁻¹ • x
  have ht : 0 ≤ t := norm_nonneg _
  refine ⟨u, ?_, ?_⟩
  · apply (bodiesLaw_cubeNorm u (by norm_num : (0 : ℝ) ≤ 1)).mpr
    change ‖t⁻¹ • x‖ ≤ 1
    by_cases ht0 : t = 0
    · simp [ht0]
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (lt_of_le_of_ne ht
        (Ne.symm ht0)))]
      change t⁻¹ * t ≤ 1
      exact le_of_eq (inv_mul_cancel₀ ht0)
  · change t • (t⁻¹ • x) = x
    by_cases ht0 : t = 0
    · have hx0 : x = 0 := norm_eq_zero.mp ht0
      rw [ht0, zero_smul, hx0]
    · exact smul_inv_smul₀ ht0 x

set_option maxHeartbeats 800000 in
private lemma bodiesLaw_fiber_volume_lower (h : BodyData K V) :
    ∃ A : ℝ, 0 < A ∧ ∀ x ∈ openCube d,
      A * (1 - ‖x‖) ^ k ≤ volume.real (fiberSet K x) := by
  obtain ⟨r, hr, hball⟩ := bodiesLaw_ball h
  refine ⟨2 ^ k * r ^ k, by positivity, ?_⟩
  intro x hx
  let t := ‖x‖
  have ht : 0 ≤ t := norm_nonneg _
  have ht' : t < 1 := (bodiesLaw_open_iff x).mp hx
  have ha : 0 < 1 - t := sub_pos.mpr ht'
  obtain ⟨u, hu, hxu⟩ := bodiesLaw_radial x
  have hu' : u ∈ Prod.fst '' K := by
    rw [h.projection]
    exact hu
  obtain ⟨⟨u', w⟩, hw, he⟩ := hu'
  change u' = u at he
  subst u'
  let B := LogConcaveEntropy278.verticalCube k ((1 - t) * r)
  let F := fun y : Vec k => y + -(t • w)
  have hsub : F ⁻¹' B ⊆ fiberSet K x := by
    intro y hy
    have hy' : ‖y + -(t • w)‖ ≤ (1 - t) * r :=
      (bodiesLaw_cubeNorm (F y) (mul_nonneg ha.le hr.le)).mp hy
    let v := (1 - t)⁻¹ • (y - t • w)
    have hv : ‖v‖ ≤ r := by
      dsimp only [v]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha),
        inv_mul_le_iff₀ ha]
      simpa only [sub_eq_add_neg] using hy'
    have hz : ((0 : Vec d), v) ∈ K := by
      apply hball
      rw [Prod.norm_def, norm_zero]
      exact max_le hr.le hv
    have hh := h.body.convex hz hw ha.le ht (sub_add_cancel 1 t)
    change ((1 - t) • (0 : Vec d) + t • u, (1 - t) • v + t • w) ∈ K at hh
    have hv' : (1 - t) • v = y - t • w := smul_inv_smul₀ ha.ne' _
    have hxu' : t • u = x := hxu
    rw [smul_zero, zero_add, hxu', hv', sub_add_cancel] at hh
    exact hh
  have hpre : volume (F ⁻¹' B) = volume B := by
    dsimp only [F]
    exact measure_preimage_add_right volume _ _
  calc
    2 ^ k * r ^ k * (1 - ‖x‖) ^ k = volume.real (F ⁻¹' B) := by
      rw [measureReal_def, hpre]
      dsimp only [B]
      rw [LogConcaveEntropy278.volume_verticalCube k (mul_nonneg ha.le hr.le),
        ENNReal.toReal_ofReal (by positivity), mul_pow]
      dsimp only [t]
      ring
    _ ≤ volume.real (fiberSet K x) :=
      measureReal_mono hsub (bodiesLaw_fiber_compact h x).measure_lt_top.ne

private lemma bodiesLaw_fiber_body (h : BodyData K V) {x : Vec d}
    (hv : 0 < volume.real (fiberSet K x)) : ConvexBody (fiberSet K x) := by
  have hc := bodiesLaw_fiber_convex h x
  refine ⟨bodiesLaw_fiber_compact h x, hc, ?_⟩
  apply (hc.addHaar_pos_iff_interior_nonempty (μ := volume)).mp
  by_contra hn
  have hz : volume (fiberSet K x) = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hn)
  rw [measureReal_def, hz, ENNReal.toReal_zero] at hv
  exact (lt_irrefl _ hv)

private lemma bodiesLaw_slice (K : Set (Vec d × Vec k)) (V : Vec d → ℝ)
    {x : Vec d} (hx : x ∈ openCube d) :
    (fun y => weighted K V (x, y)) =
      (fiberSet K x).indicator
        (fun _ => (∫ w, rawWeight K V w)⁻¹ * Real.exp (-V x)) := by
  funext y
  by_cases hy : (x, y) ∈ K
  · have hs : (x, y) ∈ {w : Vec d × Vec k | w ∈ K ∧ w.1 ∈ openCube d} :=
      ⟨hy, hx⟩
    have hy' : y ∈ fiberSet K x := hy
    change rawWeight K V (x, y) / (∫ w, rawWeight K V w) = _
    rw [Set.indicator_of_mem hy']
    have he : rawWeight K V (x, y) = Real.exp (-V x) := by
      rw [rawWeight, Set.indicator_of_mem hs]
    rw [he, div_eq_mul_inv, mul_comm]
  · have hs : (x, y) ∉ {w : Vec d × Vec k | w ∈ K ∧ w.1 ∈ openCube d} :=
      fun hz => hy hz.1
    have hy' : y ∉ fiberSet K x := hy
    have he : rawWeight K V (x, y) = 0 := by
      rw [rawWeight, Set.indicator_of_notMem hs]
    rw [Set.indicator_of_notMem hy']
    change rawWeight K V (x, y) / (∫ w, rawWeight K V w) = 0
    rw [he, zero_div]

private lemma bodiesLaw_marginal (h : BodyData K V) {x : Vec d}
    (hx : x ∈ openCube d) :
    marginal (weighted K V) x =
      (∫ w, rawWeight K V w)⁻¹ * Real.exp (-V x) * volume.real (fiberSet K x) := by
  unfold marginal
  rw [bodiesLaw_slice K V hx, integral_indicator (bodiesLaw_fiber_compact h x).measurableSet,
    setIntegral_const, smul_eq_mul, mul_comm]

private lemma bodiesLaw_outside (K : Set (Vec d × Vec k)) (V : Vec d → ℝ)
    {x : Vec d} (hx : x ∉ openCube d) : marginal (weighted K V) x = 0 := by
  have he : ∀ y : Vec k, weighted K V (x, y) = 0 := by
    intro y
    have hs : (x, y) ∉ {w : Vec d × Vec k | w ∈ K ∧ w.1 ∈ openCube d} :=
      fun hz => hx hz.2
    have hz : rawWeight K V (x, y) = 0 := by
      rw [rawWeight, Set.indicator_of_notMem hs]
    change rawWeight K V (x, y) / (∫ w, rawWeight K V w) = 0
    rw [hz, zero_div]
  simp only [marginal, he, integral_zero]

private lemma bodiesLaw_cancel (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    a / (a * b) = b⁻¹ := by
  field_simp

private lemma bodiesLaw_fiber_uniform (h : BodyData K V) {x : Vec d}
    (hx : x ∈ openCube d) (hv : 0 < volume.real (fiberSet K x)) :
    fiber (weighted K V) x = unif (fiberSet K x) := by
  have hc : 0 < (∫ w, rawWeight K V w)⁻¹ := inv_pos.mpr (bodiesLaw_mass_pos h)
  funext y
  have he := congrFun (bodiesLaw_slice K V hx) y
  change weighted K V (x, y) = _ at he
  rw [fiber, he, bodiesLaw_marginal h hx, unif]
  by_cases hy : y ∈ fiberSet K x
  · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    exact bodiesLaw_cancel _ _ (mul_pos hc (Real.exp_pos _)) hv
  · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_div]

private lemma bodiesLaw_bernoulli (m : ℕ) {t : ℝ} (ht : t ≤ 1) :
    1 - (m : ℝ) * t ≤ (1 - t) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    calc
      1 - ((m + 1 : ℕ) : ℝ) * t ≤ (1 - (m : ℝ) * t) * (1 - t) := by
        push_cast
        nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg t)]
      _ ≤ (1 - t) ^ m * (1 - t) :=
        mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr ht)

private lemma bodiesLaw_layer_measure (d n : ℕ) :
    volume (cube d \ LogConcaveEntropy278.verticalCube d (1 - (1 / 2 : ℝ) ^ n)) ≤
      ENNReal.ofReal (((2 : ℝ) ^ d * d) * (1 / 2 : ℝ) ^ n) := by
  have ht : (1 / 2 : ℝ) ^ n ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  have hr : 0 ≤ 1 - (1 / 2 : ℝ) ^ n := sub_nonneg.mpr ht
  have hs : LogConcaveEntropy278.verticalCube d (1 - (1 / 2 : ℝ) ^ n) ⊆ cube d := by
    exact LogConcaveEntropy278.verticalCube_mono d (sub_le_self _ (by positivity))
  have hm := LogConcaveEntropy278.measurableSet_verticalCube d (1 - (1 / 2 : ℝ) ^ n)
  have hf : volume (LogConcaveEntropy278.verticalCube d (1 - (1 / 2 : ℝ) ^ n)) ≠ ⊤ := by
    rw [LogConcaveEntropy278.volume_verticalCube d hr]
    exact ENNReal.ofReal_ne_top
  have h₁ : 0 ≤ ((2 : ℝ) ^ d * d) * (1 / 2 : ℝ) ^ n := by positivity
  have h₂ : 0 ≤ (2 : ℝ) ^ d * (1 - (1 / 2 : ℝ) ^ n) ^ d := by positivity
  rw [measure_diff hs hm.nullMeasurableSet hf, bodiesLaw_cube_volume,
    LogConcaveEntropy278.volume_verticalCube d hr,
    tsub_le_iff_right, ← ENNReal.ofReal_add h₁ h₂]
  apply ENNReal.ofReal_le_ofReal
  have hh := mul_le_mul_of_nonneg_left (bodiesLaw_bernoulli d ht)
    (show 0 ≤ (2 : ℝ) ^ d by positivity)
  linarith only [hh]

private lemma bodiesLaw_layer_sum (d : ℕ) (L : ℝ) (hL : 0 ≤ L) :
    (∫⁻ x : Vec d, ∑' n : ℕ,
      (cube d \ LogConcaveEntropy278.verticalCube d (1 - (1 / 2 : ℝ) ^ n)).indicator
        (fun _ => ENNReal.ofReal L) x) < ⊤ := by
  let S := fun n : ℕ =>
    cube d \ LogConcaveEntropy278.verticalCube d (1 - (1 / 2 : ℝ) ^ n)
  let u := fun n : ℕ => (S n).indicator (fun _ => ENNReal.ofReal L)
  have hs : ∀ n, MeasurableSet (S n) := fun n =>
    (bodiesLaw_cube_measurable d).diff
      (LogConcaveEntropy278.measurableSet_verticalCube d _)
  have hu : ∀ n, Measurable (u n) := fun n => measurable_const.indicator (hs n)
  have hsum : Summable (fun n : ℕ => L * (((2 : ℝ) ^ d * d) * (1 / 2 : ℝ) ^ n)) :=
    ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).mul_left ((2 : ℝ) ^ d * d)).mul_left L
  change (∫⁻ x, ∑' n, u n x) < ⊤
  have hua : ∀ n, AEMeasurable (u n) volume := fun n => (hu n).aemeasurable
  rw [lintegral_tsum hua]
  calc
    (∑' n, ∫⁻ x, u n x) ≤
        ∑' n : ℕ, ENNReal.ofReal (L * (((2 : ℝ) ^ d * d) * (1 / 2 : ℝ) ^ n)) := by
      apply ENNReal.tsum_le_tsum
      intro n
      dsimp only [u]
      rw [lintegral_indicator (hs n), setLIntegral_const, ENNReal.ofReal_mul hL]
      exact mul_le_mul_of_nonneg_left (bodiesLaw_layer_measure d n) bot_le
    _ < ⊤ := by
      have hn : ∀ n : ℕ, 0 ≤ L * (((2 : ℝ) ^ d * d) * (1 / 2 : ℝ) ^ n) :=
        fun n => by positivity
      rw [← ENNReal.ofReal_tsum_of_nonneg hn hsum]
      exact ENNReal.ofReal_lt_top

private lemma bodiesLaw_log_bound {a b v : ℝ} (ha : 0 < a) (k n : ℕ)
    (hl : a * ((1 / 2 : ℝ) ^ n) ^ k ≤ v) (hu : v ≤ b) :
    |Real.log v| ≤ |Real.log a| + |Real.log b| +
      (n : ℝ) * |(k : ℝ) * Real.log (1 / 2)| := by
  have hp : 0 < a * ((1 / 2 : ℝ) ^ n) ^ k := by positivity
  have hv := hp.trans_le hl
  have hlo := Real.log_le_log hp hl
  have hup := Real.log_le_log hv hu
  rw [Real.log_mul ha.ne' (by positivity), Real.log_pow, Real.log_pow] at hlo
  have hh := mul_le_mul_of_nonneg_left (neg_le_abs ((k : ℝ) * Real.log (1 / 2)))
    (Nat.cast_nonneg (α := ℝ) n)
  apply abs_le.mpr
  constructor
  · linarith only [hlo, hh, neg_le_abs (Real.log a), abs_nonneg (Real.log b)]
  · have hn : 0 ≤ (n : ℝ) * |(k : ℝ) * Real.log (1 / 2)| := by positivity
    linarith only [hup, le_abs_self (Real.log b), abs_nonneg (Real.log a), hn]

set_option maxHeartbeats 800000 in
private lemma bodiesLaw_log_integrable (f : Vec d → ℝ) (k : ℕ)
    (hf : AEStronglyMeasurable (fun x => Real.log (f x)) volume)
    (hout : ∀ x ∉ openCube d, f x = 0)
    {a b : ℝ} (ha : 0 < a)
    (hl : ∀ x ∈ openCube d, a * (1 - ‖x‖) ^ k ≤ f x)
    (hu : ∀ x ∈ openCube d, f x ≤ b) :
    Integrable (fun x => Real.log (f x)) := by
  classical
  let C := |Real.log a| + |Real.log b|
  let L := |(k : ℝ) * Real.log (1 / 2)|
  let S := fun n : ℕ =>
    cube d \ LogConcaveEntropy278.verticalCube d (1 - (1 / 2 : ℝ) ^ n)
  let u := fun n : ℕ => (S n).indicator (fun _ => ENNReal.ofReal L)
  let g := (cube d).indicator (fun _ => ENNReal.ofReal C)
  have hC : 0 ≤ C := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hL : 0 ≤ L := abs_nonneg _
  have hg : Measurable g := measurable_const.indicator (bodiesLaw_cube_measurable d)
  have hmajor : ∀ x : Vec d,
      ‖Real.log (f x)‖ₑ ≤ g x + ∑' n, u n x := by
    intro x
    by_cases hx : x ∈ openCube d
    · have hx' := (bodiesLaw_open_iff x).mp hx
      have hxc := bodiesLaw_open_subset d hx
      have hex : ∃ n : ℕ, (1 / 2 : ℝ) ^ n ≤ 1 - ‖x‖ := by
        obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hx')
          (by norm_num : (1 / 2 : ℝ) < 1)
        exact ⟨n, hn.le⟩
      let n := Nat.find hex
      have hn : (1 / 2 : ℝ) ^ n ≤ 1 - ‖x‖ := Nat.find_spec hex
      have hmin : ∀ i < n, x ∈ S i := by
        intro i hi
        refine ⟨hxc, ?_⟩
        intro hxi
        have hr : 0 ≤ 1 - (1 / 2 : ℝ) ^ i :=
          sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
        have hnorm := (bodiesLaw_cubeNorm x hr).mp hxi
        exact Nat.find_min hex hi (by linarith)
      have hcount : (n : ℝ≥0∞) * ENNReal.ofReal L ≤ ∑' i, u i x := by
        have he : (∑ i ∈ Finset.range n, u i x) = (n : ℝ≥0∞) * ENNReal.ofReal L := by
          calc
            (∑ i ∈ Finset.range n, u i x) =
                ∑ _i ∈ Finset.range n, ENNReal.ofReal L := by
              apply Finset.sum_congr rfl
              intro i hi
              exact Set.indicator_of_mem (hmin i (Finset.mem_range.mp hi)) _
            _ = _ := by simp [nsmul_eq_mul]
        rw [← he]
        exact ENNReal.sum_le_tsum _
      have hlo : a * ((1 / 2 : ℝ) ^ n) ^ k ≤ f x := by
        apply le_trans _ (hl x hx)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn k) ha.le
      have hb : |Real.log (f x)| ≤ C + (n : ℝ) * L :=
        bodiesLaw_log_bound ha k n hlo (hu x hx)
      have he : ‖Real.log (f x)‖ₑ = ENNReal.ofReal |Real.log (f x)| := by
        simp [← Real.norm_eq_abs]
      rw [he]
      apply le_trans (ENNReal.ofReal_le_ofReal hb)
      have hgx : g x = ENNReal.ofReal C := Set.indicator_of_mem hxc _
      rw [hgx, ENNReal.ofReal_add hC (by positivity),
        ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      exact add_le_add le_rfl hcount
    · rw [hout x hx, Real.log_zero, enorm_zero]
      exact bot_le
  refine ⟨hf, ?_⟩
  change (∫⁻ x, ‖Real.log (f x)‖ₑ) < ⊤
  apply lt_of_le_of_lt (lintegral_mono hmajor)
  rw [lintegral_add_left hg]
  apply ENNReal.add_lt_top.mpr
  constructor
  · dsimp only [g]
    rw [lintegral_indicator (bodiesLaw_cube_measurable d), setLIntegral_const,
      bodiesLaw_cube_volume]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · exact bodiesLaw_layer_sum d L hL

private lemma bodiesLaw_rel_measurable (h : BodyData K V) :
    AEStronglyMeasurable
      (fun x => Real.log (relDensity (weighted K V) x)) volume := by
  have hi : Integrable (weighted K V) (volume.prod volume) :=
    (bodiesLaw_integrable h).div_const _
  have hm : Integrable (marginal (weighted K V)) := by
    first
    | exact hi.integral_prod_left
    | exact hi.integral_prod_right
  have hr : Integrable (relDensity (weighted K V)) :=
    hm.const_mul ((2 : ℝ) ^ d)
  exact (Real.measurable_log.comp_aemeasurable hr.aemeasurable).aestronglyMeasurable

set_option maxHeartbeats 800000 in
private lemma bodiesLaw_log_relative (h : BodyData K V) :
    Integrable (fun x => Real.log (relDensity (weighted K V) x)) (cubeProb d) := by
  obtain ⟨A, hA, hvol⟩ := bodiesLaw_fiber_volume_lower h
  obtain ⟨B, hB⟩ := h.bounded
  let c := (∫ w, rawWeight K V w)⁻¹
  have hc : 0 < c := inv_pos.mpr (bodiesLaw_mass_pos h)
  let a := (2 : ℝ) ^ d * (c * Real.exp (-B)) * A
  let b := (2 : ℝ) ^ d * (c * Real.exp B) * volume.real (Prod.snd '' K)
  have ha : 0 < a := by
    dsimp only [a]
    positivity
  have hout : ∀ x ∉ openCube d, relDensity (weighted K V) x = 0 := by
    intro x hx
    rw [relDensity, bodiesLaw_outside K V hx, mul_zero]
  have hl : ∀ x ∈ openCube d,
      a * (1 - ‖x‖) ^ k ≤ relDensity (weighted K V) x := by
    intro x hx
    have hx' := (bodiesLaw_open_iff x).mp hx
    have he : Real.exp (-B) ≤ Real.exp (-V x) := by
      apply Real.exp_le_exp.mpr
      exact neg_le_neg (le_trans (le_abs_self _) (hB x hx))
    have hp : 0 ≤ A * (1 - ‖x‖) ^ k :=
      mul_nonneg hA.le (pow_nonneg (sub_nonneg.mpr hx'.le) _)
    rw [relDensity, bodiesLaw_marginal h hx]
    change a * (1 - ‖x‖) ^ k ≤
      (2 : ℝ) ^ d * (c * Real.exp (-V x) * volume.real (fiberSet K x))
    calc
      a * (1 - ‖x‖) ^ k =
          (2 : ℝ) ^ d * (c * Real.exp (-B) * (A * (1 - ‖x‖) ^ k)) := by
        dsimp only [a]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left he hc.le)
          (hvol x hx) hp (by positivity)
  have hu : ∀ x ∈ openCube d, relDensity (weighted K V) x ≤ b := by
    intro x hx
    have he : Real.exp (-V x) ≤ Real.exp B :=
      Real.exp_le_exp.mpr (le_trans (neg_le_abs _) (hB x hx))
    rw [relDensity, bodiesLaw_marginal h hx]
    change (2 : ℝ) ^ d * (c * Real.exp (-V x) * volume.real (fiberSet K x)) ≤ b
    calc
      (2 : ℝ) ^ d * (c * Real.exp (-V x) * volume.real (fiberSet K x)) ≤
          (2 : ℝ) ^ d * (c * Real.exp B * volume.real (Prod.snd '' K)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul (mul_le_mul_of_nonneg_left he hc.le)
          (bodiesLaw_fiber_volume_upper h x) ENNReal.toReal_nonneg (by positivity)
      _ = b := by
        dsimp only [b]
        ring
  have hi := bodiesLaw_log_integrable (relDensity (weighted K V)) k
    (bodiesLaw_rel_measurable h) hout ha hl hu
  unfold cubeProb
  exact (hi.restrict (s := cube d)).smul_measure
    (ENNReal.inv_ne_top.mpr (by positivity))

/-- The law of Theorem 1.2 satisfies the hypotheses of Theorem 1.1, and its conditional laws
are the uniform laws on the sections. -/
theorem weighted_spec (hd : 1 ≤ d) (hk : 1 ≤ k) (h : BodyData K V) :
    EvenLogConcaveDensity (weighted K V) ∧ CubeBase (weighted K V) ∧
      (∀ x ∈ openCube d, ConvexBody (fiberSet K x) ∧
        fiber (weighted K V) x = unif (fiberSet K x)) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ x ∈ openCube d,
        marginal (weighted K V) x = c * Real.exp (-V x) * volume.real (fiberSet K x) := by
  obtain ⟨A, hA, hvol⟩ := bodiesLaw_fiber_volume_lower h
  have hv : ∀ x ∈ openCube d, 0 < volume.real (fiberSet K x) := by
    intro x hx
    have ht : 0 < 1 - ‖x‖ := sub_pos.mpr ((bodiesLaw_open_iff x).mp hx)
    exact lt_of_lt_of_le (mul_pos hA (pow_pos ht k)) (hvol x hx)
  have hc : 0 < (∫ w, rawWeight K V w)⁻¹ := inv_pos.mpr (bodiesLaw_mass_pos h)
  refine ⟨bodiesLaw_density h, ?_, ?_, (∫ w, rawWeight K V w)⁻¹, hc, ?_⟩
  · refine ⟨?_, ?_, bodiesLaw_log_relative h⟩
    · filter_upwards with x
      intro hx
      exact bodiesLaw_outside K V (fun hx' => hx (bodiesLaw_open_subset d hx'))
    · intro x hx
      rw [bodiesLaw_marginal h hx]
      exact mul_pos (mul_pos hc (Real.exp_pos _)) (hv x hx)
  · intro x hx
    exact ⟨bodiesLaw_fiber_body h (hv x hx), bodiesLaw_fiber_uniform h hx (hv x hx)⟩
  · intro x hx
    exact bodiesLaw_marginal h hx

end CubeMarginal
