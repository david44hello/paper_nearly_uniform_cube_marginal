-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Core.ChordSmoothDefs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff

namespace CubeMarginal

variable {k : ℕ}

private def chordApprox_Q (z : ℝ × Vec k) : ℝ :=
  z.1 ^ 2 + sqNorm z.2

private lemma chordApprox_Q_nonneg (z : ℝ × Vec k) :
    0 ≤ chordApprox_Q z := by
  unfold chordApprox_Q sqNorm
  exact add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma chordApprox_norm_sq (z : ℝ × Vec k) :
    ‖z‖ ^ 2 ≤ chordApprox_Q z := by
  have h₁ : z.1 ^ 2 ≤ chordApprox_Q z := by
    unfold chordApprox_Q sqNorm
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h₂ : ∀ i, z.2 i ^ 2 ≤ chordApprox_Q z := by
    intro i
    unfold chordApprox_Q sqNorm
    exact le_trans
      (Finset.single_le_sum (f := fun j => z.2 j ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      (le_add_of_nonneg_left (sq_nonneg _))
  have h : ‖z‖ ≤ Real.sqrt (chordApprox_Q z) := by
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · apply Real.le_sqrt_of_sq_le
      simpa only [Real.norm_eq_abs, sq_abs] using h₁
    · apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
      intro i
      apply Real.le_sqrt_of_sq_le
      simpa only [Real.norm_eq_abs, sq_abs] using h₂ i
  calc
    ‖z‖ ^ 2 ≤ Real.sqrt (chordApprox_Q z) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = chordApprox_Q z := Real.sq_sqrt (chordApprox_Q_nonneg z)

private lemma chordApprox_Q_line (z w : ℝ × Vec k) :
    ∃ b : ℝ, ∀ t : ℝ,
      chordApprox_Q (z + t • w) =
        chordApprox_Q z + b * t + chordApprox_Q w * t ^ 2 := by
  refine ⟨2 * z.1 * w.1 + ∑ i, 2 * z.2 i * w.2 i, ?_⟩
  intro t
  have he (a b : ℝ) :
      (a + t * b) ^ 2 = a ^ 2 + 2 * a * b * t + b ^ 2 * t ^ 2 := by
    ring
  change (z.1 + t * w.1) ^ 2 + (∑ i, (z.2 i + t * w.2 i) ^ 2) =
    (z.1 ^ 2 + ∑ i, z.2 i ^ 2) +
      (2 * z.1 * w.1 + ∑ i, 2 * z.2 i * w.2 i) * t +
      (w.1 ^ 2 + ∑ i, w.2 i ^ 2) * t ^ 2
  simp only [he, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

private lemma chordApprox_log_concave {q : ℝ × Vec k → ℝ}
    (h : LineData q) :
    ConcaveOn ℝ {z | 0 < q z} (fun z => Real.log (q z)) := by
  have hmix (x y : ℝ × Vec k) (hx : 0 < q x) (hy : 0 < q y)
      (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
      0 < q (a • x + b • y) ∧
        a * Real.log (q x) + b * Real.log (q y) ≤
          Real.log (q (a • x + b • y)) := by
    by_cases h₁ : a = 0
    · have h₂ : b = 1 := by linarith
      simp [h₁, h₂, hy]
    by_cases h₂ : b = 0
    · have h₁' : a = 1 := by linarith
      simp [h₁', h₂, hx]
    have ha' : 0 < a := lt_of_le_of_ne ha (Ne.symm h₁)
    have hb' : 0 < b := lt_of_le_of_ne hb (Ne.symm h₂)
    have hl := h.logConcave x y b hb' (by linarith)
    rw [show 1 - b = a by linarith] at hl
    have hp : 0 < q x ^ a * q y ^ b :=
      mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _)
    refine ⟨hp.trans_le hl, ?_⟩
    have ht := Real.log_le_log hp hl
    rw [Real.log_mul (Real.rpow_pos_of_pos hx _).ne'
      (Real.rpow_pos_of_pos hy _).ne', Real.log_rpow hx, Real.log_rpow hy] at ht
    exact ht
  constructor
  · intro x hx y hy a b ha hb hab
    exact (hmix x y hx hy a b ha hb hab).1
  · intro x hx y hy a b ha hb hab
    exact (hmix x y hx hy a b ha hb hab).2

theorem chordApprox_mass_pos {q : ℝ × Vec k → ℝ}
    (h : LineData q) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 2) :
    0 < lineMass q s := by
  obtain ⟨η, hη, hpos⟩ := h.positive
  exact hpos s ⟨by linarith [hs.1], by linarith [hs.2]⟩

private lemma chordApprox_point_pos {q : ℝ × Vec k → ℝ}
    {s : ℝ} (hs : 0 < lineMass q s) :
    ∃ y, 0 < q (s, y) := by
  by_contra! hn
  exact hs.not_ge (integral_nonpos hn)

private lemma chordApprox_transfer
    {D : Set (ℝ × Vec k)} (hD : Convex ℝ D)
    {s u : ℝ} (hu : u ≠ s) {v : Vec k} (hv : (u, v) ∈ D)
    {y : Vec k} {G : Set (Vec k)} (hy : G ∈ 𝓝 y) :
    ∀ᶠ z : ℝ × Vec k in 𝓝 (s, y),
      (0 ≤ (z.1 - s) / (u - s) →
        G ⊆ {w | (s, w) ∈ D} → z ∈ D) ∧
      ((z.1 - s) / (u - s) ≤ 0 →
        G ⊆ {w | (s, w) ∈ D}ᶜ → z ∉ D) := by
  let a : ℝ × Vec k → ℝ := fun z => (z.1 - s) / (u - s)
  let g : ℝ × Vec k → Vec k :=
    fun z => (1 - a z)⁻¹ • (z.2 - a z • v)
  have ha : Continuous a := by
    unfold a
    fun_prop
  have ha₀ : a (s, y) = 0 := by simp [a]
  have hg : ContinuousAt g (s, y) := by
    unfold g
    have hne : 1 - a (s, y) ≠ 0 := by simp [ha₀]
    fun_prop (disch := assumption)
  have hg₀ : g (s, y) = y := by simp [g, ha₀]
  have hG : ∀ᶠ z in 𝓝 (s, y), g z ∈ G :=
    hg.preimage_mem_nhds (by rwa [hg₀])
  have hlt : ∀ᶠ z in 𝓝 (s, y), a z < 1 :=
    ha.continuousAt.eventually (gt_mem_nhds (by simp [ha₀]))
  filter_upwards [hG, hlt] with z hz haz
  have hd : 0 < 1 - a z := sub_pos.mpr haz
  have he : z.1 = (1 - a z) * s + a z * u := by
    unfold a
    have hne := sub_ne_zero.mpr hu
    field_simp
    ring
  constructor
  · intro hpos hsub
    have hm := hD (hsub hz) hv hd.le hpos (sub_add_cancel 1 (a z))
    have heq : (1 - a z) • (s, g z) + a z • (u, v) = z := by
      apply Prod.ext
      · exact he.symm
      · change (1 - a z) • g z + a z • v = z.2
        rw [show g z = (1 - a z)⁻¹ • (z.2 - a z • v) from rfl,
          smul_smul, mul_inv_cancel₀ hd.ne', one_smul, sub_add_cancel]
    rwa [heq] at hm
  · intro hneg hsub hzD
    change a z ≤ 0 at hneg
    have hsum : (1 - a z)⁻¹ + (-a z) / (1 - a z) = 1 := by
      field_simp
      ring
    have hm := hD hzD hv (inv_nonneg.mpr hd.le)
      (div_nonneg (neg_nonneg.mpr hneg) hd.le) hsum
    have heq :
        (1 - a z)⁻¹ • z + ((-a z) / (1 - a z)) • (u, v) = (s, g z) := by
      apply Prod.ext
      · change (1 - a z)⁻¹ * z.1 + (-a z) / (1 - a z) * u = s
        rw [he]
        field_simp
        ring
      · change (1 - a z)⁻¹ • z.2 + ((-a z) / (1 - a z)) • v = g z
        unfold g
        rw [smul_sub, smul_smul, div_eq_mul_inv, neg_mul, mul_comm (a z),
          neg_smul, ← sub_eq_add_neg]
    rw [heq] at hm
    exact (hsub hz) hm

private lemma chordApprox_ae_section {q : ℝ × Vec k → ℝ}
    (h : LineData q) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 2) :
    ∀ᵐ y : Vec k,
      (s, y) ∈ interior {z | 0 < q z} ∨
        (s, y) ∉ closure {z | 0 < q z} := by
  let D := {z | 0 < q z}
  let S := {y : Vec k | (s, y) ∈ D}
  have hD : Convex ℝ D := (chordApprox_log_concave h).1
  have hS : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    have hm := hD (show (s, x) ∈ D from hx) (show (s, y) ∈ D from hy)
      ha hb hab
    have he : a • (s, x) + b • (s, y) = (s, a • x + b • y) := by
      apply Prod.ext
      · change a * s + b * s = s
        rw [← add_mul, hab, one_mul]
      · rfl
    rw [he] at hm
    exact hm
  obtain ⟨η, hη, hpos⟩ := h.positive
  let l := -1 - η / 2
  let r := 2 + η / 2
  have hl : l < s := by unfold l; linarith [hs.1]
  have hr : s < r := by unfold r; linarith [hs.2]
  obtain ⟨v, hv⟩ := chordApprox_point_pos
    (hpos l (by unfold l; constructor <;> linarith))
  obtain ⟨w, hw⟩ := chordApprox_point_pos
    (hpos r (by unfold r; constructor <;> linarith))
  have hfront : ∀ᵐ y : Vec k, y ∉ frontier S := by
    rw [ae_iff]
    simpa using hS.addHaar_frontier (volume : Measure (Vec k))
  filter_upwards [hfront] with y hy
  by_cases hi : y ∈ interior S
  · left
    change (s, y) ∈ interior D
    rw [mem_interior_iff_mem_nhds]
    have hyS : S ∈ 𝓝 y := mem_interior_iff_mem_nhds.mp hi
    have hleft := chordApprox_transfer hD hl.ne
      (show (l, v) ∈ D from hv) hyS
    have hright := chordApprox_transfer hD hr.ne'
      (show (r, w) ∈ D from hw) hyS
    filter_upwards [hleft, hright] with z hz₁ hz₂
    rcases le_total z.1 s with hz | hz
    · exact hz₁.1 (div_nonneg_of_nonpos
        (sub_nonpos.mpr hz) (sub_nonpos.mpr hl.le)) (Subset.rfl)
    · exact hz₂.1 (div_nonneg (sub_nonneg.mpr hz)
        (sub_nonneg.mpr hr.le)) (Subset.rfl)
  · right
    have hc : y ∉ closure S := fun hcl => hy ⟨hcl, hi⟩
    have hyS : Sᶜ ∈ 𝓝 y := by
      rw [← mem_interior_iff_mem_nhds, interior_compl]
      exact hc
    have hleft := chordApprox_transfer hD hl.ne
      (show (l, v) ∈ D from hv) hyS
    have hright := chordApprox_transfer hD hr.ne'
      (show (r, w) ∈ D from hw) hyS
    change (s, y) ∈ (closure D)ᶜ
    rw [← interior_compl, mem_interior_iff_mem_nhds]
    filter_upwards [hleft, hright] with z hz₁ hz₂
    rcases le_total z.1 s with hz | hz
    · exact hz₂.2 (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr hz) (sub_nonneg.mpr hr.le)) (Subset.rfl)
    · exact hz₁.2 (div_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr hz) (sub_nonpos.mpr hl.le)) (Subset.rfl)

private lemma chordApprox_ae_continuous {q : ℝ × Vec k → ℝ}
    (h : LineData q) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 2) :
    ∀ᵐ y : Vec k, ContinuousAt q (s, y) := by
  filter_upwards [chordApprox_ae_section h hs] with y hy
  rcases hy with hi | ho
  · have hc := (chordApprox_log_concave h).continuousOn_interior
    have hl : ContinuousAt (fun z => Real.log (q z)) (s, y) :=
      hc.continuousAt (isOpen_interior.mem_nhds hi)
    have he : (fun z => Real.exp (Real.log (q z))) =ᶠ[𝓝 (s, y)] q := by
      filter_upwards [mem_interior_iff_mem_nhds.mp hi] with z hz
      exact Real.exp_log hz
    exact hl.rexp.congr_of_eventuallyEq he.symm
  · have hm : {z | 0 < q z}ᶜ ∈ 𝓝 (s, y) := by
      rw [← mem_interior_iff_mem_nhds, interior_compl]
      exact ho
    have he : q =ᶠ[𝓝 (s, y)] fun _ => (0 : ℝ) := by
      filter_upwards [hm] with z hz
      exact le_antisymm (not_lt.mp hz) (h.nonneg z)
    exact continuousAt_const.congr_of_eventuallyEq he

private def chordApprox_cut (q : ℝ × Vec k → ℝ) (R : ℝ) :
    ℝ × Vec k → ℝ :=
  {w : ℝ × Vec k | R ≤ ‖w‖}.indicator q

private lemma chordApprox_cut_integrable {q : ℝ × Vec k → ℝ}
    (h : LineData q) (R : ℝ) :
    Integrable (chordApprox_cut q R) := by
  exact h.integrable.indicator (measurableSet_le measurable_const measurable_norm)

private lemma chordApprox_cut_bounds {q : ℝ × Vec k → ℝ}
    (h : LineData q) (R : ℝ) (w : ℝ × Vec k) :
    0 ≤ chordApprox_cut q R w ∧ chordApprox_cut q R w ≤ q w := by
  by_cases hw : R ≤ ‖w‖
  · simp [chordApprox_cut, hw, h.nonneg w]
  · simp [chordApprox_cut, hw, h.nonneg w]

private lemma chordApprox_cut_limit {q : ℝ × Vec k → ℝ}
    (h : LineData q) :
    Tendsto (fun R => ∫ w, chordApprox_cut q R w) atTop (𝓝 0) := by
  have ht : Tendsto (fun R => ∫ w, chordApprox_cut q R w) atTop
      (𝓝 (∫ _w : ℝ × Vec k, (0 : ℝ))) := by
    apply tendsto_integral_filter_of_dominated_convergence q
    · exact Eventually.of_forall fun R =>
        (chordApprox_cut_integrable h R).aestronglyMeasurable
    · refine Eventually.of_forall fun R => Eventually.of_forall fun w => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (chordApprox_cut_bounds h R w).1]
      exact (chordApprox_cut_bounds h R w).2
    · exact h.integrable
    · refine Eventually.of_forall fun w => ?_
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop ‖w‖] with R hR
      simp [chordApprox_cut, not_le.mpr hR]
  simpa using ht

private lemma chordApprox_shift_lower {q : ℝ × Vec k → ℝ}
    (h : LineData q) {x : ℝ × Vec k} {L r : ℝ} (hr : 0 < r)
    (hloc : ∀ u ∈ Metric.ball x r, Real.exp L < q u) :
    ∃ m : ℝ, 0 < m ∧ ∀ z, 0 < q z → ∀ R : ℝ,
      R ≤ 0 ∨ 2 * R + ‖x‖ + r ≤ ‖z‖ →
      m * Real.exp ((L + Real.log (q z)) / 2) ≤
        ∫ w, chordApprox_cut q R w := by
  let B := Metric.ball (0 : ℝ × Vec k) (r / 2)
  let m := volume.real B
  have hr' : 0 < r / 2 := by positivity
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBpos : 0 < volume B :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self hr'⟩
  have hBfin : volume B < ⊤ := by
    exact lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
      (isCompact_closedBall (0 : ℝ × Vec k) (r / 2)).measure_lt_top
  have hm : 0 < m := ENNReal.toReal_pos hBpos.ne' hBfin.ne
  refine ⟨m, hm, ?_⟩
  intro z hz R hR
  let c := (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • z
  let d := Real.exp ((L + Real.log (q z)) / 2)
  let F : ℝ × Vec k → ℝ := B.indicator (fun _ => d)
  have hd : 0 < d := Real.exp_pos _
  have hshift : (∫ w, F (w + -c)) = m * d := by
    have hprod (a : ℝ × Vec k) :
        (∫ w, F (w + -a)) = ∫ t : ℝ, ∫ y : Vec k, F (t, y) := by
      rw [show (fun w => F (w + -a)) = (fun w => F (-a + w)) from
        funext fun w => congrArg F (add_comm w (-a))]
      have hi : Integrable (fun w => F (-a + w)) := by
        have he : (fun w => F (-a + w)) =
            (Metric.ball a (r / 2)).indicator (fun _ => d) := by
          funext w
          rw [add_comm (-a) w]
          simp [F, B, Set.indicator, Metric.mem_ball, dist_eq_norm, sub_eq_add_neg]
        rw [he]
        have hfin : volume (Metric.ball a (r / 2)) < ⊤ :=
          lt_of_le_of_lt (measure_mono Metric.ball_subset_closedBall)
            (isCompact_closedBall a (r / 2)).measure_lt_top
        have hconst : IntegrableOn (fun _ : ℝ × Vec k => d)
            (Metric.ball a (r / 2)) :=
          integrableOn_const hfin.ne (hC := by simp)
        rw [integrable_indicator_iff Metric.isOpen_ball.measurableSet]
        exact hconst
      have hinner (g : Vec k → ℝ) :
          (∫ y, g (-a.2 + y)) = ∫ y, g y := by
        rw [integral_add_left_eq_self]
      have houter (g : ℝ → ℝ) :
          (∫ t, g (-a.1 + t)) = ∫ t, g t := by
        rw [integral_add_left_eq_self]
      calc
        _ = ∫ t : ℝ, ∫ y : Vec k, F (-a.1 + t, -a.2 + y) :=
          integral_prod (μ := (volume : Measure ℝ))
            (ν := (volume : Measure (Vec k))) (fun w => F (-a + w)) hi
        _ = ∫ t : ℝ, ∫ y : Vec k, F (-a.1 + t, y) := by
          apply integral_congr_ae
          exact Eventually.of_forall fun t => hinner (fun y => F (-a.1 + t, y))
        _ = _ := houter (fun t => ∫ y : Vec k, F (t, y))
    rw [hprod c, ← hprod 0]
    simp only [neg_zero, add_zero]
    unfold F
    rw [integral_indicator hB, setIntegral_const, smul_eq_mul]
  have hfi : Integrable (fun w => F (w + -c)) := by
    by_contra hn
    rw [integral_undef hn] at hshift
    exact (mul_pos hm hd).ne hshift
  change m * d ≤ ∫ w, chordApprox_cut q R w
  rw [← hshift]
  apply integral_mono hfi (chordApprox_cut_integrable h R)
  intro w
  change F (w + -c) ≤ chordApprox_cut q R w
  by_cases hw : w + -c ∈ B
  · let u := (2 : ℝ) • w - z
    have he : u - x = (2 : ℝ) • (w + -c) := by
      dsimp only [u, c]
      module
    have hw' : ‖w + -c‖ < r / 2 := by
      simpa only [B, Metric.mem_ball, dist_zero_right] using hw
    have hux : ‖u - x‖ < r := by
      rw [he, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hu : u ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm]
      exact hux
    have hRu : R ≤ ‖w‖ := by
      rcases hR with hR | hR
      · exact hR.trans (norm_nonneg _)
      · have h₁ := norm_add_le (u - x) x
        rw [sub_add_cancel] at h₁
        have h₂ := norm_sub_le ((2 : ℝ) • w) u
        rw [show (2 : ℝ) • w - u = z by
              unfold u
              abel,
            norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h₂
        linarith only [hR, h₁, h₂, hux]
    have huq : 0 < q u := (Real.exp_pos _).trans (hloc u hu)
    have hlu : L ≤ Real.log (q u) :=
      (Real.le_log_iff_exp_le huq).2 (hloc u hu).le
    have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hsum : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    have hmix : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • z = w := by
      unfold u
      module
    have hp : 0 < q ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • z) :=
      (chordApprox_log_concave h).1 huq hz hhalf hhalf hsum
    have hl := (chordApprox_log_concave h).2 huq hz hhalf hhalf hsum
    change 1 / 2 * Real.log (q u) + 1 / 2 * Real.log (q z) ≤
      Real.log (q ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • z)) at hl
    rw [hmix] at hp hl
    have hwS : w ∈ {v : ℝ × Vec k | R ≤ ‖v‖} := hRu
    unfold F chordApprox_cut
    rw [Set.indicator_of_mem hw, Set.indicator_of_mem hwS]
    apply (Real.le_log_iff_exp_le hp).mp
    linarith only [hlu, hl]
  · have he : F (w + -c) = 0 := by
      simp [F, hw]
    rw [he]
    exact (chordApprox_cut_bounds h R w).1

theorem chordApprox_exponential_bound {q : ℝ × Vec k → ℝ}
    (h : LineData q) :
    ∃ A b : ℝ, 0 < b ∧ ∀ z, q z ≤ Real.exp (A - b * ‖z‖) := by
  obtain ⟨x, hx, hqx⟩ : ∃ x, ContinuousAt q x ∧ 0 < q x := by
    by_contra! hn
    have hz : ∀ᵐ y : Vec k, q (0, y) ≤ 0 := by
      filter_upwards [chordApprox_ae_continuous h
        (s := 0) (by constructor <;> norm_num)] with y hy
      exact hn (0, y) hy
    exact (chordApprox_mass_pos h (s := 0)
      (by constructor <;> norm_num)).not_ge (integral_nonpos_of_ae hz)
  let L := Real.log (q x) - 1
  have hlx : Real.exp L < q x := by
    apply (Real.lt_log_iff_exp_lt hqx).mp
    unfold L
    linarith
  have hloc : {u | Real.exp L < q u} ∈ 𝓝 x :=
    hx.eventually (lt_mem_nhds hlx)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hloc
  obtain ⟨m, hm, hlow⟩ := chordApprox_shift_lower h
    (x := x) (L := L) hr (fun _ hu => hball hu)
  let T : ℝ → ℝ := fun R => ∫ w, chordApprox_cut q R w
  let U := max (Real.log (q x)) (2 * Real.log (T 0 / m) - L)
  have hU (z : ℝ × Vec k) (hz : 0 < q z) : Real.log (q z) ≤ U := by
    have he : Real.exp ((L + Real.log (q z)) / 2) ≤ T 0 / m := by
      apply (le_div_iff₀ hm).2
      rw [mul_comm]
      exact hlow z hz 0 (Or.inl le_rfl)
    have hl := Real.log_le_log (Real.exp_pos _) he
    rw [Real.log_exp] at hl
    apply le_trans _ (le_max_right _ _)
    linarith only [hl]
  have hT : Tendsto T atTop (𝓝 0) := chordApprox_cut_limit h
  have hev : ∀ᶠ R in atTop, T R < m * Real.exp L :=
    hT.eventually (gt_mem_nhds (mul_pos hm (Real.exp_pos L)))
  obtain ⟨R, hR, hsmall⟩ :=
    ((eventually_gt_atTop (0 : ℝ)).and hev).exists
  let D := 2 * R + ‖x‖ + r
  let H := D + ‖x‖
  have hD : 0 < D := by unfold D; positivity
  have hH : 0 < H := by unfold H; positivity
  have htail (w : ℝ × Vec k) (hw : 0 < q w) (hw' : D ≤ ‖w‖) :
      Real.log (q w) < L := by
    have hlo : m * Real.exp ((L + Real.log (q w)) / 2) ≤ T R :=
      hlow w hw R (Or.inr hw')
    by_contra! hn
    have he : Real.exp L ≤ Real.exp ((L + Real.log (q w)) / 2) :=
      Real.exp_le_exp.mpr (by linarith only [hn])
    exact hsmall.not_ge ((mul_le_mul_of_nonneg_left he hm.le).trans hlo)
  refine ⟨U + 1, 1 / H, by positivity, fun z => ?_⟩
  by_cases hz : 0 < q z
  · rw [← Real.log_le_iff_le_exp hz, one_div, mul_comm H⁻¹,
      ← div_eq_mul_inv]
    by_cases hnear : ‖z‖ ≤ H
    · have he : ‖z‖ / H ≤ 1 := by
        apply (div_le_iff₀ hH).2
        simpa using hnear
      linarith only [he, hU z hz]
    · have hfar : H < ‖z‖ := lt_of_not_ge hnear
      have hn : 0 < ‖z‖ := hH.trans hfar
      let t := H / ‖z‖
      have ht : 0 < t := div_pos hH hn
      have ht' : t < 1 := by
        apply (div_lt_iff₀ hn).2
        simpa using hfar
      have ha : 0 ≤ 1 - t := sub_nonneg.mpr ht'.le
      let w := (1 - t) • x + t • z
      have hw : 0 < q w :=
        (chordApprox_log_concave h).1 hqx hz ha ht.le (sub_add_cancel 1 t)
      have hdist : D ≤ ‖w‖ := by
        have htri := norm_sub_le w ((1 - t) • x)
        have he : w - (1 - t) • x = t • z := by
          unfold w
          abel
        rw [he, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_pos ht, abs_of_nonneg ha] at htri
        have h₁ : t * ‖z‖ = H := div_mul_cancel₀ _ hn.ne'
        have h₂ : (1 - t) * ‖x‖ ≤ ‖x‖ :=
          mul_le_of_le_one_left (norm_nonneg _) (by linarith only [ht])
        unfold H at h₁
        linarith only [htri, h₁, h₂]
      have hlt := htail w hw hdist
      have hl := (chordApprox_log_concave h).2 hqx hz ha ht.le
        (sub_add_cancel 1 t)
      change (1 - t) * Real.log (q x) + t * Real.log (q z) ≤
        Real.log (q w) at hl
      have he : t * (‖z‖ / H) = 1 := by
        unfold t
        field_simp
      have hdecay : Real.log (q z) ≤ Real.log (q x) - ‖z‖ / H := by
        apply le_of_mul_le_mul_left _ ht
        unfold L at hlt
        linarith only [he, hl, hlt]
      have hxU : Real.log (q x) ≤ U := le_max_left _ _
      linarith only [hdecay, hxU]
  · exact (not_lt.mp hz).trans (Real.exp_pos _).le

private abbrev chordApprox_Aff (k : ℕ) :=
  ((ℝ × Vec k) →L[ℝ] ℝ) × ℝ

private def chordApprox_val (p : chordApprox_Aff k) (z : ℝ × Vec k) : ℝ :=
  p.1 z + p.2

private def chordApprox_bounds (q : ℝ × Vec k → ℝ) :
    Set (chordApprox_Aff k) :=
  {p | ∀ z, q z ≤ Real.exp (-chordApprox_val p z)}

private lemma chordApprox_hypograph {q : ℝ × Vec k → ℝ}
    (h : LineData q) :
    Convex ℝ {p : (ℝ × Vec k) × ℝ | Real.exp p.2 ≤ q p.1} := by
  intro x hx y hy a b ha hb hab
  change Real.exp x.2 ≤ q x.1 at hx
  change Real.exp y.2 ≤ q y.1 at hy
  have hx' := (Real.exp_pos _).trans_le hx
  have hy' := (Real.exp_pos _).trans_le hy
  have hc := chordApprox_log_concave h
  have hm : 0 < q (a • x.1 + b • y.1) := hc.1 hx' hy' ha hb hab
  have hl := hc.2 hx' hy' ha hb hab
  change Real.exp (a * x.2 + b * y.2) ≤ q (a • x.1 + b • y.1)
  apply (Real.le_log_iff_exp_le hm).mp
  have hlx := (Real.le_log_iff_exp_le hx').mpr hx
  have hly := (Real.le_log_iff_exp_le hy').mpr hy
  exact le_trans (add_le_add (mul_le_mul_of_nonneg_left hlx ha)
    (mul_le_mul_of_nonneg_left hly hb)) hl

private lemma chordApprox_separate {q : ℝ × Vec k → ℝ}
    (h : LineData q) {A : ℝ} (hA : ∀ z, q z ≤ Real.exp A)
    {z : ℝ × Vec k} (hz : ContinuousAt q z) {a : ℝ} (ha : q z < a) :
    ∃ p ∈ chordApprox_bounds q, Real.exp (-chordApprox_val p z) < a := by
  let D := {p : (ℝ × Vec k) × ℝ | Real.exp p.2 ≤ q p.1}
  have ha' : 0 < a := (h.nonneg z).trans_lt ha
  have hout : (z, Real.log a) ∉ closure D := by
    have hc₁ : ContinuousAt (fun p : (ℝ × Vec k) × ℝ => q p.1)
        (z, Real.log a) :=
      hz.comp continuousAt_fst
    have hc₂ : ContinuousAt (fun p : (ℝ × Vec k) × ℝ => Real.exp p.2)
        (z, Real.log a) :=
      continuousAt_snd.rexp
    have he : ∀ᶠ p : (ℝ × Vec k) × ℝ in 𝓝 (z, Real.log a),
        q p.1 < Real.exp p.2 :=
      hc₁.eventually_lt hc₂ (by simpa [Real.exp_log ha'])
    change (z, Real.log a) ∈ (closure D)ᶜ
    rw [← interior_compl, mem_interior_iff_mem_nhds]
    filter_upwards [he] with p hp
    exact not_le.mpr hp
  have hD : Convex ℝ D := chordApprox_hypograph h
  obtain ⟨f, c, hf, hc⟩ :=
    geometric_hahn_banach_closed_point hD.closure isClosed_closure hout
  let L : (ℝ × Vec k) →L[ℝ] ℝ :=
    f.comp (ContinuousLinearMap.inl ℝ (ℝ × Vec k) ℝ)
  let b : ℝ := f (0, 1)
  have hsplit (x : ℝ × Vec k) (t : ℝ) :
      f (x, t) = L x + b * t := by
    have he : (x, t) = (x, (0 : ℝ)) + t • ((0 : ℝ × Vec k), (1 : ℝ)) := by
      ext <;> simp
    rw [he, map_add, map_smul]
    change L x + t * b = L x + b * t
    ring
  have hbase (x : ℝ × Vec k) (t : ℝ) (ht : Real.exp t ≤ q x) :
      L x + b * t < c := by
    rw [← hsplit]
    exact hf (x, t) (subset_closure (show (x, t) ∈ D from ht))
  have hb : 0 ≤ b := by
    by_contra! hneg
    obtain ⟨y, hy⟩ := chordApprox_point_pos
      (chordApprox_mass_pos h (s := 0) (by constructor <;> norm_num))
    let x : ℝ × Vec k := (0, y)
    have hx : 0 < q x := hy
    have ht := hbase x (Real.log (q x)) (Real.exp_log hx).le
    let t := (c - L x) / b
    have htl : t ≤ Real.log (q x) := by
      apply (div_le_iff_of_neg hneg).2
      linarith
    have ht' := hbase x t ((Real.exp_le_exp.mpr htl).trans (Real.exp_log hx).le)
    have he : b * t = c - L x := by
      unfold t
      field_simp [hneg.ne]
    linarith
  rw [hsplit] at hc
  have heps : ∃ ε : ℝ, 0 < ε ∧
      c + ε * A < L z + (b + ε) * Real.log a := by
    have hcont₁ : Continuous (fun ε : ℝ => c + ε * A) := by fun_prop
    have hcont₂ : Continuous (fun ε : ℝ => L z + (b + ε) * Real.log a) := by
      fun_prop
    have he : ∀ᶠ ε : ℝ in 𝓝[>] 0,
        c + ε * A < L z + (b + ε) * Real.log a :=
      (hcont₁.continuousAt.eventually_lt hcont₂.continuousAt
        (by simpa using hc)).filter_mono nhdsWithin_le_nhds
    have hright : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
    exact (hright.and he).exists
  obtain ⟨ε, hε, hε'⟩ := heps
  have hb' : 0 < b + ε := add_pos_of_nonneg_of_pos hb hε
  let p : chordApprox_Aff k :=
    ((b + ε)⁻¹ • L, -(c + ε * A) / (b + ε))
  have hp (x : ℝ × Vec k) :
      -chordApprox_val p x = (c + ε * A - L x) / (b + ε) := by
    change -((b + ε)⁻¹ * L x + -(c + ε * A) / (b + ε)) = _
    ring
  refine ⟨p, ?_, ?_⟩
  · intro x
    by_cases hx : 0 < q x
    · rw [hp, ← Real.log_le_iff_le_exp hx]
      apply (le_div_iff₀ hb').2
      have hlog := Real.log_le_log hx (hA x)
      rw [Real.log_exp] at hlog
      have ht := hbase x (Real.log (q x)) (Real.exp_log hx).le
      nlinarith [mul_le_mul_of_nonneg_left hlog hε.le]
    · exact (not_lt.mp hx).trans (Real.exp_pos _).le
  · rw [hp, ← Real.lt_log_iff_exp_lt ha']
    apply (div_lt_iff₀ hb').2
    linarith

private lemma chordApprox_dense_bounds {q : ℝ × Vec k → ℝ}
    (h : LineData q) {A b : ℝ} (hb : 0 < b)
    (hbound : ∀ z, q z ≤ Real.exp (A - b * ‖z‖)) :
    ∃ p : ℕ → chordApprox_Aff k,
      (∀ i, p i ∈ chordApprox_bounds q) ∧
      (∀ z, ContinuousAt q z → ∀ a, q z < a →
        ∃ i, Real.exp (-chordApprox_val (p i) z) < a) ∧
      (∀ L : (ℝ × Vec k) →L[ℝ] ℝ, (∀ z, L z ≤ b * ‖z‖) →
        ∃ i, ∀ z, L z - b / 2 * ‖z‖ - (A + 1) ≤ chordApprox_val (p i) z) := by
  have hA : ∀ z, q z ≤ Real.exp A := by
    intro z
    apply (hbound z).trans
    exact Real.exp_le_exp.mpr (sub_le_self _ (mul_nonneg hb.le (norm_nonneg _)))
  have hmem (L : (ℝ × Vec k) →L[ℝ] ℝ) (hL : ∀ z, L z ≤ b * ‖z‖) :
      (L, -A) ∈ chordApprox_bounds q := by
    intro z
    apply (hbound z).trans
    apply Real.exp_le_exp.mpr
    change A - b * ‖z‖ ≤ -(L z + -A)
    linarith [hL z]
  let B := chordApprox_bounds q
  haveI : Nonempty B := by
    refine ⟨⟨(0, -A), hmem 0 ?_⟩⟩
    intro z
    simpa using mul_nonneg hb.le (norm_nonneg z)
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq B
  refine ⟨fun i => (d i).val, fun i => (d i).property, ?_, ?_⟩
  · intro z hz a ha
    obtain ⟨p, hp, hpa⟩ := chordApprox_separate h hA hz ha
    let U := {v : B | Real.exp (-chordApprox_val v.val z) < a}
    have ho : IsOpen U := by
      unfold U chordApprox_val
      apply isOpen_lt <;> fun_prop
    obtain ⟨i, hi⟩ := hd.exists_mem_open ho ⟨⟨p, hp⟩, hpa⟩
    exact ⟨i, hi⟩
  · intro L hL
    let U := {v : B | ‖v.val.1 - L‖ < b / 2 ∧ -A - 1 < v.val.2}
    have ho : IsOpen U := by
      change IsOpen ({v : B | ‖v.val.1 - L‖ < b / 2} ∩
        {v : B | -A - 1 < v.val.2})
      apply IsOpen.inter
      · apply isOpen_lt <;> fun_prop
      · apply isOpen_lt <;> fun_prop
    have hn : U.Nonempty := by
      refine ⟨⟨(L, -A), hmem L hL⟩, ?_⟩
      change ‖L - L‖ < b / 2 ∧ -A - 1 < -A
      rw [sub_self, norm_zero]
      constructor <;> linarith
    obtain ⟨i, hi⟩ := hd.exists_mem_open ho hn
    change ‖(d i).val.1 - L‖ < b / 2 ∧ -A - 1 < (d i).val.2 at hi
    refine ⟨i, fun z => ?_⟩
    have he := ((d i).val.1 - L).le_opNorm z
    have ht := he.trans
      (mul_le_mul_of_nonneg_right hi.1.le (norm_nonneg z))
    change ‖(d i).val.1 z - L z‖ ≤ b / 2 * ‖z‖ at ht
    rw [Real.norm_eq_abs] at ht
    unfold chordApprox_val
    linarith [(abs_le.mp ht).1, hi.2]

private lemma chordApprox_sum_deriv {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (g : ι → ℝ) (t : ℝ)
    (h : ∀ i, HasDerivAt (f i) (g i) t) :
    HasDerivAt (fun x => ∑ i ∈ s, f i x) (∑ i ∈ s, g i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (hasDerivAt_const t (0 : ℝ))
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

private lemma chordApprox_variance {ι : Type*} (s : Finset ι)
    (a e : ι → ℝ) (he : ∀ i, 0 ≤ e i)
    (hs : 0 < ∑ i ∈ s, e i)
    {M : ℝ} (hM : ∀ i ∈ s, a i ^ 2 ≤ M) :
    let S := ∑ i ∈ s, e i
    let P := ∑ i ∈ s, a i * e i
    let T := ∑ i ∈ s, a i ^ 2 * e i
    0 ≤ (T * S - P * P) / S ^ 2 ∧
      (T * S - P * P) / S ^ 2 ≤ M := by
  intro S P T
  have hs' : 0 < S := hs
  have hsq : 0 ≤ ∑ i ∈ s, (a i * S - P) ^ 2 * e i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (he i)
  have heq : (∑ i ∈ s, (a i * S - P) ^ 2 * e i) =
      (T * S - P * P) * S := by
    calc
      _ = ∑ i ∈ s, (a i ^ 2 * e i * S ^ 2 -
          a i * e i * (2 * S * P) + e i * P ^ 2) := by
            apply Finset.sum_congr rfl
            intro i _
            ring
      _ = T * S ^ 2 - P * (2 * S * P) + S * P ^ 2 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
              ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
      _ = _ := by ring
  rw [heq] at hsq
  have hn : 0 ≤ T * S - P * P := nonneg_of_mul_nonneg_left hsq hs'
  have ht : T ≤ M * S := by
    dsimp only [T, S]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_right (hM i hi) (he i)
  refine ⟨div_nonneg hn (sq_nonneg _), ?_⟩
  apply (div_le_iff₀ (sq_pos_of_pos hs')).2
  nlinarith [mul_le_mul_of_nonneg_right ht hs'.le, sq_nonneg P]

private def chordApprox_sum (p : ℕ → chordApprox_Aff k)
    (n : ℕ) (r : ℝ) (z : ℝ × Vec k) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), Real.exp (r * chordApprox_val (p i) z)

private lemma chordApprox_sum_pos (p : ℕ → chordApprox_Aff k)
    (n : ℕ) (r : ℝ) (z : ℝ × Vec k) :
    0 < chordApprox_sum p n r z := by
  unfold chordApprox_sum
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _)
    ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ _)⟩

private def chordApprox_energy (p : ℕ → chordApprox_Aff k)
    (n : ℕ) (δ r : ℝ) (z : ℝ × Vec k) : ℝ :=
  δ * chordApprox_Q z + Real.log (chordApprox_sum p n r z) / r

private lemma chordApprox_smooth (p : ℕ → chordApprox_Aff k)
    (n : ℕ) (δ r : ℝ) :
    ContDiff ℝ ∞ (chordApprox_energy p n δ r) := by
  have hQ : ContDiff ℝ ∞ (chordApprox_Q (k := k)) := by
    unfold chordApprox_Q sqNorm
    fun_prop
  have hS : ContDiff ℝ ∞ (chordApprox_sum p n r) := by
    unfold chordApprox_sum chordApprox_val
    fun_prop
  have hl : ContDiff ℝ ∞ (fun z => Real.log (chordApprox_sum p n r z)) :=
    hS.log (fun z => (chordApprox_sum_pos p n r z).ne')
  unfold chordApprox_energy
  fun_prop

private lemma chordApprox_line_deriv (p : ℕ → chordApprox_Aff k)
    (n : ℕ) (δ r : ℝ) (z w : ℝ × Vec k) :
    let I := Finset.range (n + 1)
    let a := fun i => r * (p i).1 w
    let e := fun i => Real.exp (r * chordApprox_val (p i) z)
    let S := ∑ i ∈ I, e i
    let P := ∑ i ∈ I, a i * e i
    let T := ∑ i ∈ I, a i ^ 2 * e i
    iteratedDeriv 2 (fun t : ℝ => chordApprox_energy p n δ r (z + t • w)) 0 =
      2 * δ * chordApprox_Q w + ((T * S - P * P) / S ^ 2) / r := by
  intro I a e S P T
  let E : ℕ → ℝ → ℝ := fun i t =>
    Real.exp (r * chordApprox_val (p i) (z + t • w))
  let U : ℝ → ℝ := fun t => ∑ i ∈ I, E i t
  let W : ℝ → ℝ := fun t => ∑ i ∈ I, a i * E i t
  have hE (i : ℕ) (t : ℝ) : HasDerivAt (E i) (a i * E i t) t := by
    have hlin : HasDerivAt
        (fun u : ℝ => r * chordApprox_val (p i) (z + u • w)) (a i) t := by
      have heq : (fun u : ℝ => r * chordApprox_val (p i) (z + u • w)) =
          fun u : ℝ => r * ((p i).1 z + u * (p i).1 w + (p i).2) := by
        funext u
        simp [chordApprox_val, map_add, map_smul]
      rw [heq]
      simpa only [a, one_mul, zero_add, add_zero] using
        ((((hasDerivAt_id' t).mul_const ((p i).1 w)).const_add
          ((p i).1 z)).add_const ((p i).2)).const_mul r
    simpa only [E, mul_comm] using hlin.exp
  have hU (t : ℝ) : HasDerivAt U (W t) t :=
    chordApprox_sum_deriv I E (fun i => a i * E i t) t (fun i => hE i t)
  have hW : HasDerivAt W T 0 := by
    have heq (i : ℕ) : E i 0 = e i := by simp [E, e]
    apply chordApprox_sum_deriv I (fun i t => a i * E i t)
      (fun i => a i ^ 2 * e i) 0
    intro i
    convert (hE i 0).const_mul (a i) using 1
    rw [heq]
    ring
  have hpos (t : ℝ) : 0 < U t :=
    chordApprox_sum_pos p n r (z + t • w)
  have hU₀ : U 0 = S := by
    simp [U, E, S, e]
  have hW₀ : W 0 = P := by
    simp [W, E, P, e]
  obtain ⟨b, hb⟩ := chordApprox_Q_line z w
  let F : ℝ → ℝ := fun t => chordApprox_energy p n δ r (z + t • w)
  let G : ℝ → ℝ :=
    fun t => δ * (b + 2 * chordApprox_Q w * t) + (W t / U t) / r
  have hF (t : ℝ) : HasDerivAt F (G t) t := by
    have hQ : HasDerivAt (fun u : ℝ => chordApprox_Q (z + u • w))
        (b + 2 * chordApprox_Q w * t) t := by
      rw [show (fun u : ℝ => chordApprox_Q (z + u • w)) =
        (fun u : ℝ => chordApprox_Q z + b * u + chordApprox_Q w * u ^ 2)
          from funext hb]
      convert (((hasDerivAt_id' t).const_mul b).const_add
        (chordApprox_Q z)).add
          (((hasDerivAt_id' t).pow 2).const_mul (chordApprox_Q w)) using 1
      norm_num
      ring
    exact (hQ.const_mul δ).add (((hU t).log (hpos t).ne').div_const r)
  have hG : HasDerivAt G
      (2 * δ * chordApprox_Q w + ((T * S - P * P) / S ^ 2) / r) 0 := by
    have h₁ := ((((hasDerivAt_id' (0 : ℝ)).const_mul
      (2 * chordApprox_Q w)).const_add b).const_mul δ)
    have h₂ := (hW.div (hU 0) (hpos 0).ne').div_const r
    convert h₁.add h₂ using 1
    rw [hW₀, hU₀]
    ring
  have hder : deriv F = G := funext fun t => (hF t).deriv
  change iteratedDeriv 2 F 0 = _
  rw [show (2 : ℕ) = 0 + 1 + 1 by rfl, iteratedDeriv_succ,
    iteratedDeriv_succ, iteratedDeriv_zero, hder]
  exact hG.deriv

private lemma chordApprox_potential (p : ℕ → chordApprox_Aff k)
    (n : ℕ) {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r) :
    ∃ α β : ℝ, SmoothPotential (chordApprox_energy p n δ r) α β := by
  let I := Finset.range (n + 1)
  let C : ℝ := ∑ i ∈ I, (r * ‖(p i).1‖) ^ 2
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hboth (z w : ℝ × Vec k) :
      2 * δ * chordApprox_Q w ≤
        iteratedDeriv 2 (fun t : ℝ => chordApprox_energy p n δ r (z + t • w)) 0 ∧
      iteratedDeriv 2 (fun t : ℝ => chordApprox_energy p n δ r (z + t • w)) 0 ≤
        (2 * δ + C / r) * chordApprox_Q w := by
    let a : ℕ → ℝ := fun i => r * (p i).1 w
    let e : ℕ → ℝ := fun i => Real.exp (r * chordApprox_val (p i) z)
    have ha (i : ℕ) (hi : i ∈ I) : a i ^ 2 ≤ C * chordApprox_Q w := by
      have hiC : (r * ‖(p i).1‖) ^ 2 ≤ C :=
        Finset.single_le_sum (f := fun j => (r * ‖(p j).1‖) ^ 2)
          (fun _ _ => sq_nonneg _) hi
      have hnorm := (p i).1.le_opNorm w
      rw [Real.norm_eq_abs] at hnorm
      calc
        a i ^ 2 = (r * |(p i).1 w|) ^ 2 := by
          simp only [a, mul_pow, sq_abs]
        _ ≤ (r * (‖(p i).1‖ * ‖w‖)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hr.le (abs_nonneg _))
            (mul_le_mul_of_nonneg_left hnorm hr.le) 2
        _ = (r * ‖(p i).1‖) ^ 2 * ‖w‖ ^ 2 := by ring
        _ ≤ C * chordApprox_Q w :=
          mul_le_mul hiC (chordApprox_norm_sq w) (sq_nonneg _) hC
    have hv := chordApprox_variance I a e
      (fun _ => (Real.exp_pos _).le) (chordApprox_sum_pos p n r z) ha
    let S := ∑ i ∈ I, e i
    let P := ∑ i ∈ I, a i * e i
    let T := ∑ i ∈ I, a i ^ 2 * e i
    let B := (T * S - P * P) / S ^ 2
    change 0 ≤ B ∧ B ≤ C * chordApprox_Q w at hv
    have he := chordApprox_line_deriv p n δ r z w
    change iteratedDeriv 2
      (fun t : ℝ => chordApprox_energy p n δ r (z + t • w)) 0 =
        2 * δ * chordApprox_Q w + B / r at he
    rw [he]
    constructor
    · exact le_add_of_nonneg_right (div_nonneg hv.1 hr.le)
    · calc
        _ ≤ 2 * δ * chordApprox_Q w + C * chordApprox_Q w / r :=
          add_le_add_right (div_le_div_of_nonneg_right hv.2 hr.le) _
        _ = _ := by ring
  refine ⟨2 * δ, 2 * δ + C / r, ?_⟩
  exact ⟨by positivity, le_add_of_nonneg_right (div_nonneg hC hr.le),
    chordApprox_smooth p n δ r, fun z w => (hboth z w).1,
    fun z w => (hboth z w).2⟩

private def chordApprox_V (p : ℕ → chordApprox_Aff k)
    (n : ℕ) : ℝ × Vec k → ℝ :=
  chordApprox_energy p n (1 / ((n : ℝ) + 1)) (((n : ℝ) + 1) ^ 2)

private lemma chordApprox_V_smooth (p : ℕ → chordApprox_Aff k) (n : ℕ) :
    ∃ α β : ℝ, SmoothPotential (chordApprox_V p n) α β := by
  unfold chordApprox_V
  exact chordApprox_potential p n (by positivity) (by positivity)

private lemma chordApprox_V_lower (p : ℕ → chordApprox_Aff k)
    {i n : ℕ} (hi : i ≤ n) (z : ℝ × Vec k) :
    chordApprox_val (p i) z ≤ chordApprox_V p n z := by
  let r := ((n : ℝ) + 1) ^ 2
  have hr : 0 < r := by unfold r; positivity
  have hs : Real.exp (r * chordApprox_val (p i) z) ≤ chordApprox_sum p n r z :=
    Finset.single_le_sum
      (f := fun j => Real.exp (r * chordApprox_val (p j) z))
      (fun _ _ => (Real.exp_pos _).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hl := Real.log_le_log (Real.exp_pos _) hs
  rw [Real.log_exp] at hl
  have hd : chordApprox_val (p i) z ≤ Real.log (chordApprox_sum p n r z) / r := by
    apply (le_div_iff₀ hr).2
    rwa [mul_comm]
  exact hd.trans (le_add_of_nonneg_left
    (mul_nonneg (by positivity) (chordApprox_Q_nonneg z)))

private lemma chordApprox_V_upper {q : ℝ × Vec k → ℝ}
    {p : ℕ → chordApprox_Aff k} (hp : ∀ i, p i ∈ chordApprox_bounds q)
    (n : ℕ) {z : ℝ × Vec k} (hz : 0 < q z) :
    chordApprox_V p n z ≤
      -Real.log (q z) + (chordApprox_Q z + 1) / ((n : ℝ) + 1) := by
  let m := (n : ℝ) + 1
  have hm : 0 < m := by unfold m; positivity
  have hmi : 0 < m ^ 2 := sq_pos_of_pos hm
  have hval (i : ℕ) : chordApprox_val (p i) z ≤ -Real.log (q z) := by
    have he := Real.log_le_log hz (hp i z)
    rw [Real.log_exp] at he
    linarith
  have hsum : chordApprox_sum p n (m ^ 2) z ≤
      m * Real.exp (m ^ 2 * (-Real.log (q z))) := by
    unfold chordApprox_sum
    calc
      _ ≤ ∑ _i ∈ Finset.range (n + 1),
          Real.exp (m ^ 2 * (-Real.log (q z))) := by
        apply Finset.sum_le_sum
        intro i _
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hval i) hmi.le)
      _ = _ := by simp [m]
  have hl := Real.log_le_log (chordApprox_sum_pos p n (m ^ 2) z) hsum
  rw [Real.log_mul hm.ne' (Real.exp_pos _).ne', Real.log_exp] at hl
  have ht : Real.log (chordApprox_sum p n (m ^ 2) z) ≤
      m + m ^ 2 * (-Real.log (q z)) := by
    linarith [Real.log_le_sub_one_of_pos hm]
  change 1 / m * chordApprox_Q z + Real.log (chordApprox_sum p n (m ^ 2) z) / m ^ 2 ≤
    -Real.log (q z) + (chordApprox_Q z + 1) / m
  calc
    _ ≤ 1 / m * chordApprox_Q z + (m + m ^ 2 * (-Real.log (q z))) / m ^ 2 :=
      add_le_add_right (div_le_div_of_nonneg_right ht hmi.le) _
    _ = _ := by
      field_simp
      ring

private lemma chordApprox_pointwise {q : ℝ × Vec k → ℝ}
    (h : LineData q) {p : ℕ → chordApprox_Aff k}
    (hp : ∀ i, p i ∈ chordApprox_bounds q)
    (hd : ∀ z, ContinuousAt q z → ∀ a, q z < a →
      ∃ i, Real.exp (-chordApprox_val (p i) z) < a)
    {z : ℝ × Vec k} (hz : ContinuousAt q z) :
    Tendsto (fun n => expPot (chordApprox_V p n) z) atTop (𝓝 (q z)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    by_cases hq : 0 < q z
    · have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
        apply tendsto_atTop.2
        intro a
        obtain ⟨m, hm⟩ := exists_nat_gt a
        filter_upwards [eventually_ge_atTop m] with n hn
        have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have he : Tendsto
          (fun n : ℕ => (chordApprox_Q z + 1) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ht
      have hl : Tendsto (fun n : ℕ =>
          Real.exp (Real.log (q z) - (chordApprox_Q z + 1) / ((n : ℝ) + 1)))
          atTop (𝓝 (q z)) := by
        simpa only [sub_zero, Real.exp_log hq] using
          ((tendsto_const_nhds (x := Real.log (q z))).sub he).rexp
      filter_upwards [hl.eventually (lt_mem_nhds ha)] with n hn
      apply hn.trans_le
      apply Real.exp_le_exp.mpr
      linarith [chordApprox_V_upper hp n hq]
    · have ha' : a < 0 := ha.trans_le (not_lt.mp hq)
      exact Eventually.of_forall fun n => ha'.trans (Real.exp_pos _)
  · intro a ha
    obtain ⟨i, hi⟩ := hd z hz a ha
    filter_upwards [eventually_ge_atTop i] with n hn
    exact lt_of_le_of_lt
      (Real.exp_le_exp.mpr (neg_le_neg (chordApprox_V_lower p hn z))) hi

private lemma chordApprox_envelope_of_rpow (A b : ℝ) (hb : 0 < b)
    {t : ℝ} (hi : Integrable (fun y : Vec k => (1 + ‖y‖ ^ 2) ^ t)) :
    Integrable (fun y : Vec k =>
      (1 + ‖y‖) ^ 2 * Real.exp (A - b * ‖y‖)) := by
  let d := 2 + 2 * |t|
  have hd : 0 < d := by unfold d; positivity
  let c := b / d
  have hc : 0 < c := div_pos hb hd
  have hdc : d * c = b := by
    unfold c
    field_simp
  let M := A + d * (c - 1 - Real.log c)
  refine (hi.const_mul (Real.exp M)).mono' (by fun_prop) ?_
  refine Eventually.of_forall fun y => ?_
  let u := ‖y‖
  have hu : 0 ≤ u := norm_nonneg _
  have hu₁ : 0 < 1 + u := by positivity
  have hu₂ : 0 < 1 + u ^ 2 := by positivity
  have hlog : Real.log (1 + u ^ 2) ≤ 2 * Real.log (1 + u) := by
    have he := Real.log_le_log hu₂
      (show 1 + u ^ 2 ≤ (1 + u) ^ 2 by nlinarith)
    rw [Real.log_pow] at he
    norm_num at he
    exact he
  have hlog' : Real.log (1 + u) ≤ c * (1 + u) - 1 - Real.log c := by
    have he := Real.log_le_sub_one_of_pos (mul_pos hc hu₁)
    rw [Real.log_mul hc.ne' hu₁.ne'] at he
    linarith only [he]
  have hmul : -t * Real.log (1 + u ^ 2) ≤ |t| * (2 * Real.log (1 + u)) :=
    mul_le_mul (neg_le_abs _) hlog
      (Real.log_nonneg (by nlinarith [sq_nonneg u])) (abs_nonneg _)
  have he : d * Real.log (1 + u) ≤ d * (c - 1 - Real.log c) + b * u := by
    calc
      _ ≤ d * (c * (1 + u) - 1 - Real.log c) :=
        mul_le_mul_of_nonneg_left hlog' hd.le
      _ = d * (c - 1 - Real.log c) + d * c * u := by ring
      _ = _ := by rw [hdc]
  have hval : 2 * Real.log (1 + u) + (A - b * u) ≤
      M + Real.log (1 + u ^ 2) * t := by
    unfold M d
    unfold d at he
    linarith only [he, hmul]
  change ‖(1 + u) ^ 2 * Real.exp (A - b * u)‖ ≤
    Real.exp M * (1 + u ^ 2) ^ t
  rw [Real.norm_eq_abs, abs_of_pos (by positivity),
    Real.rpow_def_of_pos hu₂, ← Real.exp_add]
  calc
    _ = Real.exp (2 * Real.log (1 + u) + (A - b * u)) := by
      rw [Real.exp_add, two_mul, Real.exp_add, Real.exp_log hu₁, sq]
    _ ≤ _ := Real.exp_le_exp.mpr hval

open Real in
theorem chordApprox_integrable_envelope (A b : ℝ) (hb : 0 < b) :
    Integrable (fun y : Vec k =>
      (1 + ‖y‖) ^ 2 * Real.exp (A - b * ‖y‖)) := by
  apply chordApprox_envelope_of_rpow A b hb
  apply integrable_rpow_neg_one_add_norm_sq
    (r := (Module.finrank ℝ (Vec k) : ℝ) + 1)
  linarith

private lemma chordApprox_dominating {p : ℕ → chordApprox_Aff k}
    {A b : ℝ} (hb : 0 < b)
    (hd : ∀ L : (ℝ × Vec k) →L[ℝ] ℝ, (∀ z, L z ≤ b * ‖z‖) →
      ∃ i, ∀ z, L z - b / 2 * ‖z‖ - (A + 1) ≤ chordApprox_val (p i) z)
    (s : ℝ) :
    ∃ G : Vec k → ℝ, Integrable G ∧
      ∀ᶠ n in atTop, ∀ y : Vec k,
        (1 + ‖y‖) ^ 2 * expPot (chordApprox_V p n) (s, y) ≤ G y := by
  have hev (L : (ℝ × Vec k) →L[ℝ] ℝ) (hL : ∀ z, L z ≤ b * ‖z‖) :
      ∀ᶠ n in atTop, ∀ z,
        L z - b / 2 * ‖z‖ - (A + 1) ≤ chordApprox_V p n z := by
    obtain ⟨i, hi⟩ := hd L hL
    filter_upwards [eventually_ge_atTop i] with n hn
    exact fun z => (hi z).trans (chordApprox_V_lower p hn z)
  let P : Fin k → ((ℝ × Vec k) →L[ℝ] ℝ) := fun j =>
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ ℝ (Vec k))
  have hP (j : Fin k) (z : ℝ × Vec k) : |P j z| ≤ ‖z‖ := by
    change |z.2 j| ≤ ‖z‖
    rw [Prod.norm_def]
    exact le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm z.2 j)
      (le_max_right _ _)
  have hplus (j : Fin k) :
      ∀ᶠ n in atTop, ∀ z,
        b * z.2 j - b / 2 * ‖z‖ - (A + 1) ≤ chordApprox_V p n z := by
    apply hev (b • P j)
    intro z
    change b * P j z ≤ _
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hP j z)) hb.le
  have hminus (j : Fin k) :
      ∀ᶠ n in atTop, ∀ z,
        -b * z.2 j - b / 2 * ‖z‖ - (A + 1) ≤ chordApprox_V p n z := by
    apply hev ((-b) • P j)
    intro z
    change -b * P j z ≤ _
    rw [neg_mul, ← mul_neg]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hP j z)) hb.le
  have hzero := hev 0 (fun z => by
    simpa using mul_nonneg hb.le (norm_nonneg z))
  let B := A + 1 + b / 2 * |s|
  refine ⟨fun y => (1 + ‖y‖) ^ 2 * Real.exp (B - b / 2 * ‖y‖),
    chordApprox_integrable_envelope B (b / 2) (by positivity), ?_⟩
  filter_upwards [hzero, eventually_all.mpr hplus, eventually_all.mpr hminus]
    with n hn₀ hn₁ hn₂
  intro y
  let z : ℝ × Vec k := (s, y)
  let u := (chordApprox_V p n z + b / 2 * ‖z‖ + (A + 1)) / b
  have hu : 0 ≤ u := by
    have he := hn₀ z
    change 0 - b / 2 * ‖z‖ - (A + 1) ≤ chordApprox_V p n z at he
    apply div_nonneg _ hb.le
    linarith
  have hy : ‖y‖ ≤ u := by
    apply (pi_norm_le_iff_of_nonneg hu).2
    intro j
    rw [Real.norm_eq_abs, abs_le]
    have h₁ := hn₁ j z
    have h₂ := hn₂ j z
    change b * y j - b / 2 * ‖z‖ - (A + 1) ≤ chordApprox_V p n z at h₁
    change -b * y j - b / 2 * ‖z‖ - (A + 1) ≤ chordApprox_V p n z at h₂
    constructor
    · rw [neg_le]
      apply (le_div_iff₀ hb).2
      linarith
    · apply (le_div_iff₀ hb).2
      linarith
  have hy' := (le_div_iff₀ hb).mp hy
  have hz : ‖z‖ ≤ |s| + ‖y‖ := by
    rw [Prod.norm_def]
    change max ‖s‖ ‖y‖ ≤ _
    rw [Real.norm_eq_abs]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply Real.exp_le_exp.mpr
  change -chordApprox_V p n z ≤ B - b / 2 * ‖y‖
  unfold B
  nlinarith [mul_le_mul_of_nonneg_left hz hb.le]

private lemma chordApprox_integral_limit
    {f : ℕ → Vec k → ℝ} {g G : Vec k → ℝ}
    (hf : ∀ n, Continuous (f n))
    (hn : ∀ n y, 0 ≤ f n y)
    (hg : ∀ᵐ y, Tendsto (fun n => f n y) atTop (𝓝 (g y)))
    (hG : Integrable G)
    (hb : ∀ᶠ n in atTop, ∀ y, (1 + ‖y‖) ^ 2 * f n y ≤ G y)
    {u : ℕ → Vec k → ℝ} {v : Vec k → ℝ}
    (hu : ∀ n, Continuous (u n))
    (hv : ∀ y, Tendsto (fun n => u n y) atTop (𝓝 (v y)))
    {C : ℝ} (hC : 0 ≤ C)
    (hub : ∀ᶠ n in atTop, ∀ y, |u n y| ≤ C * (1 + ‖y‖) ^ 2) :
    Tendsto (fun n => ∫ y, u n y * f n y) atTop (𝓝 (∫ y, v y * g y)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun y => C * G y)
  · exact Eventually.of_forall fun n => ((hu n).mul (hf n)).aestronglyMeasurable
  · filter_upwards [hb, hub] with n hbn hun
    apply Eventually.of_forall
    intro y
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hn n y)]
    calc
      _ ≤ C * (1 + ‖y‖) ^ 2 * f n y :=
        mul_le_mul_of_nonneg_right (hun y) (hn n y)
      _ = C * ((1 + ‖y‖) ^ 2 * f n y) := by ring
      _ ≤ C * G y := mul_le_mul_of_nonneg_left (hbn y) hC
  · exact hG.const_mul C
  · filter_upwards [hg] with y hy
    exact (hv y).mul hy

private lemma chordApprox_moment_limits
    {q : ℝ × Vec k → ℝ} {s : ℝ} (hs : 0 < lineMass q s)
    {V : ℕ → ℝ × Vec k → ℝ}
    (hV : ∀ n, ∃ α β : ℝ, SmoothPotential (V n) α β)
    (hlim : ∀ᵐ y : Vec k,
      Tendsto (fun n => expPot (V n) (s, y)) atTop (𝓝 (q (s, y))))
    {G : Vec k → ℝ} (hG : Integrable G)
    (hb : ∀ᶠ n in atTop, ∀ y,
      (1 + ‖y‖) ^ 2 * expPot (V n) (s, y) ≤ G y) :
    Tendsto (fun n => lineMass (expPot (V n)) s) atTop (𝓝 (lineMass q s)) ∧
    Tendsto (fun n => mean (lineFiber (expPot (V n)) s)) atTop
      (𝓝 (mean (lineFiber q s))) ∧
    Tendsto (fun n => cov (lineFiber (expPot (V n)) s)) atTop
      (𝓝 (cov (lineFiber q s))) := by
  let f : ℕ → Vec k → ℝ := fun n y => expPot (V n) (s, y)
  let g : Vec k → ℝ := fun y => q (s, y)
  have hf (n : ℕ) : Continuous (f n) := by
    obtain ⟨α, β, hpot⟩ := hV n
    have hc := hpot.smooth.continuous
    unfold f expPot
    fun_prop
  have hn (n : ℕ) (y : Vec k) : 0 ≤ f n y := (Real.exp_pos _).le
  have hgl : ∀ᵐ y, Tendsto (fun n => f n y) atTop (𝓝 (g y)) := hlim
  have hbf : ∀ᶠ n in atTop, ∀ y, (1 + ‖y‖) ^ 2 * f n y ≤ G y := hb
  have hm : Tendsto (fun n => lineMass (expPot (V n)) s) atTop
      (𝓝 (lineMass q s)) := by
    have ht := chordApprox_integral_limit hf hn hgl hG hbf
      (u := fun _ _ => 1) (v := fun _ => 1)
      (fun _ => continuous_const) (fun _ => tendsto_const_nhds)
      (C := 1) zero_le_one (Eventually.of_forall fun n y => by
        rw [abs_one, one_mul]
        nlinarith [norm_nonneg y])
    simpa only [one_mul, f, g, lineMass] using ht
  have hcoord (y : Vec k) (i : Fin k) : |y i| ≤ ‖y‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm y i
  have hmean (i : Fin k) :
      Tendsto (fun n => mean (lineFiber (expPot (V n)) s) i)
        atTop (𝓝 (mean (lineFiber q s) i)) := by
    have ht := chordApprox_integral_limit hf hn hgl hG hbf
      (u := fun _ y => y i) (v := fun y => y i)
      (fun _ => by fun_prop) (fun _ => tendsto_const_nhds)
      (C := 1) zero_le_one (Eventually.of_forall fun n y => by
        rw [one_mul]
        nlinarith [hcoord y i, norm_nonneg y, sq_nonneg ‖y‖])
    have hd := ht.div hm hs.ne'
    change Tendsto (fun n => (∫ y, y i * f n y) /
      lineMass (expPot (V n)) s) atTop
      (𝓝 ((∫ y, y i * g y) / lineMass q s)) at hd
    simpa only [mean, lineFiber, f, g, div_eq_mul_inv, ← mul_assoc,
      integral_mul_const] using hd
  refine ⟨hm, tendsto_pi_nhds.mpr hmean, ?_⟩
  let m : ℕ → Vec k := fun n => mean (lineFiber (expPot (V n)) s)
  let m₀ := mean (lineFiber q s)
  have hbound (i : Fin k) :
      ∀ᶠ n in atTop, |m n i| ≤ |m₀ i| + 1 := by
    have ht : Tendsto (fun n => |m n i|) atTop (𝓝 |m₀ i|) := (hmean i).abs
    exact (ht.eventually (gt_mem_nhds (by linarith : |m₀ i| < |m₀ i| + 1))).mono
      fun _ hi => hi.le
  have hcov (i j : Fin k) :
      Tendsto (fun n => cov (lineFiber (expPot (V n)) s) i j) atTop
        (𝓝 (cov (lineFiber q s) i j)) := by
    let u : ℕ → Vec k → ℝ :=
      fun n y => (y i - m n i) * (y j - m n j)
    let v : Vec k → ℝ := fun y => (y i - m₀ i) * (y j - m₀ j)
    let C : ℝ := |m₀ i| + |m₀ j| + 1
    have hC : 1 ≤ C := by
      unfold C
      linarith [abs_nonneg (m₀ i), abs_nonneg (m₀ j)]
    have hu (n : ℕ) : Continuous (u n) := by
      unfold u
      fun_prop
    have hv (y : Vec k) : Tendsto (fun n => u n y) atTop (𝓝 (v y)) :=
      (tendsto_const_nhds.sub (hmean i)).mul (tendsto_const_nhds.sub (hmean j))
    have hub : ∀ᶠ n in atTop, ∀ y, |u n y| ≤ C ^ 2 * (1 + ‖y‖) ^ 2 := by
      filter_upwards [hbound i, hbound j] with n hi hj
      intro y
      have h₁ : |y i - m n i| ≤ C * (1 + ‖y‖) := by
        apply (abs_sub _ _).trans
        have hmi : |m n i| ≤ C := by
          unfold C
          linarith [abs_nonneg (m₀ j)]
        nlinarith [hcoord y i, mul_le_mul_of_nonneg_right hC (norm_nonneg y)]
      have h₂ : |y j - m n j| ≤ C * (1 + ‖y‖) := by
        apply (abs_sub _ _).trans
        have hmj : |m n j| ≤ C := by
          unfold C
          linarith [abs_nonneg (m₀ i)]
        nlinarith [hcoord y j, mul_le_mul_of_nonneg_right hC (norm_nonneg y)]
      unfold u
      rw [abs_mul, ← mul_pow, sq]
      exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)
    have ht := chordApprox_integral_limit hf hn hgl hG hbf hu hv (sq_nonneg C) hub
    have hd := ht.div hm hs.ne'
    change Tendsto (fun n => (∫ y, u n y * f n y) /
      lineMass (expPot (V n)) s) atTop
      (𝓝 ((∫ y, v y * g y) / lineMass q s)) at hd
    change Tendsto (fun n => ∫ y, u n y * lineFiber (expPot (V n)) s y)
      atTop (𝓝 (∫ y, v y * lineFiber q s y))
    simpa only [lineFiber, f, g, div_eq_mul_inv, ← mul_assoc,
      integral_mul_const] using hd
  apply tendsto_pi_nhds.mpr
  intro i
  exact tendsto_pi_nhds.mpr (hcov i)

/-- Smooth approximation of the sections of a log-concave function over a segment. -/
theorem exists_smooth_approx {k : ℕ} {q : ℝ × Vec k → ℝ} (h : LineData q) :
    ∃ (V : ℕ → ℝ × Vec k → ℝ), (∀ n, ∃ α β : ℝ, SmoothPotential (V n) α β) ∧
      ∀ s ∈ Icc (-1 : ℝ) 2,
        Tendsto (fun n => lineMass (expPot (V n)) s) atTop (𝓝 (lineMass q s)) ∧
        Tendsto (fun n => mean (lineFiber (expPot (V n)) s)) atTop (𝓝 (mean (lineFiber q s))) ∧
        Tendsto (fun n => cov (lineFiber (expPot (V n)) s)) atTop (𝓝 (cov (lineFiber q s))) := by
  obtain ⟨A, b, hb, hbound⟩ := chordApprox_exponential_bound h
  obtain ⟨p, hp, hd, htail⟩ := chordApprox_dense_bounds h hb hbound
  refine ⟨chordApprox_V p, chordApprox_V_smooth p, ?_⟩
  intro s hs
  obtain ⟨G, hG, hdom⟩ := chordApprox_dominating hb htail s
  have hlim : ∀ᵐ y : Vec k,
      Tendsto (fun n => expPot (chordApprox_V p n) (s, y)) atTop (𝓝 (q (s, y))) := by
    filter_upwards [chordApprox_ae_continuous h hs] with y hy
    exact chordApprox_pointwise h hp hd hy
  exact chordApprox_moment_limits (chordApprox_mass_pos h hs)
    (chordApprox_V_smooth p) hlim hG hdom

end CubeMarginal
