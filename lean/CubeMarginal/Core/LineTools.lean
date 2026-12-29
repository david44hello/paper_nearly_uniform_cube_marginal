-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.SmoothMass
public import CubeMarginal.Core.CompareTools
public import CubeMarginal.Core.DensityTools
public import CubeMarginal.Core.ChordApprox
public import CubeMarginal.Core.SmoothCoupling
public import CubeMarginal.Core.PerturbDefs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal

namespace CubeMarginal

/-! # Tools for a smooth potential over a line -/

open LogConcaveEntropy278 (Law)
open LogConcaveEntropy278.Affine (FiniteSecondMoments)

variable {k : ℕ} {V : ℝ × Vec k → ℝ} {α β : ℝ}

theorem lineLog_concave (h : SmoothPotential V α β) : ConcaveOn ℝ univ (lineLog (expPot V)) := by
  obtain ⟨h1, h2, -⟩ := lineLog_smooth h
  have hd : Differentiable ℝ (lineLog (expPot V)) := h1.differentiable (by norm_num)
  have h3 : ContDiff ℝ 1 (deriv (lineLog (expPot V))) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (by rw [one_add_one_eq_two]; exact h1)).2.2
  refine concaveOn_univ_of_deriv2_nonpos hd (h3.differentiable (by norm_num)) fun s => ?_
  have := h2 s
  unfold curvature at this
  simpa using this

/-- The signs of the two numbers of a chord, and their order. -/
theorem line_gamma_tau (h : SmoothPotential V α β) :
    0 ≤ lineGamma (expPot V) ∧ 0 ≤ lineTau (expPot V) ∧
      4 * lineGamma (expPot V) ≤ lineTau (expPot V) := by
  have hc := lineLog_concave h
  have key (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
      (1 - t) * lineLog (expPot V) a + t * lineLog (expPot V) b ≤
        lineLog (expPot V) ((1 - t) * a + t * b) := by
    have := hc.2 (mem_univ a) (mem_univ b) (sub_nonneg.mpr h1) h0 (by ring)
    simpa only [smul_eq_mul] using this
  have a1 := key 0 1 (1 / 2) (by norm_num) (by norm_num)
  have a2 := key (-1) 2 (1 / 3) (by norm_num) (by norm_num)
  have a3 := key (-1) 2 (2 / 3) (by norm_num) (by norm_num)
  have a4 := key (-1) (1 / 2) (2 / 3) (by norm_num) (by norm_num)
  have a5 := key 2 (1 / 2) (2 / 3) (by norm_num) (by norm_num)
  rw [show (1 - 1 / 2 : ℝ) * 0 + 1 / 2 * 1 = 1 / 2 by norm_num] at a1
  rw [show (1 - 1 / 3 : ℝ) * -1 + 1 / 3 * 2 = 0 by norm_num] at a2
  rw [show (1 - 2 / 3 : ℝ) * -1 + 2 / 3 * 2 = 1 by norm_num] at a3
  rw [show (1 - 2 / 3 : ℝ) * -1 + 2 / 3 * (1 / 2) = 0 by norm_num] at a4
  rw [show (1 - 2 / 3 : ℝ) * 2 + 2 / 3 * (1 / 2) = 1 by norm_num] at a5
  unfold lineGamma lineTau
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A smooth weight over a bounded piece of the line. -/
private def cutLine (V : ℝ × Vec k → ℝ) (z : ℝ × Vec k) : ℝ :=
  (Ioo (-2 : ℝ) 3).indicator (fun s => expPot V (s, z.2)) z.1

private theorem cutLine_eq {s : ℝ} (hs : s ∈ Ioo (-2 : ℝ) 3) (y : Vec k) :
    cutLine V (s, y) = expPot V (s, y) := indicator_of_mem hs _

private theorem cutLine_mass {s : ℝ} (hs : s ∈ Ioo (-2 : ℝ) 3) :
    lineMass (cutLine V) s = lineMass (expPot V) s :=
  integral_congr_ae (Eventually.of_forall fun y => cutLine_eq hs y)

private theorem cutLine_data (h : SmoothPotential V α β) : LineData (cutLine V) := by
  obtain ⟨h1, -, hpos⟩ := lineLog_smooth h
  have hV : Continuous (expPot V) := h.smooth.continuous.neg.rexp
  have hmeas : Measurable (cutLine V) := by
    have h2 : cutLine V = (Prod.fst ⁻¹' Ioo (-2 : ℝ) 3).indicator (expPot V) := by
      funext z; simp only [cutLine, indicator, mem_preimage]
    rw [h2]
    exact hV.measurable.indicator (measurable_fst measurableSet_Ioo)
  have hn (z : ℝ × Vec k) : 0 ≤ cutLine V z := indicator_nonneg (fun s _ => (Real.exp_pos _).le) _
  have hout {s : ℝ} (hs : s ∉ Ioo (-2 : ℝ) 3) (y : Vec k) : cutLine V (s, y) = 0 :=
    indicator_of_notMem hs _
  refine ⟨hn, hmeas, ?_, ?_, 1, one_pos, fun s hs => ?_⟩
  · rintro ⟨s, y⟩ ⟨s', y'⟩ t h0 h1
    by_cases hs : s ∈ Ioo (-2 : ℝ) 3
    · by_cases hs' : s' ∈ Ioo (-2 : ℝ) 3
      · have hs'' : (1 - t) * s + t * s' ∈ Ioo (-2 : ℝ) 3 :=
          (convex_Ioo _ _) hs hs' (by linarith) h0.le (by ring)
        have he : (1 - t) • (s, y) + t • (s', y') =
            ((1 - t) * s + t * s', (1 - t) • y + t • y') := rfl
        rw [cutLine_eq hs, cutLine_eq hs', he, cutLine_eq hs'', ← he]
        have hc := (smoothCoupling_line_convex h (s, y) ((s', y') - (s, y))).2 (mem_univ 0)
          (mem_univ 1) (sub_nonneg.mpr h1.le) h0.le (by ring)
        have e1 : (s, y) + t • ((s', y') - (s, y)) = (1 - t) • (s, y) + t • (s', y') := by
          rw [smul_sub, sub_smul, one_smul]; abel
        simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, add_zero, one_smul,
          add_sub_cancel, e1] at hc
        simp only [expPot]
        rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      · rw [hout hs', Real.zero_rpow h0.ne', mul_zero]; exact hn _
    · rw [hout hs, Real.zero_rpow (by linarith : (1 - t) ≠ 0), zero_mul]; exact hn _
  · have hcm : Continuous (lineMass (expPot V)) := by
      have : lineMass (expPot V) = fun s => Real.exp (lineLog (expPot V) s) := by
        funext s; rw [lineLog, Real.exp_log (hpos s)]
      rw [this]; exact h1.continuous.rexp
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 3)).exists_bound_of_continuousOn
      hcm.continuousOn
    rw [Measure.volume_eq_prod, integrable_prod_iff hmeas.aestronglyMeasurable]
    have hsec (s : ℝ) : Integrable fun y => cutLine V (s, y) := by
      by_cases hs : s ∈ Ioo (-2 : ℝ) 3
      · refine Integrable.of_integral_ne_zero ?_
        have := hpos s
        rw [← cutLine_mass hs] at this
        exact this.ne'
      · simp only [hout hs]; exact integrable_zero _ _ _
    refine ⟨Eventually.of_forall hsec, ?_⟩
    have hb : ∀ s, ‖∫ y, ‖cutLine V (s, y)‖‖ ≤ (Ioo (-2 : ℝ) 3).indicator (fun _ => M) s := by
      intro s
      simp only [Real.norm_of_nonneg (hn _)]
      rw [Real.norm_of_nonneg (integral_nonneg fun y => hn _)]
      by_cases hs : s ∈ Ioo (-2 : ℝ) 3
      · rw [indicator_of_mem hs]
        exact ((cutLine_mass (V := V) hs).le.trans (le_abs_self _)).trans
          (hM s (Ioo_subset_Icc_self hs))
      · simp only [hout hs, integral_zero, indicator_of_notMem hs, le_refl]
    exact ((integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp))).mono'
      hmeas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable (Eventually.of_forall hb)
  · have hs' : s ∈ Ioo (-2 : ℝ) 3 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [cutLine_mass hs']; exact hpos s

/-- The sections of a smooth weight. -/
theorem smooth_section (h : SmoothPotential V α β) {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 2) :
    FiberDensity (lineFiber (expPot V) s) ∧ Law volume (lineFiber (expPot V) s) ∧
      FiniteSecondMoments (lineFiber (expPot V) s) ∧
        (cov (lineFiber (expPot V) s)).PosDef := by
  have hs' : s ∈ Ioo (-2 : ℝ) 3 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have he : lineFiber (cutLine V) s = lineFiber (expPot V) s := by
    funext y; rw [lineFiber, lineFiber, cutLine_mass hs', cutLine_eq hs']
  have := line_section (cutLine_data h) hs
  rwa [he] at this

theorem continuous_frobSq : Continuous (frobSq (k := k)) := by
  unfold frobSq
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_id.matrix_elem i j).pow 2

end CubeMarginal
