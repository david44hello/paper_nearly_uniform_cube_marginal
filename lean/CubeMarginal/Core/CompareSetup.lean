-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Chord
public import CubeMarginal.Core.CompareDefs
public import CubeMarginal.Core.ChordApprox
public import CubeMarginal.Core.ChordBoundsSmooth
public import CubeMarginal.Core.ChordBoundsLimit
public import CubeMarginal.Core.Kernel
public import CubeMarginal.Core.Normalize
public import CubeMarginal.Core.FiberMarginal
public import CubeMarginal.Core.FiberLaw
public import CubeMarginal.Core.FiberContinuity
public import CubeMarginal.Core.SetupTools

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CubeMarginal

variable {d k : ℕ} {P : Vec d × Vec k → ℝ} {r : ℝ}

/-- The point with parameter `s` on the line through `a` and `b`. -/
private def pt (a b : Vec d) (s : ℝ) : Vec d := a + s • (b - a)

private theorem pt_zero (a b : Vec d) : pt a b 0 = a := by simp [pt]
private theorem pt_one (a b : Vec d) : pt a b 1 = b := by simp [pt]
private theorem pt_half (a b : Vec d) : pt a b (1 / 2) = mid (a, b) := by
  ext i; simp only [pt, mid, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

private theorem pt_convex (a b : Vec d) (s s' t : ℝ) :
    (1 - t) • pt a b s + t • pt a b s' = pt a b ((1 - t) * s + t * s') := by
  ext i; simp only [pt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

private theorem pt_mem {a b : Vec d} (h : ∀ s ∈ Icc (-2 : ℝ) 2, a + s • (b - a) ∈ openCube d)
    {η : ℝ} (hη : η ≤ 1) (hr : 2 * η ≤ r - 1) (hη0 : 0 < η) {s : ℝ}
    (hs : s ∈ Icc (-1 - η) (2 + η)) : pt a b s ∈ box d r := by
  intro i
  rcases le_total s 2 with h2 | h2
  · exact (h s ⟨by linarith [hs.1], h2⟩ i).trans (by linarith)
  · have e0 := abs_lt.mp (h 0 (by constructor <;> norm_num) i)
    have e1 := abs_lt.mp (h 1 (by constructor <;> norm_num) i)
    have e2 := abs_lt.mp (h 2 (by constructor <;> norm_num) i)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, zero_mul, add_zero,
      one_mul] at e0 e1 e2
    simp only [pt, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    have hs2 := hs.2
    rw [abs_lt]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h2) (by linarith : 0 ≤ 2 - (b i - a i)),
      mul_nonneg (sub_nonneg.mpr h2) (by linarith : 0 ≤ 2 + (b i - a i))]

/-- The law over a piece of a line. -/
private def lineOf (P : Vec d × Vec k → ℝ) (a b : Vec d) (η : ℝ) (z : ℝ × Vec k) : ℝ :=
  (Ioo (-1 - η) (2 + η)).indicator (fun s => P (pt a b s, z.2)) z.1

private theorem lineOf_eq {a b : Vec d} {η s : ℝ} (hs : s ∈ Ioo (-1 - η) (2 + η)) (y : Vec k) :
    lineOf P a b η (s, y) = P (pt a b s, y) := indicator_of_mem hs _

private theorem lineOf_mass {a b : Vec d} {η s : ℝ} (hs : s ∈ Ioo (-1 - η) (2 + η)) :
    lineMass (lineOf P a b η) s = marginal P (pt a b s) :=
  integral_congr_ae (Filter.Eventually.of_forall fun y => lineOf_eq hs y)

private theorem lineOf_fiber {a b : Vec d} {η s : ℝ} (hs : s ∈ Ioo (-1 - η) (2 + η)) :
    lineFiber (lineOf P a b η) s = fiber P (pt a b s) := by
  funext y; rw [lineFiber, lineOf_mass hs, lineOf_eq hs, fiber]

private theorem marginal_bound (h : Regular P r) : ∃ M : ℝ, ∀ x ∈ box d r, marginal P x ≤ M := by
  refine ⟨marginal P 0, fun x hx => ?_⟩
  have h0 : (0 : Vec d) ∈ box d r := fun i => by simpa using zero_lt_one.trans h.one_lt
  have hneg : -x ∈ box d r := fun i => by simpa only [Pi.neg_apply, abs_neg] using hx i
  have hmid := h.logRatio_concave.2 hx hneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hzero : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • -x = 0 := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]
    ring
  rw [hzero, h.symmetries.1 x] at hmid
  simp only [smul_eq_mul, logRatio] at hmid
  have hl : Real.log (relDensity P x) ≤ Real.log (relDensity P 0) := by linarith
  have hpos (z : Vec d) (hz : z ∈ box d r) : 0 < relDensity P z :=
    mul_pos (by positivity) (h.positive z hz)
  have := (Real.log_le_log_iff (hpos x hx) (hpos 0 h0)).mp hl
  exact le_of_mul_le_mul_left this (by positivity : (0 : ℝ) < 2 ^ d)

private theorem lineOf_data (h : Regular P r) {a b : Vec d}
    (hab : ∀ s ∈ Icc (-2 : ℝ) 2, a + s • (b - a) ∈ openCube d)
    {η : ℝ} (hη : η ≤ 1) (hr : 2 * η ≤ r - 1) (hη0 : 0 < η) : LineData (lineOf P a b η) := by
  have hbox {s : ℝ} (hs : s ∈ Ioo (-1 - η) (2 + η)) : pt a b s ∈ box d r :=
    pt_mem hab hη hr hη0 (Ioo_subset_Icc_self hs)
  have hcont : Continuous (pt a b) := by unfold pt; fun_prop
  have hmeas : Measurable (lineOf P a b η) := by
    have h1 : Measurable fun z : ℝ × Vec k => P (pt a b z.1, z.2) :=
      h.measurable.comp ((hcont.measurable.comp measurable_fst).prodMk measurable_snd)
    have h2 : lineOf P a b η = (Prod.fst ⁻¹' Ioo (-1 - η) (2 + η)).indicator
        fun z : ℝ × Vec k => P (pt a b z.1, z.2) := by
      funext z; simp only [lineOf, indicator, mem_preimage]
    rw [h2]
    exact h1.indicator (measurable_fst measurableSet_Ioo)
  have hn (z : ℝ × Vec k) : 0 ≤ lineOf P a b η z := indicator_nonneg (fun s _ => h.nonneg _) _
  have hout {s : ℝ} (hs : s ∉ Ioo (-1 - η) (2 + η)) (y : Vec k) : lineOf P a b η (s, y) = 0 :=
    indicator_of_notMem hs _
  refine ⟨hn, hmeas, ?_, ?_, η, hη0, fun s hs => ?_⟩
  · rintro ⟨s, y⟩ ⟨s', y'⟩ t h0 h1
    by_cases hs : s ∈ Ioo (-1 - η) (2 + η)
    · by_cases hs' : s' ∈ Ioo (-1 - η) (2 + η)
      · have hs'' : (1 - t) * s + t * s' ∈ Ioo (-1 - η) (2 + η) :=
          (convex_Ioo _ _) hs hs' (by linarith) h0.le (by ring)
        have := h.logConcave (pt a b s, y) (pt a b s', y') t h0 h1
        rw [lineOf_eq hs, lineOf_eq hs']
        have he : (1 - t) • (s, y) + t • (s', y') =
            ((1 - t) * s + t * s', (1 - t) • y + t • y') := rfl
        rw [he, lineOf_eq hs'', ← pt_convex]
        exact this
      · rw [hout hs', Real.zero_rpow h0.ne', mul_zero]; exact hn _
    · rw [hout hs, Real.zero_rpow (by linarith : (1 - t) ≠ 0), zero_mul]; exact hn _
  · obtain ⟨M, hM⟩ := marginal_bound h
    rw [Measure.volume_eq_prod, integrable_prod_iff hmeas.aestronglyMeasurable]
    have hsec (s : ℝ) : Integrable fun y => lineOf P a b η (s, y) := by
      by_cases hs : s ∈ Ioo (-1 - η) (2 + η)
      · refine Integrable.of_integral_ne_zero ?_
        have := h.positive _ (hbox hs)
        rw [← lineOf_mass hs] at this
        exact this.ne'
      · simp only [hout hs]; exact integrable_zero _ _ _
    refine ⟨Filter.Eventually.of_forall hsec, ?_⟩
    have hb : ∀ s, ‖∫ y, ‖lineOf P a b η (s, y)‖‖ ≤
        (Ioo (-1 - η) (2 + η)).indicator (fun _ => M) s := by
      intro s
      simp only [Real.norm_of_nonneg (hn _)]
      rw [Real.norm_of_nonneg (integral_nonneg fun y => hn _)]
      by_cases hs : s ∈ Ioo (-1 - η) (2 + η)
      · rw [indicator_of_mem hs]
        exact (lineOf_mass (P := P) hs).le.trans (hM _ (hbox hs))
      · simp only [hout hs, integral_zero, indicator_of_notMem hs, le_refl]
    exact ((integrable_indicator_iff measurableSet_Ioo).mpr
      (integrableOn_const (by simp))).mono'
      hmeas.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (Filter.Eventually.of_forall hb)
  · rw [lineOf_mass hs]; exact h.positive _ (hbox hs)

private theorem lineOf_log (h : Regular P r) {a b : Vec d} {η s : ℝ}
    (hs : s ∈ Ioo (-1 - η) (2 + η)) (hb : pt a b s ∈ box d r) :
    lineLog (lineOf P a b η) s = logRatio P (pt a b s) +
      ((∫ z, Real.log (relDensity P z) ∂cubeProb d) - Real.log (2 ^ d)) := by
  have hm := h.positive _ hb
  rw [lineLog, lineOf_mass hs, logRatio, relDensity, Real.log_mul (by positivity) hm.ne']
  ring

private theorem chordLaw_mono {p₀ C C' : ℝ} (hC : C ≤ C') {π : Measure (Vec d × Vec d)}
    (h : ChordLaw p₀ C d π) : ChordLaw p₀ C' d π where
  prob := h.prob
  fst := h.fst
  symm := h.symm
  chord := h.chord
  mid_le := h.mid_le
  poincare f hf hb := (h.poincare f hf hb).trans
    (mul_le_mul_of_nonneg_right hC (integral_nonneg fun z => sq_nonneg _))
  affine m f hf hb p hp := (h.affine m f hf hb p hp).trans
    (mul_le_mul_of_nonneg_right hC (integral_nonneg fun z =>
      Real.rpow_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) _))
  defect_le := h.defect_le

/-- The bounds (5.1) and (5.2) along a chord. -/
private theorem setup_bounds {C₂ C₀ ε : ℝ} (hC₂ : 0 < C₂) (hC : 4 * C₂ ≤ C₀) (h : Regular P r)
    (hl : ∀ x ∈ box d r, -ε ≤ logRatio P x)
    (hB : ∀ q : ℝ × Vec k → ℝ, LineData q → ChordBounds C₂ q) (a b : Vec d)
    (hab : ∀ s ∈ Icc (-2 : ℝ) 2, a + s • (b - a) ∈ openCube d) :
    (frobSq (matLog (cov (fiber P a)) - matLog (cov (fiber P b))) ≤
      C₀ * chordCost (logRatio P (mid (a, b)) - (logRatio P a + logRatio P b) / 2)
        (4 * (logRatio P a + ε))) ∧
    (frobSq (matLog (cov (fiber P a)) + matLog (cov (fiber P b)) -
        (2 : ℝ) • matLog (cov (fiber P (mid (a, b))))) ≤
      (C₀ * Real.exp (C₀ * (logRatio P a + ε)) *
        defect (logRatio P (mid (a, b)) - (logRatio P a + logRatio P b) / 2)) ^ 2) ∧
    ∀ R : ℝ, 0 ≤ R → (∀ v, quad (cov (fiber P a)) v ≤ R * sqNorm v) →
      sqNorm (mean (fiber P a) + mean (fiber P b) - (2 : ℝ) • mean (fiber P (mid (a, b)))) ≤
        R * (C₀ * Real.exp (C₀ * (logRatio P a + ε)) *
          defect (logRatio P (mid (a, b)) - (logRatio P a + logRatio P b) / 2)) ^ 2 := by
  have h1r := h.one_lt
  set η : ℝ := min 1 ((r - 1) / 2) with hηdef
  have hη : η ≤ 1 := min_le_left _ _
  have hr : 2 * η ≤ r - 1 := by linarith [min_le_right 1 ((r - 1) / 2)]
  have hη0 : 0 < η := lt_min one_pos (by linarith)
  have hB' := hB _ (lineOf_data h hab hη hr hη0)
  have m0 : (0 : ℝ) ∈ Ioo (-1 - η) (2 + η) := ⟨by linarith, by linarith⟩
  have m1 : (1 : ℝ) ∈ Ioo (-1 - η) (2 + η) := ⟨by linarith, by linarith⟩
  have mh : (1 / 2 : ℝ) ∈ Ioo (-1 - η) (2 + η) := ⟨by linarith, by linarith⟩
  have mn : (-1 : ℝ) ∈ Ioo (-1 - η) (2 + η) := ⟨by linarith, by linarith⟩
  have m2 : (2 : ℝ) ∈ Ioo (-1 - η) (2 + η) := ⟨by linarith, by linarith⟩
  have hbox {s : ℝ} (hs : s ∈ Ioo (-1 - η) (2 + η)) : pt a b s ∈ box d r :=
    pt_mem hab hη hr hη0 (Ioo_subset_Icc_self hs)
  have hconc {s s' : ℝ} (hs : s ∈ Ioo (-1 - η) (2 + η)) (hs' : s' ∈ Ioo (-1 - η) (2 + η)) :
      (logRatio P (pt a b s) + logRatio P (pt a b s')) / 2 ≤
        logRatio P (pt a b ((s + s') / 2)) := by
    have := h.logRatio_concave.2 (hbox hs) (hbox hs') (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 - 1 / 2 : ℝ) + 1 / 2 = 1)
    rw [pt_convex, show (1 - 1 / 2 : ℝ) * s + 1 / 2 * s' = (s + s') / 2 by ring] at this
    simp only [smul_eq_mul] at this
    linarith
  have c1 := hconc m0 m1
  have c2 := hconc mn m1
  have c3 := hconc m0 m2
  norm_num only at c1 c2 c3
  rw [show ((1 : ℝ) / 2) = 1 / 2 from rfl] at c1
  have ln := hl _ (hbox mn)
  have l2 := hl _ (hbox m2)
  have lb := hl _ (hbox m1)
  have hγ : lineGamma (lineOf P a b η) =
      logRatio P (mid (a, b)) - (logRatio P a + logRatio P b) / 2 := by
    rw [lineGamma, lineOf_log h mh (hbox mh), lineOf_log h m0 (hbox m0), lineOf_log h m1 (hbox m1),
      pt_zero, pt_one, pt_half]
    ring
  have hτ : lineTau (lineOf P a b η) = logRatio P a - logRatio P (pt a b (-1)) +
      (logRatio P b - logRatio P (pt a b 2)) := by
    rw [lineTau, lineOf_log h mn (hbox mn), lineOf_log h m0 (hbox m0), lineOf_log h m1 (hbox m1),
      lineOf_log h m2 (hbox m2), pt_zero, pt_one]
    ring
  rw [pt_zero, pt_one] at c1
  rw [pt_one, pt_zero] at c2
  rw [pt_zero, pt_one] at c3
  rw [pt_one] at lb
  rw [pt_half] at c1
  have hγ0 : 0 ≤ lineGamma (lineOf P a b η) := by rw [hγ]; linarith
  have hτ0 : 0 ≤ lineTau (lineOf P a b η) := by rw [hτ]; linarith
  have ht : lineTau (lineOf P a b η) ≤ 4 * (logRatio P a + ε) := by rw [hτ]; linarith
  have ht0 : 0 ≤ logRatio P a + ε := by linarith
  have hd := defect_nonneg hγ0
  have he : C₂ * Real.exp (C₂ * lineTau (lineOf P a b η)) * defect (lineGamma (lineOf P a b η)) ≤
      C₀ * Real.exp (C₀ * (logRatio P a + ε)) * defect (lineGamma (lineOf P a b η)) := by
    have hexp : C₂ * lineTau (lineOf P a b η) ≤ C₀ * (logRatio P a + ε) := by
      nlinarith [mul_le_mul_of_nonneg_left ht hC₂.le, mul_le_mul_of_nonneg_right hC ht0]
    have hCC : C₂ ≤ C₀ := by linarith
    have hC₀ : 0 ≤ C₀ := by linarith
    gcongr
  have hsq := pow_le_pow_left₀ (by positivity) he 2
  obtain ⟨f1, f2, f3⟩ := hB'
  rw [lineOf_fiber m0, lineOf_fiber m1, pt_zero, pt_one] at f1
  rw [lineOf_fiber m0, lineOf_fiber m1, lineOf_fiber mh, pt_zero, pt_one, pt_half] at f2
  rw [lineOf_fiber m0, lineOf_fiber m1, lineOf_fiber mh, pt_zero, pt_one, pt_half] at f3
  rw [← hγ]
  refine ⟨f1.trans ?_, f2.trans hsq, fun R hR hq => (f3 R hR hq).trans
    (mul_le_mul_of_nonneg_left hsq hR)⟩
  exact mul_le_mul (by linarith) (chordCost_mono hγ0 hτ0 ht) (chordCost_nonneg hγ0 hτ0)
    (by linarith)

/-- Any regular law can be put into this form by a linear change of the sections. -/
theorem exists_setup (hSZ : Inputs.SongZhang) : ∃ p₀ C₀ : ℝ,
    ∀ (d k : ℕ) (p : Vec d × Vec k → ℝ) (r ε : ℝ), Regular p r → 0 ≤ ε →
      (∀ x ∈ box d r, -ε ≤ logRatio p x) →
      ∃ (G : Vec k ≃ₗ[ℝ] Vec k) (π : Measure (Vec d × Vec d)),
        Setup p₀ C₀ (fun z => p (z.1, G.symm z.2)) r ε π := by
  obtain ⟨p₀, C₁, h2, h3, hC₁, hK⟩ := exists_chordLaw
  obtain ⟨C₂, hC₂, hB⟩ := chordBounds hSZ
  refine ⟨p₀, C₁ + 4 * C₂, fun d k p r ε hp hε hl => ?_⟩
  obtain ⟨π, hπ⟩ := hK d
  obtain ⟨M, hM, hnorm⟩ := exists_normalization (S := fun x => cov (fiber p x))
    (hp.cov_continuous.mono (cube_subset_box hp.one_lt))
    (fun x hx => (hp.fiber_law (cube_subset_box hp.one_lt hx)).2.2.2.2.2.2)
  have hdet : LinearMap.det (Matrix.toLin' M) ≠ 0 := by rwa [LinearMap.det_toLin']
  let G : Vec k ≃ₗ[ℝ] Vec k := LinearMap.equivOfDetNeZero (Matrix.toLin' M) hdet
  have hG : LogConcaveEntropy278.Affine.mat G = M := by
    have : (G : Vec k →ₗ[ℝ] Vec k) = Matrix.toLin' M := by ext; rfl
    rw [LogConcaveEntropy278.Affine.mat, this, LinearMap.toMatrix'_toLin']
  have hreg : Regular (turn G p) r := hp.turn G
  have hlow : ∀ x ∈ box d r, -ε ≤ logRatio (turn G p) x := fun x hx => by
    rw [logRatio_turn hp G hx]; exact hl x hx
  refine ⟨G, π, ?_⟩
  change Setup p₀ (C₁ + 4 * C₂) (turn G p) r ε π
  exact {
    exponent := ⟨h2, h3⟩
    constant := by positivity
    regular := hreg
    nonneg := hε
    lower := hlow
    normalized := fun i j => by
      rw [← hnorm i j]
      refine integral_congr_ae ((ae_mem_cube d).mono fun x hx => ?_)
      simp only
      rw [cov_turn hp G (cube_subset_box hp.one_lt hx), hG]
    chord := chordLaw_mono (by linarith) hπ
    bounds := fun a b hab => setup_bounds hC₂ (by linarith) hreg hlow (hB k) a b hab }

end CubeMarginal
