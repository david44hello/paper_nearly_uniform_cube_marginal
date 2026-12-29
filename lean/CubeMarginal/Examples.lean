-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AllMain

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CubeMarginal

/-! # A body that meets the hypotheses and is not an equality case -/

/-- A planar hexagon. Its projection is nearly uniform for small `η`, and it is not a product
after a shear. -/
def hexagon (η : ℝ) : Set (Vec 1 × Vec 1) :=
  {z | |z.1 0| ≤ 1 ∧ |z.2 0| ≤ 1 + η * (1 - |z.1 0|)}

/-- Half the length of the section of the hexagon over `x`. -/
private def height (η : ℝ) (x : Vec 1) : ℝ := 1 + η * (1 - |x 0|)

private lemma openCube_one_iff (x : Vec 1) : x ∈ openCube 1 ↔ |x 0| < 1 :=
  ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩

private lemma cube_one_iff (x : Vec 1) : x ∈ cube 1 ↔ |x 0| ≤ 1 :=
  ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩

private lemma norm_one_le {x : Vec 1} {r : ℝ} (h : |x 0| ≤ r) : ‖x‖ ≤ r := by
  refine (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans h)).mpr fun i => ?_
  rw [Subsingleton.elim i 0]
  exact h

private lemma continuous_height (η : ℝ) : Continuous (height η) := by
  unfold height
  fun_prop

private lemma one_le_height {η : ℝ} (h : 0 < η) {x : Vec 1} (hx : x ∈ cube 1) :
    1 ≤ height η x := by
  have h1 := (cube_one_iff x).mp hx
  have h2 := mul_nonneg h.le (sub_nonneg.mpr h1)
  unfold height
  linarith

private lemma one_lt_height {η : ℝ} (h : 0 < η) {x : Vec 1} (hx : x ∈ openCube 1) :
    1 < height η x := by
  have h1 := (openCube_one_iff x).mp hx
  have h2 := mul_pos h (sub_pos.mpr h1)
  unfold height
  linarith

private lemma log_height_le {η : ℝ} (h : 0 < η) {x : Vec 1} (hx : x ∈ cube 1) :
    Real.log (height η x) ≤ η * (1 - |x 0|) := by
  have h1 := Real.log_le_sub_one_of_pos (zero_lt_one.trans_le (one_le_height h hx))
  unfold height at h1 ⊢
  linarith

private lemma fiberSet_hexagon (η : ℝ) {x : Vec 1} (hx : x ∈ cube 1) :
    fiberSet (hexagon η) x = {y | |y 0| ≤ height η x} := by
  ext y
  exact ⟨fun h => h.2, fun h => ⟨(cube_one_iff x).mp hx, h⟩⟩

private lemma volume_fiberSet_hexagon {η : ℝ} (h : 0 < η) {x : Vec 1} (hx : x ∈ cube 1) :
    volume.real (fiberSet (hexagon η) x) = 2 * height η x := by
  have h0 : 0 ≤ height η x := zero_le_one.trans (one_le_height h hx)
  have he : fiberSet (hexagon η) x = LogConcaveEntropy278.verticalCube 1 (height η x) := by
    rw [fiberSet_hexagon η hx]
    ext y
    exact ⟨fun hy i => by rw [Subsingleton.elim i 0]; exact hy, fun hy => hy 0⟩
  rw [he, Measure.real, LogConcaveEntropy278.volume_verticalCube 1 h0,
    ENNReal.toReal_ofReal (by positivity), pow_one, pow_one]

private lemma hexagon_compact {η : ℝ} (h : 0 < η) : IsCompact (hexagon η) := by
  have hcl : IsClosed (hexagon η) := by
    have h1 : IsClosed {z : Vec 1 × Vec 1 | |z.1 0| ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    have h2 : IsClosed {z : Vec 1 × Vec 1 | |z.2 0| ≤ 1 + η * (1 - |z.1 0|)} :=
      isClosed_le (by fun_prop) (by fun_prop)
    exact h1.inter h2
  refine (isCompact_closedBall (0 : Vec 1 × Vec 1) (1 + η)).of_isClosed_subset hcl ?_
  rintro z ⟨hz1, hz2⟩
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  have h3 := mul_nonneg h.le (abs_nonneg (z.1 0))
  exact max_le (norm_one_le (by linarith)) (norm_one_le (by linarith))

private lemma hexagon_convex {η : ℝ} (h : 0 < η) : Convex ℝ (hexagon η) := by
  rintro z ⟨hz1, hz2⟩ w ⟨hw1, hw2⟩ a b ha hb hab
  have key : ∀ s t : ℝ, |a * s + b * t| ≤ a * |s| + b * |t| := fun s t => by
    have h1 := abs_add_le (a * s) (b * t)
    rwa [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb] at h1
  have e1 : (a • z + b • w).1 0 = a * z.1 0 + b * w.1 0 := rfl
  have e2 : (a • z + b • w).2 0 = a * z.2 0 + b * w.2 0 := rfl
  have k1 := key (z.1 0) (w.1 0)
  have k2 := key (z.2 0) (w.2 0)
  have m1 := mul_le_mul_of_nonneg_left hz1 ha
  have m2 := mul_le_mul_of_nonneg_left hw1 hb
  have m3 := mul_le_mul_of_nonneg_left hz2 ha
  have m4 := mul_le_mul_of_nonneg_left hw2 hb
  have m5 := mul_le_mul_of_nonneg_left k1 h.le
  constructor
  · rw [e1]
    linarith
  · rw [e1, e2]
    have e3 : a * (1 + η * (1 - |z.1 0|)) + b * (1 + η * (1 - |w.1 0|)) =
        (a + b) * (1 + η) - η * (a * |z.1 0| + b * |w.1 0|) := by ring
    rw [hab, one_mul] at e3
    linarith

private lemma hexagon_interior {η : ℝ} (h : 0 < η) : (interior (hexagon η)).Nonempty := by
  refine ⟨0, mem_interior.mpr ⟨Metric.ball 0 1, ?_, Metric.isOpen_ball,
    Metric.mem_ball_self one_pos⟩⟩
  intro z hz
  rw [mem_ball_zero_iff] at hz
  have h1 : |z.1 0| ≤ ‖z‖ := (norm_le_pi_norm z.1 0).trans (norm_fst_le z)
  have h2 : |z.2 0| ≤ ‖z‖ := (norm_le_pi_norm z.2 0).trans (norm_snd_le z)
  have h3 : 0 ≤ η * (1 - |z.1 0|) := mul_nonneg h.le (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma convex_openCube_one : Convex ℝ (openCube 1) := by
  intro x hx y hy a b ha hb hab
  rw [openCube_one_iff, abs_lt] at hx hy ⊢
  have e : (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
  rw [e]
  rcases ha.eq_or_lt with rfl | ha
  · have hb1 : b = 1 := by linarith
    subst hb1
    constructor <;> linarith [hy.1, hy.2]
  · constructor
    · nlinarith [mul_pos ha (by linarith [hx.1] : 0 < x 0 + 1),
        mul_nonneg hb (by linarith [hy.1] : 0 ≤ y 0 + 1)]
    · nlinarith [mul_pos ha (by linarith [hx.2] : 0 < 1 - x 0),
        mul_nonneg hb (by linarith [hy.2] : 0 ≤ 1 - y 0)]

private lemma hexagon_bodyData {η : ℝ} (h : 0 < η) : BodyData (hexagon η) 0 where
  body := ⟨hexagon_compact h, hexagon_convex h, hexagon_interior h⟩
  symm := by
    rintro z ⟨h1, h2⟩
    have e1 : (-z).1 0 = -z.1 0 := rfl
    have e2 : (-z).2 0 = -z.2 0 := rfl
    refine ⟨?_, ?_⟩
    · rw [e1, abs_neg]; exact h1
    · rw [e1, e2, abs_neg, abs_neg]; exact h2
  projection := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (cube_one_iff _).mpr hz.1
    · intro hx
      refine ⟨(x, 0), ⟨(cube_one_iff x).mp hx, ?_⟩, rfl⟩
      have h1 := one_le_height h hx
      have e : |(0 : Vec 1) 0| = 0 := by simp
      change |(0 : Vec 1) 0| ≤ height η x
      rw [e]
      linarith
  convex := convexOn_const 0 convex_openCube_one
  even := fun _ _ => rfl
  bounded := ⟨0, fun x _ => by simp⟩

private lemma log_height_integrable {η : ℝ} (h : 0 < η) :
    Integrable (fun x => Real.log (height η x)) (cubeProb 1) :=
  integrable_cube ((continuous_height η).continuousOn.log fun _ hx =>
    (zero_lt_one.trans_le (one_le_height h hx)).ne')

private lemma mean_log_height_pos {η : ℝ} (h : 0 < η) :
    0 < ∫ x, Real.log (height η x) ∂cubeProb 1 := by
  have h0 : 0 ≤ᵐ[cubeProb 1] fun x => Real.log (height η x) := by
    filter_upwards [ae_mem_cube 1] with x hx
    exact Real.log_nonneg (one_le_height h hx)
  refine lt_of_le_of_ne (integral_nonneg_of_ae h0) fun hz => ?_
  have h1 := (integral_eq_zero_iff_of_nonneg_ae h0 (log_height_integrable h)).mp hz.symm
  obtain ⟨x, hx, hx1⟩ := (h1.and (ae_mem_openCube 1)).exists
  exact (Real.log_pos (one_lt_height h hx1)).ne' hx

private lemma mean_log_height_le {η : ℝ} (h : 0 < η) :
    (∫ x, Real.log (height η x) ∂cubeProb 1) ≤ η := by
  have h1 : (∫ x, Real.log (height η x) ∂cubeProb 1) ≤ ∫ _x, η ∂cubeProb 1 := by
    refine integral_mono_ae (log_height_integrable h) (integrable_const _) ?_
    filter_upwards [ae_mem_cube 1] with x hx
    have h2 := log_height_le h hx
    have h3 := mul_nonneg h.le (abs_nonneg (x 0))
    change Real.log (height η x) ≤ η
    linarith
  rwa [integral_const, probReal_univ, one_smul] at h1

/-- The centred logarithm of the base density of the hexagon. -/
private lemma logRatio_hexagon {η : ℝ} (h : 0 < η) {x : Vec 1} (hx : x ∈ openCube 1) :
    logRatio (weighted (hexagon η) 0) x =
      Real.log (height η x) - ∫ z, Real.log (height η z) ∂cubeProb 1 := by
  obtain ⟨-, -, -, c, hc, hm⟩ := weighted_spec le_rfl le_rfl (hexagon_bodyData h)
  have hlog : ∀ z ∈ openCube 1, Real.log (relDensity (weighted (hexagon η) 0) z) =
      Real.log (4 * c) + Real.log (height η z) := by
    intro z hz
    have hz1 := openCube_subset_cube 1 hz
    have hpos : 0 < height η z := zero_lt_one.trans_le (one_le_height h hz1)
    rw [← Real.log_mul (by positivity) hpos.ne', relDensity, hm z hz,
      volume_fiberSet_hexagon h hz1]
    congr 1
    simp only [Pi.zero_apply, neg_zero, Real.exp_zero]
    ring
  have hint : (∫ z, Real.log (relDensity (weighted (hexagon η) 0) z) ∂cubeProb 1) =
      Real.log (4 * c) + ∫ z, Real.log (height η z) ∂cubeProb 1 := by
    have h1 : (∫ z, Real.log (relDensity (weighted (hexagon η) 0) z) ∂cubeProb 1) =
        ∫ z, (Real.log (4 * c) + Real.log (height η z)) ∂cubeProb 1 :=
      integral_congr_ae ((ae_mem_openCube 1).mono hlog)
    rw [h1, integral_add (integrable_const _) (log_height_integrable h), integral_const,
      probReal_univ, one_smul]
  rw [logRatio, hlog x hx, hint]
  ring

private lemma exists_logRatio_neg {η : ℝ} (h : 0 < η) :
    ∃ x ∈ openCube 1, logRatio (weighted (hexagon η) 0) x < 0 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ z, Real.log (height η z) ∂cubeProb 1 := ⟨_, rfl⟩
  have h0 : 0 < m := hm ▸ mean_log_height_pos h
  have h1 : m ≤ η := hm ▸ mean_log_height_le h
  have h2 : 0 < m / (2 * η) := by positivity
  have h3 : m / (2 * η) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have ha : |1 - m / (2 * η)| = 1 - m / (2 * η) := abs_of_nonneg (by linarith)
  have hx : (fun _ => 1 - m / (2 * η) : Vec 1) ∈ openCube 1 := by
    rw [openCube_one_iff, ha]
    linarith
  refine ⟨_, hx, ?_⟩
  have h4 := log_height_le h (openCube_subset_cube 1 hx)
  have h5 : η * (1 - |1 - m / (2 * η)|) = m / 2 := by
    rw [ha]
    field_simp
    ring
  rw [h5] at h4
  rw [logRatio_hexagon h hx, ← hm]
  linarith

/-- The hypotheses of Theorems 1.1 and 1.2 hold for every threshold, away from the equality
cases. -/
theorem hexagon_example (ε₀ : ℝ) (h : 0 < ε₀) : ∃ η : ℝ, 0 < η ∧ BodyData (hexagon η) 0 ∧
    EvenLogConcaveDensity (weighted (hexagon η) 0) ∧ CubeBase (weighted (hexagon η) 0) ∧
    0 < nearness (weighted (hexagon η) 0) ∧ nearness (weighted (hexagon η) 0) ≤ (ε₀ : EReal) ∧
    0 < Delta (weighted (hexagon η) 0) := by
  have hb := hexagon_bodyData h
  obtain ⟨hp, hc, -, -⟩ := weighted_spec le_rfl le_rfl hb
  obtain ⟨x, hx, hneg⟩ := exists_logRatio_neg h
  have hle : nearness (weighted (hexagon ε₀) 0) ≤ (ε₀ : EReal) := by
    refine iSup₂_le fun y hy => EReal.coe_le_coe_iff.mpr ?_
    have h1 := Real.log_nonneg (one_le_height h (openCube_subset_cube 1 hy))
    have h2 := mean_log_height_le h
    rw [logRatio_hexagon h hy]
    linarith
  have hpos : 0 < nearness (weighted (hexagon ε₀) 0) := by
    refine lt_of_lt_of_le (EReal.coe_pos.mpr (neg_pos.mpr hneg)) ?_
    exact le_iSup₂ (f := fun y (_ : y ∈ openCube 1) =>
      ((-logRatio (weighted (hexagon ε₀) 0) y : ℝ) : EReal)) x hx
  have htop : nearness (weighted (hexagon ε₀) 0) ≠ ⊤ :=
    (hle.trans_lt (EReal.coe_lt_top ε₀)).ne
  obtain ⟨hd, hflat⟩ := delta_nonneg_and_flat le_rfl le_rfl hp hc htop
  exact ⟨ε₀, h, hb, hp, hc, hpos, hle,
    lt_of_le_of_ne hd fun hz => hneg.ne (hflat hz.symm x hx)⟩

private lemma ellipsoid_interval {r : ℝ} (hr : 0 < r) : Ellipsoid {y : Vec 1 | |y 0| ≤ r} := by
  refine ⟨LinearEquiv.smulOfNeZero ℝ (Vec 1) r hr.ne', 0, ?_⟩
  have hball : ∀ y : Vec 1, y ∈ ball 1 ↔ |y 0| ≤ 1 := fun y => by
    simp only [ball, sqNorm, mem_ofPred_eq, Fin.sum_univ_one, sq_le_one_iff_abs_le_one]
  ext y
  constructor
  · intro hy
    refine ⟨r⁻¹ • y, (hball _).mpr ?_, ?_⟩
    · change |r⁻¹ * y 0| ≤ 1
      rw [abs_mul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]
      exact hy
    · change r • r⁻¹ • y + 0 = y
      rw [add_zero, smul_inv_smul₀ hr.ne']
  · rintro ⟨w, hw, rfl⟩
    change |r * w 0 + 0| ≤ r
    rw [add_zero, abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le ((hball w).mp hw)

/-- The sections of the hexagon are products of one ellipsoid in dimension one, so the same body
meets the hypotheses of Theorem 8.1. -/
theorem hexagon_sections (η : ℝ) (h : 0 < η) :
    ∃ (A : Sum' (fun _ : Fin 1 => 1) ≃ₗ[ℝ] Vec 1) (E : (i : Fin 1) → Vec 1 → Set (Vec 1)),
      ProductSections (hexagon η) (fun _ : Fin 1 => 1) A E ∧
        ∀ x ∈ openCube 1, ∀ i, Ellipsoid (E i x) := by
  refine ⟨LinearEquiv.funUnique (Fin 1) ℝ (Vec 1), fun _ x => {y | |y 0| ≤ height η x}, ?_, ?_⟩
  · intro x hx
    rw [fiberSet_hexagon η (openCube_subset_cube 1 hx)]
    ext y
    constructor
    · intro hy
      exact ⟨fun _ => y, fun _ => hy, rfl⟩
    · rintro ⟨w, hw, rfl⟩
      exact hw 0
  · intro x hx _
    exact ellipsoid_interval (zero_lt_one.trans (one_lt_height h hx))

end CubeMarginal
