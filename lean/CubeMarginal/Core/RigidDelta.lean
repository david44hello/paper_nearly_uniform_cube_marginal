-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Core.ExhaustTools
public import CubeMarginal.Core.BaseFirst
public import CubeMarginal.Core.BaseTail
public import CubeMarginal.Core.BaseGap

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace CubeMarginal

variable {d k : ℕ} {p : Vec d × Vec k → ℝ}

/-- The first estimates of Lemma 2.2 without a small lower bound, by scaling. -/
private theorem base_first_any : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (u : Vec d → ℝ) (ε r : ℝ),
    EvenProfile u ε r → 0 ≤ deltaOf u ∧ (∫ x, |u x| ∂cubeProb d) ≤ C * deltaOf u := by
  obtain ⟨ε₀, C, hε₀, hC, h⟩ := base_first
  refine ⟨C, hC, fun d u ε r hu => ?_⟩
  have he : 0 < ε + 1 := by linarith [hu.nonneg]
  set θ : ℝ := ε₀ / (ε + 1) with hθ
  have hθ0 : 0 < θ := by positivity
  have hs : EvenProfile (fun x => θ * u x) (θ * ε) r := {
    one_lt := hu.one_lt
    nonneg := mul_nonneg hθ0.le hu.nonneg
    concave := hu.concave.smul hθ0.le
    even := fun x hx => by simp only [hu.even x hx]
    mean_zero := by rw [integral_const_mul, hu.mean_zero, mul_zero]
    lower := fun x hx => by
      have := mul_le_mul_of_nonneg_left (hu.lower x hx) hθ0.le
      linarith }
  have hle : θ * ε ≤ ε₀ := by
    rw [hθ, div_mul_eq_mul_div, div_le_iff₀ he]
    nlinarith [hu.nonneg]
  obtain ⟨h1, -, h3⟩ := h d _ _ r hs hle
  have hd : deltaOf (fun x => θ * u x) = θ * deltaOf u := by
    simp only [deltaOf]
    rw [mul_neg, ← integral_const_mul]
    exact congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x => by ring))
  have ha : (∫ x, |θ * u x| ∂cubeProb d) = θ * ∫ x, |u x| ∂cubeProb d := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by
      simp only [abs_mul, abs_of_pos hθ0])
  rw [hd] at h1 h3
  rw [ha, mul_left_comm] at h3
  exact ⟨nonneg_of_mul_nonneg_right h1 hθ0, le_of_mul_le_mul_left h3 hθ0⟩

/-- `Δ ≥ 0`, and `Δ = 0` only for a constant base density. -/
theorem delta_nonneg_and_flat (hd : 1 ≤ d) (hk : 1 ≤ k) (hp : EvenLogConcaveDensity p)
    (hb : CubeBase p) (hf : nearness p ≠ ⊤) :
    0 ≤ Delta p ∧ (Delta p = 0 → ∀ x ∈ openCube d, logRatio p x = 0) := by
  obtain ⟨C, hC, h⟩ := base_first_any
  have hIoo : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s ∧ s < 1 := Ioo_mem_nhdsLT zero_lt_one
  have hcont := logRatio_continuousOn hd hk hp hb hf
  obtain ⟨M, hM⟩ := logRatio_bounded hd hk hp hb hf
  have hΔ := scaleDelta_tendsto hd hk hp hb hf
  have hest : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 ≤ deltaOf (logRatio (scaleBase s p)) ∧
      (∫ x, 1 * |logRatio p (s • x)| ∂cubeProb d) ≤ C * deltaOf (logRatio (scaleBase s p)) +
        |∫ y, logRatio p (s • y) ∂cubeProb d| := by
    filter_upwards [hIoo] with s hs
    have hprof := scaleBase_profile hd hk hp hb hf hs.1 hs.2
    obtain ⟨a1, a2⟩ := h d _ _ _ hprof
    refine ⟨a1, ?_⟩
    have hc : ContinuousOn (fun y => logRatio p (s • y)) (cube d) :=
      hcont.comp (by fun_prop) fun y hy => smul_mem_openCube hs.1 hs.2 hy
    have i1 : Integrable (fun x => 1 * |logRatio p (s • x)|) (cubeProb d) :=
      (integrable_cube hc.abs).const_mul 1
    have i2 : Integrable (fun x => |logRatio (scaleBase s p) x|) (cubeProb d) :=
      integrable_cube hprof.continuousOn_cube.abs
    have i3 : Integrable (fun x => |logRatio (scaleBase s p) x| +
        |∫ y, logRatio p (s • y) ∂cubeProb d|) (cubeProb d) := i2.add (integrable_const _)
    have := integral_mono i1 i3 fun x => by
      have he := scaleBase_eq hd hk hp hb hf hs.1 hs.2 x
      have : logRatio p (s • x) = logRatio (scaleBase s p) x +
        ∫ y, logRatio p (s • y) ∂cubeProb d := by rw [he]; ring
      simp only [one_mul]
      rw [this]
      exact abs_add_le _ _
    rw [integral_add i2 (integrable_const _), integral_const, probReal_univ, one_smul] at this
    linarith
  have h0 : 0 ≤ Delta p := ge_of_tendsto hΔ (hest.mono fun s hs => hs.1)
  refine ⟨h0, fun hz => ?_⟩
  have hlim := scale_tendsto hcont.abs (M := M) (fun x hx => by rw [abs_abs]; exact hM x hx)
    (w := fun _ => 1) continuousOn_const
  have hmean := (scaleMean_tendsto hd hk hp hb hf).abs
  rw [abs_zero] at hmean
  have hle : (∫ x, 1 * |logRatio p x| ∂cubeProb d) ≤ C * Delta p + 0 :=
    le_of_tendsto_of_tendsto hlim ((hΔ.const_mul C).add hmean) (hest.mono fun s hs => hs.2)
  rw [hz, mul_zero, add_zero] at hle
  simp only [one_mul] at hle
  have hi : Integrable (logRatio p) (cubeProb d) := hb.logIntegrable.sub (integrable_const _)
  have hzero := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg (logRatio p x)) hi.abs).mp
    (le_antisymm hle (integral_nonneg fun x => abs_nonneg _))
  have hae : logRatio p =ᵐ[volume.restrict (openCube d)] fun _ => 0 := by
    have h1 : ∀ᵐ x ∂volume.restrict (cube d), logRatio p x = 0 :=
      (cubeProb_ac d).ae_le (hzero.mono fun x hx => abs_eq_zero.mp hx)
    exact ae_restrict_of_ae_restrict_of_subset (openCube_subset_cube d) h1
  exact Measure.eqOn_open_of_ae_eq hae (isOpen_box d 1) hcont continuousOn_const

/-- The converse: a uniform base has `Δ = 0`. -/
theorem delta_zero_of_uniform (hd : 1 ≤ d) (hk : 1 ≤ k) (hp : EvenLogConcaveDensity p)
    (hb : CubeBase p) (hu : baseLaw p = cubeProb d) : Delta p = 0 := by
  have hm : (∫ x, marginal p x) = 1 := by
    rw [← hp.mass, Measure.volume_eq_prod, integral_prod]
    · rfl
    · exact Integrable.of_integral_ne_zero (by
        rw [← Measure.volume_eq_prod, hp.mass]; exact one_ne_zero)
  have htilt := marginal_ae_tilt hp hb (u := logRatio p) (fun x _ => rfl) hm
  have hi : Integrable (logRatio p) (cubeProb d) := hb.logIntegrable.sub (integrable_const _)
  have hbase := baseLaw_tilt htilt
  set Z := ∫ y, Real.exp (logRatio p y) ∂cubeProb d with hZ
  have hmeas : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (logRatio p x) / Z)) (cubeProb d) :=
    (hi.aemeasurable.exp.div_const _).ennreal_ofReal
  have h1 : (cubeProb d).withDensity (fun x => ENNReal.ofReal (Real.exp (logRatio p x) / Z)) =
      (cubeProb d).withDensity 1 := by rw [← hbase, hu, withDensity_one]
  have h2 := (withDensity_eq_iff_of_sigmaFinite hmeas aemeasurable_one).mp h1
  have h3 : ∀ᵐ x ∂cubeProb d, logRatio p x = Real.log Z := by
    filter_upwards [h2] with x hx
    have h4 : Real.exp (logRatio p x) / Z = 1 := by
      have := congrArg ENNReal.toReal hx
      rw [ENNReal.toReal_one] at this
      by_contra hne
      by_cases hn : 0 ≤ Real.exp (logRatio p x) / Z
      · rw [ENNReal.toReal_ofReal hn] at this; exact hne this
      · rw [ENNReal.ofReal_of_nonpos (not_le.mp hn).le] at this; simp at this
    have hZ0 : Z ≠ 0 := by rintro h0; rw [h0, div_zero] at h4; exact zero_ne_one h4
    rw [div_eq_one_iff_eq hZ0] at h4
    rw [← h4, Real.log_exp]
  have hmean : (∫ x, logRatio p x ∂cubeProb d) = 0 := by
    simp only [logRatio]
    rw [integral_sub hb.logIntegrable (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  have h5 : Real.log Z = 0 := by
    rw [integral_congr_ae h3, integral_const, probReal_univ, one_smul] at hmean
    exact hmean
  rw [Delta, integral_congr_ae (g := fun _ => 0) (h3.mono fun x hx => by simp only [hx, h5, mul_zero]),
    integral_zero, neg_zero]

end CubeMarginal
