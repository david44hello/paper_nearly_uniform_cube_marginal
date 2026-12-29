-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AllMain

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace CubeMarginal

private theorem baseForm_mass {d k : ℕ} {p : Vec d × Vec k → ℝ} (hp : EvenLogConcaveDensity p) :
    (∫ x, marginal p x) = 1 := by
  rw [← hp.mass, Measure.volume_eq_prod, integral_prod]
  · rfl
  · exact Integrable.of_integral_ne_zero (by
      rw [← Measure.volume_eq_prod, hp.mass]; exact one_ne_zero)

/-- The estimates of Section 2 for the law restricted to a smaller base. -/
private theorem baseForm_step : ∃ ε₁ C : ℝ, 0 < ε₁ ∧ 0 < C ∧
    ∀ (d k : ℕ), 1 ≤ d → 1 ≤ k → ∀ p : Vec d × Vec k → ℝ, EvenLogConcaveDensity p → CubeBase p →
      nearness p ≠ ⊤ → ∀ s : ℝ, 0 < s → s < 1 → ∀ ε : ℝ, 0 ≤ ε → ε ≤ ε₁ →
        (∀ x ∈ box d s⁻¹, -ε ≤ logRatio (fun z : Vec d × Vec k => p (s • z.1, z.2)) x) →
          Delta (restrictBase s p) ≤ 2 * ε ∧
          (1 - C * ε) * Delta (restrictBase s p) ≤ gap (marginal (restrictBase s p)) := by
  obtain ⟨ε₂, C₂, hε₂, hC₂, hgap⟩ := base_gap
  obtain ⟨ε₃, C₃, hε₃, -, hfirst⟩ := base_first
  refine ⟨min ε₂ ε₃, C₂, lt_min hε₂ hε₃, hC₂,
    fun d k hd hk p hp hb hf s h0 h1 ε hε hle hlow => ?_⟩
  obtain ⟨hreg, hP, hPb, -, hlog, -⟩ := restrictBase_regular hd hk hp hb hf h0 h1
  have hprof := hreg.profile hε hlow
  have htilt := marginal_ae_tilt hP hPb hlog (baseForm_mass hP)
  have hDelta : Delta (restrictBase s p) =
      deltaOf (logRatio fun z : Vec d × Vec k => p (s • z.1, z.2)) := by
    unfold Delta deltaOf
    exact congrArg Neg.neg (integral_congr_ae
      ((ae_mem_openCube d).mono fun x hx => by simp only [hlog x hx]))
  rw [hDelta, gap_congr htilt]
  exact ⟨(hfirst d _ ε _ hprof (hle.trans (min_le_right _ _))).2.1,
    hgap d _ ε _ hprof (hle.trans (min_le_left _ _))⟩

/-- The same estimates on the whole cube. -/
private theorem baseForm_limit : ∃ ε₁ C : ℝ, 0 < ε₁ ∧ 0 < C ∧
    ∀ (d k : ℕ), 1 ≤ d → 1 ≤ k → ∀ p : Vec d × Vec k → ℝ, EvenLogConcaveDensity p → CubeBase p →
      nearness p ≠ ⊤ → (nearness p).toReal < ε₁ →
        0 ≤ (nearness p).toReal ∧ Delta p ≤ 2 * (nearness p).toReal ∧
          (1 - C * (nearness p).toReal) * Delta p ≤ gap (marginal p) := by
  obtain ⟨ε₁, C, hε₁, hC, hstep⟩ := baseForm_step
  refine ⟨ε₁, C, hε₁, hC, fun d k hd hk p hp hb hf hlt => ?_⟩
  obtain ⟨-, tDelta, tgap, e, te, he⟩ := restrictBase_tendsto hd hk hp hb hf
  have hIoo : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s ∧ s < 1 := Ioo_mem_nhdsLT zero_lt_one
  have hall : ∀ᶠ s in 𝓝[<] (1 : ℝ), Delta (restrictBase s p) ≤ 2 * e s ∧
      (1 - C * e s) * Delta (restrictBase s p) ≤ gap (marginal (restrictBase s p)) := by
    filter_upwards [hIoo, te.eventually_lt_const hlt] with s hs hs'
    obtain ⟨a0, a1⟩ := he s hs.1 hs.2
    exact hstep d k hd hk p hp hb hf s hs.1 hs.2 (e s) a0 hs'.le a1
  exact ⟨ge_of_tendsto te (hIoo.mono fun s hs => (he s hs.1 hs.2).1),
    le_of_tendsto_of_tendsto tDelta (te.const_mul 2) (hall.mono fun s hs => hs.1),
    le_of_tendsto_of_tendsto (((te.const_mul C).const_sub 1).mul tDelta) tgap
      (hall.mono fun s hs => hs.2)⟩

/-- The gap of `X` is zero when `Δ = 0`. -/
private theorem baseForm_gap_zero {d k : ℕ} (hd : 1 ≤ d) (hk : 1 ≤ k) {p : Vec d × Vec k → ℝ}
    (hp : EvenLogConcaveDensity p) (hb : CubeBase p) (hf : nearness p ≠ ⊤) (h : Delta p = 0) :
    gap (marginal p) = 0 := by
  have hflat := (delta_nonneg_and_flat hd hk hp hb hf).2 h
  have htilt := marginal_ae_tilt hp hb (u := fun _ => 0) hflat (baseForm_mass hp)
  have hu : tiltDensity (fun _ : Vec d => (0 : ℝ)) = unif (cube d) := by
    funext x
    by_cases hx : x ∈ cube d
    · simp [tiltDensity, unif, hx]
    · simp [tiltDensity, unif, hx]
  rw [gap_congr htilt, hu]
  exact bodyGap_cube d

theorem baseForm_of_lift (h : Theorem11) : BaseForm := by
  obtain ⟨ε₀, C, hε₀, hε₀1, hC, hlift⟩ := h
  obtain ⟨ε₁, C₁, hε₁, hC₁, hbase⟩ := baseForm_limit
  refine ⟨min ε₀ (min (ε₁ / 2) (1 / (2 * C₁))), 2 * C,
    lt_min hε₀ (lt_min (by positivity) (by positivity)), (min_le_left _ _).trans_lt hε₀1,
    by positivity, fun d k hd hk p hp hb hn => ?_⟩
  have hf : nearness p ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hn
  have hL := hlift d k hd hk p hp hb (hn.trans (EReal.coe_le_coe_iff.mpr (min_le_left _ _)))
  have hle : (nearness p).toReal ≤ min (ε₁ / 2) (1 / (2 * C₁)) := by
    rcases eq_or_ne (nearness p) ⊥ with hbot | hbot
    · rw [hbot, EReal.toReal_bot]
      exact le_min (by positivity) (by positivity)
    · have := EReal.toReal_le_toReal hn hbot (EReal.coe_ne_top _)
      rw [EReal.toReal_coe] at this
      exact this.trans (min_le_right _ _)
  have hle1 : (nearness p).toReal < ε₁ := (hle.trans (min_le_left _ _)).trans_lt (by linarith)
  have hle2 : C₁ * (nearness p).toReal ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left (hle.trans (min_le_right _ _)) hC₁.le
    rwa [show C₁ * (1 / (2 * C₁)) = 1 / 2 by field_simp] at this
  obtain ⟨hε, hfirst, hgap⟩ := hbase d k hd hk p hp hb hf hle1
  have hD := hL.delta_nonneg
  have hG : Delta p ≤ 2 * gap (marginal p) := by
    have := mul_le_mul_of_nonneg_right hle2 hD
    linarith
  have hT := hL.transfer
  refine ⟨hfirst, hG, ?_, by linarith, fun he => ?_, fun hu => ?_⟩
  · have := mul_le_mul_of_nonneg_left hG (mul_nonneg hC.le (Lam_nonneg hε))
    have := hL.loss_le
    linarith
  · exact hL.delta_zero.mp (le_antisymm (by linarith) hD)
  · have hz := hL.delta_zero.mpr hu
    have h1 := hL.loss_le
    rw [hz, mul_zero] at h1
    have h2 := le_antisymm h1 hL.loss_nonneg
    rw [loss, baseForm_gap_zero hd hk hp hb hf hz] at h2
    linarith

end CubeMarginal
