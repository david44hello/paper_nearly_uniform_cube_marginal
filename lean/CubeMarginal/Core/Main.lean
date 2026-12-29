-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Definitions
public import CubeMarginal.Core.CompareSetup
public import CubeMarginal.Core.CompareDefect
public import CubeMarginal.Core.CompareLogOnly
public import CubeMarginal.Core.CompareTop
public import CubeMarginal.Core.CompareBad
public import CubeMarginal.Core.CompareMean
public import CubeMarginal.Core.CompareCost
public import CubeMarginal.Core.RigidDelta
public import CubeMarginal.Core.RigidShear
public import CubeMarginal.Core.MainTools
public import CubeMarginal.Core.BaseFirst
public import CubeMarginal.Core.BaseTail
public import CubeMarginal.Core.BaseGap
public import CubeMarginal.Core.BaseTv
public import CubeMarginal.Core.LossFinite
public import CubeMarginal.Core.LossIdentity
public import CubeMarginal.Core.LossZero
public import CubeMarginal.Core.ExhaustRegular
public import CubeMarginal.Core.ExhaustLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace CubeMarginal

/-- The affine part of an odd function is linear. -/
private theorem affProj_odd {d m : ℕ} {f : Vec d → Vec m}
    (h : ∀ x, f (-x) = -f x) (x : Vec d) :
    affProj f x = (Matrix.of fun j i => 3 * ∫ y, y i * f y j ∂cubeProb d).mulVec x := by
  have h0 (j : Fin m) : (∫ y, f y j ∂cubeProb d) = 0 := by
    have hneg : MeasurePreserving (fun y : Vec d => -y) (cubeProb d) (cubeProb d) := by
      refine ⟨measurable_neg, ?_⟩
      have hc : (fun y : Vec d => -y) ⁻¹' cube d = cube d := by
        ext y; simp [cube]
      have := (Measure.measurePreserving_neg (volume : Measure (Vec d))).restrict_preimage
        (measurableSet_cube d)
      rw [hc] at this
      rw [cubeProb, Measure.map_smul, this.map_eq]
      exact measurable_neg.aemeasurable
    have he := hneg.integral_comp (MeasurableEquiv.neg (Vec d)).measurableEmbedding fun y => f y j
    simp only [h, Pi.neg_apply, integral_neg] at he
    linarith
  funext j
  simp only [affProj, h0, zero_add, Matrix.mulVec, dotProduct, Matrix.of_apply]

/-- One step of the exhaustion: the estimates for the law restricted to a smaller base. -/
private theorem main_step (hSZ : Inputs.SongZhang) : ∃ ε₁ C : ℝ, 0 < ε₁ ∧ 0 < C ∧
    ∀ (d k : ℕ), 1 ≤ d → 1 ≤ k → ∀ p : Vec d × Vec k → ℝ, EvenLogConcaveDensity p → CubeBase p →
      nearness p ≠ ⊤ → ∀ s : ℝ, 0 < s → s < 1 → ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
        (∀ x ∈ box d s⁻¹, -ε ≤ logRatio (fun z : Vec d × Vec k => p (s • z.1, z.2)) x) →
          loss (restrictBase s p) ≤ C * Lam ε * Delta (restrictBase s p) ∧
          (1 - C * ε) * Delta (restrictBase s p) ≤ gap (marginal (restrictBase s p)) := by
  obtain ⟨p₀, C₀, hset⟩ := exists_setup hSZ
  obtain ⟨ε₁, C₁, hε₁, hC₁, hcost⟩ := setup_cost p₀ C₀
  obtain ⟨ε₂, C₂, hε₂, hC₂, hgap⟩ := base_gap
  obtain ⟨ε₃, C₃, hε₃, -, hfirst⟩ := base_first
  obtain ⟨ε₄, C₄, hε₄, -, htv⟩ := base_tv
  refine ⟨min (min ε₁ ε₂) (min ε₃ ε₄), C₁ + C₂, lt_min (lt_min hε₁ hε₂) (lt_min hε₃ hε₄),
    by positivity, fun d k hd hk p hp hb hf s h0 h1 ε hε hle hlow => ?_⟩
  have l1 : ε ≤ ε₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have l2 : ε ≤ ε₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have l3 : ε ≤ ε₃ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have l4 : ε ≤ ε₄ := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hreg, hP, hPb, hPn, hlog, hfib⟩ := restrictBase_regular hd hk hp hb hf h0 h1
  set q : Vec d × Vec k → ℝ := fun z => p (s • z.1, z.2) with hq
  set P := restrictBase s p with hPdef
  have hprof : EvenProfile (logRatio q) ε s⁻¹ := hreg.profile hε.le hlow
  have hmass : (∫ x, marginal P x) = 1 := by
    rw [← hP.mass, Measure.volume_eq_prod, integral_prod]
    · rfl
    · exact Integrable.of_integral_ne_zero (by
        rw [← Measure.volume_eq_prod, hP.mass]; exact one_ne_zero)
  have htilt := marginal_ae_tilt hP hPb hlog hmass
  have hDelta : Delta P = Delta q := by
    unfold Delta
    exact congrArg Neg.neg (integral_congr_ae
      ((ae_mem_openCube d).mono fun x hx => by simp only [hlog x hx]))
  have hΔ0 : 0 ≤ Delta q := (hfirst d _ ε _ hprof l3).1
  have hZ : 1 ≤ ∫ x, Real.exp (logRatio q x) ∂cubeProb d := (htv d _ ε _ hprof l4).1
  rw [hDelta]
  constructor
  · obtain ⟨G, π, hS⟩ := hset d k q s⁻¹ ε hreg hε.le hlow
    change Setup p₀ C₀ (turn G q) s⁻¹ ε π at hS
    have hc := hcost d k _ s⁻¹ ε π hS hε l1
    have hbox {x : Vec d} (hx : x ∈ cube d) : x ∈ box d s⁻¹ := cube_subset_box hreg.one_lt hx
    set M : Vec d → Vec k := fun x => mean (fiber (turn G q) x) with hM
    set L : Matrix (Fin k) (Fin d) ℝ := Matrix.of fun j i => 3 * ∫ y, y i * M y j ∂cubeProb d
    have hodd := affProj_odd (f := M) hS.regular.symmetries.2.1
    have hmean {x : Vec d} (hx : x ∈ openCube d) :
        (LogConcaveEntropy278.Affine.mat G).mulVec (mean (fiber P x)) = M x := by
      rw [hM, hfib x hx]
      simp only
      rw [mean_turn hreg G (hbox (openCube_subset_cube d hx))]
      exact congrArg (fun T : Vec k →ₗ[ℝ] Vec k => T (mean (fiber q x)))
        (LinearMap.mulVecLin_toMatrix' (G : Vec k →ₗ[ℝ] Vec k))
    have hcov {x : Vec d} (hx : x ∈ openCube d) :
        LogConcaveEntropy278.Affine.mat G * cov (fiber P x) *
          (LogConcaveEntropy278.Affine.mat G).transpose = cov (fiber (turn G q) x) := by
      rw [hfib x hx, cov_turn hreg G (hbox (openCube_subset_cube d hx))]
    have hbase : ∀ᵐ x ∂baseLaw P, x ∈ openCube d := by
      rw [baseLaw_tilt htilt]
      exact (withDensity_absolutelyContinuous _ _).ae_le (ae_mem_openCube d)
    have hMc : ContinuousOn M (cube d) :=
      hS.regular.mean_continuous.mono (cube_subset_box hreg.one_lt)
    have hWc : ContinuousOn (fun x => sqNorm (M x - L.mulVec x)) (cube d) := by
      unfold sqNorm
      refine continuousOn_finsetSum _ fun i _ => ContinuousOn.pow ?_ 2
      refine ContinuousOn.sub (continuousOn_pi.mp hMc i) (Continuous.continuousOn ?_)
      exact (continuous_apply i).comp (Continuous.matrix_mulVec continuous_const continuous_id)
    have hint : Integrable (fun x => sqNorm ((LogConcaveEntropy278.Affine.mat G).mulVec
        (mean (fiber P x)) - L.mulVec x)) (baseLaw P) :=
      (integrable_baseLaw htilt hprof.continuousOn_cube hWc).congr
        (hbase.mono fun x hx => by simp only [hmean hx])
    have hle := loss_le_cost hd hk hP hPb hPn (LogConcaveEntropy278.Affine.mat G)
      (by rw [LogConcaveEntropy278.Affine.mat_det]
          exact LogConcaveEntropy278.Affine.det_ne_zero G) L hint
    refine hle.trans ?_
    have he : (∫ x, ((LogConcaveEntropy278.Affine.mat G * cov (fiber P x) *
          (LogConcaveEntropy278.Affine.mat G).transpose - 1).trace -
        Real.log (LogConcaveEntropy278.Affine.mat G * cov (fiber P x) *
          (LogConcaveEntropy278.Affine.mat G).transpose).det +
        sqNorm ((LogConcaveEntropy278.Affine.mat G).mulVec (mean (fiber P x)) - L.mulVec x))
          ∂baseLaw P) =
        ∫ x, ((cov (fiber (turn G q) x) - 1).trace - Real.log (cov (fiber (turn G q) x)).det +
          sqNorm (M x - affProj M x)) ∂baseLaw P :=
      integral_congr_ae (hbase.mono fun x hx => by simp only [hcov hx, hmean hx, hodd x]; rfl)
    rw [he, integral_baseLaw htilt
      (integrable_cube hprof.continuousOn_cube).aemeasurable]
    have hu : (∫ x, Real.exp (logRatio q x) * ((cov (fiber (turn G q) x) - 1).trace -
          Real.log (cov (fiber (turn G q) x)).det + sqNorm (M x - affProj M x)) ∂cubeProb d) =
        ∫ x, Real.exp (logRatio (turn G q) x) * ((cov (fiber (turn G q) x) - 1).trace -
          Real.log (cov (fiber (turn G q) x)).det + sqNorm (M x - affProj M x)) ∂cubeProb d :=
      integral_congr_ae ((ae_mem_cube d).mono fun x hx => by
        simp only [logRatio_turn hreg G (hbox hx)])
    have hD : Delta (turn G q) = Delta q := by
      unfold Delta
      exact congrArg Neg.neg (integral_congr_ae
        ((ae_mem_cube d).mono fun x hx => by simp only [logRatio_turn hreg G (hbox hx)]))
    rw [hD] at hc
    rw [hu]
    have hB : 0 ≤ (C₁ + C₂) * Lam ε * Delta q :=
      mul_nonneg (mul_nonneg (by positivity) (Lam_nonneg hε.le)) hΔ0
    have hc' := hc.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : C₁ ≤ C₁ + C₂) (Lam_nonneg hε.le)) hΔ0)
    exact (div_le_div_of_nonneg_right hc' (by linarith)).trans (div_le_self hB hZ)
  · rw [gap_congr htilt]
    refine le_trans ?_ (hgap d _ ε _ hprof l2)
    refine mul_le_mul_of_nonneg_right ?_ hΔ0
    nlinarith [mul_pos hC₁ hε]

/-- Theorem 1.1 from the inequality of Song and Zhang. -/
theorem lift (hSZ : Inputs.SongZhang) : Theorem11 := by
  obtain ⟨ε₁, C, hε₁, hC, hstep⟩ := main_step hSZ
  have hsmall : ∀ᶠ e in 𝓝[>] (0 : ℝ), C * e + C * Lam e < 1 / 2 := by
    have h1 : Tendsto (fun e : ℝ => C * e + C * Lam e) (𝓝[>] 0) (𝓝 (C * 0 + C * Lam 0)) :=
      ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul C).add ((Lam_tendsto le_rfl).const_mul C)
    rw [Lam_zero, mul_zero, add_zero] at h1
    exact h1.eventually_lt_const (by norm_num)
  obtain ⟨δ, hδ, hδ'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hsmall
  refine ⟨min (min (1 / 2) (ε₁ / 2)) δ, C, lt_min (by positivity) hδ,
    (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by norm_num)), hC,
    fun d k hd hk p hp hb hn => ?_⟩
  have hf : nearness p ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hn
  obtain ⟨hD0, hflat⟩ := delta_nonneg_and_flat hd hk hp hb hf
  obtain ⟨tloss, tDelta, tgap, e, te, he⟩ := restrictBase_tendsto hd hk hp hb hf
  set ε := (nearness p).toReal with hεdef
  have hIoo : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s ∧ s < 1 :=
    Ioo_mem_nhdsLT zero_lt_one
  have hε0 : 0 ≤ ε := ge_of_tendsto te (hIoo.mono fun s hs => (he s hs.1 hs.2).1)
  have hεle : ε ≤ min (min (1 / 2) (ε₁ / 2)) δ := by
    rcases eq_or_ne (nearness p) ⊥ with hbot | hbot
    · rw [hεdef, hbot, EReal.toReal_bot]
      exact le_min (le_min (by norm_num) (by positivity)) (le_of_lt hδ)
    · simpa using EReal.toReal_le_toReal hn hbot (EReal.coe_ne_top _)
  have hε1 : ε ≤ ε₁ / 2 := hεle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεδ : ε ≤ δ := hεle.trans (min_le_right _ _)
  -- the limit of the smaller cubes, for a fixed `η`
  have hη {η : ℝ} (h0 : 0 < η) (h1 : η < ε₁ / 2) :
      loss p ≤ C * Lam (ε + η) * Delta p ∧ (1 - C * (ε + η)) * Delta p ≤ gap (marginal p) := by
    have hle : ∀ᶠ s in 𝓝[<] (1 : ℝ), e s + η ≤ ε₁ :=
      (te.eventually_lt_const (by linarith : ε < ε₁ - η)).mono fun s hs => by linarith
    have hall : ∀ᶠ s in 𝓝[<] (1 : ℝ),
        loss (restrictBase s p) ≤ C * Lam (e s + η) * Delta (restrictBase s p) ∧
        (1 - C * (e s + η)) * Delta (restrictBase s p) ≤ gap (marginal (restrictBase s p)) := by
      filter_upwards [hIoo, hle] with s hs hs'
      obtain ⟨a0, a1⟩ := he s hs.1 hs.2
      exact hstep d k hd hk p hp hb hf s hs.1 hs.2 (e s + η) (by linarith) hs'
        fun x hx => by linarith [a1 x hx]
    have te' : Tendsto (fun s => e s + η) (𝓝[<] 1) (𝓝 (ε + η)) := te.add_const η
    have hL : ContinuousAt Lam (ε + η) := by
      unfold Lam
      have hne : (ε + η) ≠ 0 := by positivity
      exact continuousAt_id.mul (((continuousAt_const.div continuousAt_id hne).log
        (div_ne_zero two_ne_zero hne)).pow 4)
    exact ⟨le_of_tendsto_of_tendsto tloss (((hL.tendsto.comp te').const_mul C).mul tDelta)
        (hall.mono fun s hs => hs.1),
      le_of_tendsto_of_tendsto (((te'.const_mul C).const_sub 1).mul tDelta) tgap
        (hall.mono fun s hs => hs.2)⟩
  have hηall : ∀ᶠ η in 𝓝[>] (0 : ℝ),
      loss p ≤ C * Lam (ε + η) * Delta p ∧ (1 - C * (ε + η)) * Delta p ≤ gap (marginal p) := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < ε₁ / 2)] with η hη' using hη hη'.1 hη'.2
  have tη : Tendsto (fun η : ℝ => ε + η) (𝓝[>] 0) (𝓝[>] ε) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have : Tendsto (fun η : ℝ => ε + η) (𝓝 0) (𝓝 (ε + 0)) := tendsto_const_nhds.add tendsto_id
      rw [add_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with η hη'
      exact lt_add_of_pos_right ε hη'
  have hloss : loss p ≤ C * Lam ε * Delta p :=
    ge_of_tendsto ((((Lam_tendsto hε0).comp tη).const_mul C).mul_const _)
      (hηall.mono fun η h => h.1)
  have hgap : (1 - C * ε) * Delta p ≤ gap (marginal p) :=
    le_of_tendsto ((((tη.mono_right nhdsWithin_le_nhds).const_mul C).const_sub 1).mul_const _)
      (hηall.mono fun η h => h.2)
  have hhalf : C * ε + C * Lam ε ≤ 1 / 2 := by
    rcases hε0.eq_or_lt with h | h
    · rw [← h, Lam_zero]; norm_num
    · exact (hδ' ⟨h, hεδ⟩).le
  exact {
    loss_nonneg := loss_nonneg hd hk hp hb hf
    loss_le := hloss
    transfer := by
      have : jointGap p = gap (marginal p) + fiberGap p - loss p := by rw [loss]; ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_right hhalf hD0]
    loss_zero := loss_eq_zero_iff hd hk hp hb hf
    delta_nonneg := hD0
    delta_zero := ⟨fun h => uniform_base_shear hd hk hp hb (hflat h),
      fun h => delta_zero_of_uniform hd hk hp hb h.1⟩ }

end CubeMarginal
