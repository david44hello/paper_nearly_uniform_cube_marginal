-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.MainTools
public import CubeMarginal.Core.ExhaustDefs
public import CubeMarginal.Core.ExhaustRegular
public import CubeMarginal.Core.LossFinite
public import CubeMarginal.Core.LossIdentity
public import CubeMarginal.Core.LossZero

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace CubeMarginal

/-! # The laws over smaller cubes -/

variable {d k : ℕ} {p : Vec d × Vec k → ℝ}

/-- The function over the smaller base, not normalized. -/
def scaleBase (s : ℝ) (p : Vec d × Vec k → ℝ) (z : Vec d × Vec k) : ℝ := p (s • z.1, z.2)

theorem smul_mem_openCube {s : ℝ} (h0 : 0 < s) (h1 : s < 1) {x : Vec d} (hx : x ∈ cube d) :
    s • x ∈ openCube d := fun i => by
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos h0]
  nlinarith [hx i, abs_nonneg (x i)]

theorem smul_mem_openCube_iff {s : ℝ} (h0 : 0 < s) {x : Vec d} :
    s • x ∈ openCube d ↔ x ∈ box d s⁻¹ := by
  refine forall_congr' fun i => ?_
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos h0, ← one_div, lt_div_iff₀ h0, mul_comm]

/-- Averages of scaled functions converge to the average. -/
theorem scale_tendsto {g w : Vec d → ℝ} (hg : ContinuousOn g (openCube d))
    {M : ℝ} (hM : ∀ x ∈ openCube d, |g x| ≤ M) (hw : ContinuousOn w (cube d)) :
    Tendsto (fun s : ℝ => ∫ x, w x * g (s • x) ∂cubeProb d) (𝓝[<] 1)
      (𝓝 (∫ x, w x * g x ∂cubeProb d)) := by
  obtain ⟨W, hW⟩ := (isCompact_cube d).exists_bound_of_continuousOn hw
  have hIoo : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s ∧ s < 1 := Ioo_mem_nhdsLT zero_lt_one
  have hopen : IsOpen (openCube d) := isOpen_box d 1
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => W * M) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [hIoo] with s hs
    refine (integrable_cube (hw.mul (hg.comp (by fun_prop) fun x hx => ?_))).aestronglyMeasurable
    exact smul_mem_openCube hs.1 hs.2 hx
  · filter_upwards [hIoo] with s hs
    filter_upwards [ae_mem_cube d] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hW x hx) (hM _ (smul_mem_openCube hs.1 hs.2 hx)) (abs_nonneg _)
      ((norm_nonneg _).trans (hW x hx))
  · filter_upwards [ae_mem_openCube d] with x hx
    refine Tendsto.const_mul _ ?_
    have h1 : Tendsto (fun s : ℝ => s • x) (𝓝[<] 1) (𝓝 x) := by
      have : ContinuousAt (fun s : ℝ => s • x) 1 := by fun_prop
      have h := this.tendsto
      simp only [one_smul] at h
      exact h.mono_left nhdsWithin_le_nhds
    exact (hg.continuousAt (hopen.mem_nhds hx)).tendsto.comp h1

section Law

variable (hd : 1 ≤ d) (hk : 1 ≤ k) (hp : EvenLogConcaveDensity p) (hb : CubeBase p)
  (hf : nearness p ≠ ⊤)

include hd hk hp hb hf

theorem scaleBase_regular {s : ℝ} (h0 : 0 < s) (h1 : s < 1) : Regular (scaleBase s p) s⁻¹ :=
  (restrictBase_regular hd hk hp hb hf h0 h1).1

/-- The function `u` of the scaled law. -/
theorem scaleBase_log {s : ℝ} (h0 : 0 < s) (h1 : s < 1) {x : Vec d} :
    logRatio (scaleBase s p) x = Real.log (relDensity p (s • x)) -
      ∫ y, Real.log (relDensity p (s • y)) ∂cubeProb d := rfl

/-- The function `u` on the open cube through a scaled law. -/
theorem logRatio_eq_scale (x : Vec d) : logRatio p x = logRatio (scaleBase (1 / 2) p) ((2 : ℝ) • x) +
      ((∫ y, Real.log (relDensity p ((1 / 2 : ℝ) • y)) ∂cubeProb d) -
        ∫ y, Real.log (relDensity p y) ∂cubeProb d) := by
  rw [scaleBase_log hd hk hp hb hf (by norm_num) (by norm_num), smul_smul]
  norm_num [logRatio]

theorem two_smul_mem {x : Vec d} (hx : x ∈ openCube d) : (2 : ℝ) • x ∈ box d (1 / 2 : ℝ)⁻¹ := by
  rw [← smul_mem_openCube_iff (by norm_num), smul_smul]
  norm_num
  exact hx

theorem logRatio_continuousOn : ContinuousOn (logRatio p) (openCube d) := by
  have h := (scaleBase_regular hd hk hp hb hf (s := 1 / 2) (by norm_num) (by norm_num)).logRatio_continuous
  have h2 : ContinuousOn (fun x : Vec d => logRatio (scaleBase (1 / 2) p) ((2 : ℝ) • x)) (openCube d) :=
    h.comp (by fun_prop) fun x hx => two_smul_mem hd hk hp hb hf hx
  refine (h2.add continuousOn_const).congr fun x _ => logRatio_eq_scale hd hk hp hb hf x

theorem logRatio_even (x : Vec d) : logRatio p (-x) = logRatio p x := by
  rw [logRatio_eq_scale hd hk hp hb hf, logRatio_eq_scale hd hk hp hb hf x, smul_neg,
    (scaleBase_regular hd hk hp hb hf (s := 1 / 2) (by norm_num) (by norm_num)).symmetries.1]

theorem logRatio_concaveOn : ConcaveOn ℝ (openCube d) (logRatio p) := by
  have h := (scaleBase_regular hd hk hp hb hf (s := 1 / 2) (by norm_num) (by norm_num)).logRatio_concave
  have hconv : Convex ℝ (openCube d) := by
    have : openCube d = ⋂ i : Fin d, {x : Vec d | |x i| < 1} := by ext x; simp [openCube]
    rw [this]
    refine convex_iInter fun i => ?_
    have : {x : Vec d | |x i| < 1} = (LinearMap.proj i : Vec d →ₗ[ℝ] ℝ) ⁻¹' Ioo (-1) 1 := by
      ext x; simp [abs_lt]
    rw [this]
    exact (convex_Ioo _ _).linear_preimage _
  refine ⟨hconv, fun x hx y hy a b ha hb' hab => ?_⟩
  have := h.2 (two_smul_mem hd hk hp hb hf hx) (two_smul_mem hd hk hp hb hf hy) ha hb' hab
  have he : (2 : ℝ) • (a • x + b • y) = a • (2 : ℝ) • x + b • (2 : ℝ) • y := by
    rw [smul_add, smul_comm (2 : ℝ) a, smul_comm (2 : ℝ) b]
  rw [logRatio_eq_scale hd hk hp hb hf x, logRatio_eq_scale hd hk hp hb hf y,
    logRatio_eq_scale hd hk hp hb hf (a • x + b • y), he]
  simp only [smul_eq_mul] at this ⊢
  set c := (∫ y, Real.log (relDensity p ((1 / 2 : ℝ) • y)) ∂cubeProb d) -
    ∫ y, Real.log (relDensity p y) ∂cubeProb d
  have hc : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
  linarith

theorem logRatio_lower {x : Vec d} (hx : x ∈ openCube d) : -(nearness p).toReal ≤ logRatio p x := by
  have h1 : ((-logRatio p x : ℝ) : EReal) ≤ nearness p :=
    le_iSup₂ (f := fun x (_ : x ∈ openCube d) => ((-logRatio p x : ℝ) : EReal)) x hx
  have h2 := EReal.toReal_le_toReal h1 (EReal.coe_ne_bot _) hf
  rw [EReal.toReal_coe] at h2
  linarith

theorem logRatio_bounded : ∃ M : ℝ, ∀ x ∈ openCube d, |logRatio p x| ≤ M := by
  refine ⟨max (logRatio p 0) (nearness p).toReal, fun x hx => abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith [logRatio_lower hd hk hp hb hf hx, le_max_right (logRatio p 0) (nearness p).toReal]
  · refine le_trans ?_ (le_max_left _ _)
    have hx' : -x ∈ openCube d := fun i => by simpa using hx i
    have h := (logRatio_concaveOn hd hk hp hb hf).2 hx hx' (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [smul_neg, add_neg_cancel, logRatio_even hd hk hp hb hf] at h
    simp only [smul_eq_mul] at h
    linarith

theorem logRatio_mean_zero : (∫ x, logRatio p x ∂cubeProb d) = 0 := by
  simp only [logRatio]
  rw [integral_sub hb.logIntegrable (integrable_const _), integral_const, probReal_univ, one_smul,
    sub_self]

/-- The mean of `u` over the smaller cube. -/
theorem scaleBase_eq {s : ℝ} (h0 : 0 < s) (h1 : s < 1) (x : Vec d) :
    logRatio (scaleBase s p) x = logRatio p (s • x) - ∫ y, logRatio p (s • y) ∂cubeProb d := by
  have hc : ContinuousOn (fun y => logRatio p (s • y)) (cube d) :=
    (logRatio_continuousOn hd hk hp hb hf).comp (by fun_prop) fun y hy => smul_mem_openCube h0 h1 hy
  have hi := integrable_cube hc
  have he : (∫ y, Real.log (relDensity p (s • y)) ∂cubeProb d) =
      (∫ y, logRatio p (s • y) ∂cubeProb d) + ∫ z, Real.log (relDensity p z) ∂cubeProb d := by
    have : (fun y => Real.log (relDensity p (s • y))) = fun y => logRatio p (s • y) +
        ∫ z, Real.log (relDensity p z) ∂cubeProb d := by
      funext y; simp only [logRatio, sub_add_cancel]
    rw [this, integral_add hi (integrable_const _), integral_const, probReal_univ, one_smul]
  rw [scaleBase_log hd hk hp hb hf h0 h1, he, logRatio]
  ring

theorem scaleMean_tendsto :
    Tendsto (fun s : ℝ => ∫ y, logRatio p (s • y) ∂cubeProb d) (𝓝[<] 1) (𝓝 0) := by
  obtain ⟨M, hM⟩ := logRatio_bounded hd hk hp hb hf
  have h := scale_tendsto (logRatio_continuousOn hd hk hp hb hf) hM
    (w := fun _ => 1) continuousOn_const
  simp only [one_mul] at h
  rwa [logRatio_mean_zero hd hk hp hb hf] at h

/-- The number `Δ` of the scaled law converges. -/
theorem scaleDelta_tendsto :
    Tendsto (fun s : ℝ => deltaOf (logRatio (scaleBase s p))) (𝓝[<] 1) (𝓝 (Delta p)) := by
  obtain ⟨M, hM⟩ := logRatio_bounded hd hk hp hb hf
  have hs : ContinuousOn (score (d := d)) (cube d) := by
    unfold score sqNorm; fun_prop
  have h1 := scale_tendsto (logRatio_continuousOn hd hk hp hb hf) hM hs
  have h2 := (scaleMean_tendsto hd hk hp hb hf).mul_const (∫ x, score (d := d) x ∂cubeProb d)
  have h3 := (h1.sub h2).neg
  rw [zero_mul, sub_zero] at h3
  refine h3.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs'
  have hc : ContinuousOn (fun y => logRatio p (s • y)) (cube d) :=
    (logRatio_continuousOn hd hk hp hb hf).comp (by fun_prop)
      fun y hy => smul_mem_openCube hs'.1 hs'.2 hy
  have i1 : Integrable (fun x => score x * logRatio p (s • x)) (cubeProb d) :=
    integrable_cube (hs.mul hc)
  have i2 : Integrable (fun x : Vec d => (∫ y, logRatio p (s • y) ∂cubeProb d) * score x)
      (cubeProb d) := (integrable_cube hs).const_mul _
  rw [deltaOf, ← integral_const_mul, ← integral_sub i1 i2]
  refine congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x => ?_))
  simp only [scaleBase_eq hd hk hp hb hf hs'.1 hs'.2]
  ring

theorem marginal_mass : (∫ x, marginal p x) = 1 := by
  rw [← hp.mass, Measure.volume_eq_prod, integral_prod]
  · rfl
  · exact Integrable.of_integral_ne_zero (by
      rw [← Measure.volume_eq_prod, hp.mass]; exact one_ne_zero)

/-- The scaled law has the profile of the hypotheses of Section 2. -/
theorem scaleBase_profile {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
    EvenProfile (logRatio (scaleBase s p))
      ((∫ y, logRatio p (s • y) ∂cubeProb d) + (nearness p).toReal) s⁻¹ := by
  have hreg := scaleBase_regular hd hk hp hb hf h0 h1
  have hl : ∀ x ∈ box d s⁻¹, -((∫ y, logRatio p (s • y) ∂cubeProb d) + (nearness p).toReal) ≤
      logRatio (scaleBase s p) x := fun x hx => by
    rw [scaleBase_eq hd hk hp hb hf h0 h1]
    linarith [logRatio_lower hd hk hp hb hf ((smul_mem_openCube_iff h0).mpr hx)]
  refine hreg.profile ?_ hl
  -- a function of mean zero above `-e` has `e ≥ 0`
  have hc : ContinuousOn (logRatio (scaleBase s p)) (cube d) :=
    hreg.logRatio_continuous.mono (cube_subset_box hreg.one_lt)
  have hc' : ContinuousOn (fun y => logRatio p (s • y)) (cube d) :=
    (logRatio_continuousOn hd hk hp hb hf).comp (by fun_prop) fun y hy => smul_mem_openCube h0 h1 hy
  have hz : (∫ x, logRatio (scaleBase s p) x ∂cubeProb d) = 0 := by
    simp only [scaleBase_eq hd hk hp hb hf h0 h1]
    rw [integral_sub (integrable_cube hc') (integrable_const _), integral_const, probReal_univ,
      one_smul, sub_self]
  have h3 := integral_mono_ae (integrable_const (-((∫ y, logRatio p (s • y) ∂cubeProb d) +
    (nearness p).toReal))) (integrable_cube hc)
    ((ae_mem_cube d).mono fun x hx => hl x (cube_subset_box hreg.one_lt hx))
  rw [hz, integral_const, probReal_univ, one_smul] at h3
  linarith

end Law

end CubeMarginal
