-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.SetupTools
public import CubeMarginal.Core.BaseDefs
public import CubeLocal.Proofs.Face.Approx

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace CubeMarginal

/-! # The base law as a tilted uniform law -/

theorem ae_mem_openCube (d : ℕ) : ∀ᵐ x ∂cubeProb d, x ∈ openCube d := by
  rw [cubeProb_eq_local]
  filter_upwards [CubeLocal.Face.ae_open_cube d] with x hx
  have hc : CubeLocal.cube d = Set.pi univ fun _ : Fin d => Icc (-1 : ℝ) 1 := by
    rw [← cube_eq_local]; ext y; simp only [cube, abs_le, mem_setOf_eq, mem_univ_pi, mem_Icc]
  have hi : x ∈ interior (CubeLocal.cube d) := mem_interior_iff_mem_nhds.mpr hx
  rw [hc, interior_pi_set finite_univ] at hi
  intro i
  have := hi i (mem_univ i)
  rw [interior_Icc] at this
  exact abs_lt.mpr this

variable {d k : ℕ} {p : Vec d × Vec k → ℝ}

theorem cubeProb_ac (d : ℕ) : volume.restrict (cube d) ≪ cubeProb d := by
  rw [cubeProb]
  exact Measure.absolutelyContinuous_smul (by simp)

theorem measurableSet_cube (d : ℕ) : MeasurableSet (cube d) := (isCompact_cube d).measurableSet

theorem integral_cubeProb (d : ℕ) (f : Vec d → ℝ) :
    (∫ x, f x ∂cubeProb d) = (2 ^ d)⁻¹ * ∫ x in cube d, f x := by
  rw [cubeProb, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_pow]
  simp

/-- The marginal density is the normalized exponential of the function `u`. -/
theorem marginal_ae_tilt (hp : EvenLogConcaveDensity p) (hb : CubeBase p) {u : Vec d → ℝ}
    (hu : ∀ x ∈ openCube d, logRatio p x = u x) (hm : (∫ x, marginal p x) = 1) :
    marginal p =ᵐ[volume] tiltDensity u := by
  set κ : ℝ := (2 ^ d)⁻¹ * Real.exp (∫ z, Real.log (relDensity p z) ∂cubeProb d) with hκ
  have hκ0 : 0 < κ := by positivity
  have h1 : marginal p =ᵐ[volume] (cube d).indicator fun x => κ * Real.exp (u x) := by
    have ho := (ae_restrict_iff' (measurableSet_cube d)).mp
      ((cubeProb_ac d).ae_le (ae_mem_openCube d))
    filter_upwards [hb.supported, ho] with x hx hx'
    by_cases hc : x ∈ cube d
    · have hpos := hb.positive x (hx' hc)
      rw [indicator_of_mem hc, ← hu x (hx' hc), logRatio, hκ, mul_assoc, ← Real.exp_add,
        add_sub_cancel, relDensity, Real.exp_log (by positivity),
        inv_mul_cancel_left₀ (by positivity)]
    · rw [hx hc, indicator_of_notMem hc]
  have h2 : κ * ∫ y in cube d, Real.exp (u y) = 1 := by
    rw [← hm, integral_congr_ae h1, integral_indicator (measurableSet_cube d), integral_const_mul]
  have h3 : κ = 1 / ∫ y in cube d, Real.exp (u y) :=
    eq_div_of_mul_eq (right_ne_zero_of_mul_eq_one h2) h2
  filter_upwards [h1] with x hx
  rw [hx, tiltDensity, h3]
  by_cases hc : x ∈ cube d
  · simp only [indicator_of_mem hc]; ring
  · simp only [indicator_of_notMem hc, zero_div]

theorem gap_congr {n : ℕ} {f g : Vec n → ℝ} (h : f =ᵐ[volume] g) : gap f = gap g := by
  have he : entropy f = entropy g := by
    unfold entropy
    exact congrArg Neg.neg (integral_congr_ae (h.mono fun x hx => by simp only [hx]))
  have hm : mean f = mean g := by
    funext i; exact integral_congr_ae (h.mono fun x hx => by simp only [hx])
  have hc : cov f = cov g := by
    ext i j
    simp only [cov, Matrix.of_apply, hm]
    exact integral_congr_ae (h.mono fun x hx => by simp only [hx])
  rw [gap, gap, he, hc]

/-- The base law has the density `e^u / E e^u` relative to the uniform probability. -/
theorem baseLaw_tilt {u : Vec d → ℝ} (h : marginal p =ᵐ[volume] tiltDensity u) :
    baseLaw p = (cubeProb d).withDensity fun x =>
      ENNReal.ofReal (Real.exp (u x) / ∫ y, Real.exp (u y) ∂cubeProb d) := by
  have h1 : baseLaw p = volume.withDensity fun x => ENNReal.ofReal (tiltDensity u x) :=
    withDensity_congr_ae (h.mono fun x hx => by simp only [hx])
  have h2 : (fun x => ENNReal.ofReal (tiltDensity u x)) = (cube d).indicator fun x =>
      ENNReal.ofReal (Real.exp (u x) / ∫ y in cube d, Real.exp (u y)) := by
    funext x
    by_cases hc : x ∈ cube d
    · simp only [tiltDensity, indicator_of_mem hc]
    · simp only [tiltDensity, indicator_of_notMem hc, zero_div, ENNReal.ofReal_zero]
  rw [h1, h2, withDensity_indicator (measurableSet_cube d), cubeProb, withDensity_smul_measure,
    ← withDensity_smul' _ _ (by simp)]
  congr 1
  funext x
  have h3 := integral_cubeProb d fun y => Real.exp (u y)
  rw [cubeProb] at h3
  rw [Pi.smul_apply, smul_eq_mul, h3,
    show ((2 : ℝ≥0∞) ^ d)⁻¹ = ENNReal.ofReal ((2 : ℝ) ^ d)⁻¹ by
      rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; simp,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]
  have : ((2 : ℝ) ^ d) ≠ 0 := by positivity
  field_simp

theorem integral_baseLaw {u : Vec d → ℝ} (h : marginal p =ᵐ[volume] tiltDensity u)
    (hu : AEMeasurable u (cubeProb d)) (f : Vec d → ℝ) :
    (∫ x, f x ∂baseLaw p) =
      (∫ x, Real.exp (u x) * f x ∂cubeProb d) / ∫ y, Real.exp (u y) ∂cubeProb d := by
  have hZ : 0 ≤ ∫ y, Real.exp (u y) ∂cubeProb d := integral_nonneg fun x => (Real.exp_pos _).le
  rw [baseLaw_tilt h, integral_withDensity_eq_integral_toReal_smul₀
    ((hu.exp.div_const _).ennreal_ofReal) (Eventually.of_forall fun x => ENNReal.ofReal_lt_top),
    ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ)]
  ring

theorem integrable_baseLaw {u : Vec d → ℝ} (h : marginal p =ᵐ[volume] tiltDensity u)
    (hu : ContinuousOn u (cube d)) {f : Vec d → ℝ} (hf : ContinuousOn f (cube d)) :
    Integrable f (baseLaw p) := by
  have hZ : 0 ≤ ∫ y, Real.exp (u y) ∂cubeProb d := integral_nonneg fun x => (Real.exp_pos _).le
  have hi : AEMeasurable u (cubeProb d) := (integrable_cube hu).aemeasurable
  rw [baseLaw_tilt h, integrable_withDensity_iff_integrable_smul₀'
    ((hi.exp.div_const _).ennreal_ofReal) (Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  have hc := integrable_cube ((hu.rexp.div_const (∫ y, Real.exp (u y) ∂cubeProb d)).mul hf)
  refine hc.congr (Eventually.of_forall fun x => ?_)
  simp only [smul_eq_mul, Pi.mul_apply]
  rw [ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hZ)]

/-- The entropy of a tilted uniform law. -/
theorem entropy_tilt {u : Vec d → ℝ} (h1 : Integrable (fun x => Real.exp (u x)) (cubeProb d))
    (h2 : Integrable (fun x => Real.exp (u x) * u x) (cubeProb d)) :
    entropy (tiltDensity u) = Real.log (2 ^ d) + Real.log (∫ x, Real.exp (u x) ∂cubeProb d) -
      (∫ x, Real.exp (u x) * u x ∂cubeProb d) / ∫ x, Real.exp (u x) ∂cubeProb d := by
  have hZ : 0 < ∫ x, Real.exp (u x) ∂cubeProb d := integral_exp_pos h1
  set Z := ∫ x, Real.exp (u x) ∂cubeProb d with hZd
  have hc : (∫ y in cube d, Real.exp (u y)) = 2 ^ d * Z := by
    rw [hZd, integral_cubeProb, mul_inv_cancel_left₀ (by positivity)]
  have he : (fun x => tiltDensity u x * Real.log (tiltDensity u x)) =
      (cube d).indicator fun x => (2 ^ d * Z)⁻¹ *
        (Real.exp (u x) * u x - Real.log (2 ^ d * Z) * Real.exp (u x)) := by
    funext x
    by_cases hx : x ∈ cube d
    · simp only [tiltDensity, indicator_of_mem hx, hc]
      rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp]
      ring
    · simp only [tiltDensity, indicator_of_notMem hx, zero_div, zero_mul]
  have hi := integral_cubeProb d fun x =>
    Real.exp (u x) * u x - Real.log (2 ^ d * Z) * Real.exp (u x)
  rw [integral_sub h2 (h1.const_mul _), integral_const_mul, ← hZd] at hi
  have hi' : (∫ x in cube d, (Real.exp (u x) * u x - Real.log (2 ^ d * Z) * Real.exp (u x))) =
      2 ^ d * ((∫ x, Real.exp (u x) * u x ∂cubeProb d) - Real.log (2 ^ d * Z) * Z) := by
    rw [hi, mul_inv_cancel_left₀ (by positivity)]
  rw [entropy, he, integral_indicator (measurableSet_cube d), integral_const_mul, hi',
    Real.log_mul (by positivity) hZ.ne']
  field_simp
  ring

/-! ### The function `Λ` -/

theorem Lam_nonneg {ε : ℝ} (h : 0 ≤ ε) : 0 ≤ Lam ε :=
  mul_nonneg h (by positivity)

theorem Lam_zero : Lam 0 = 0 := by simp [Lam]

theorem Lam_tendsto {a : ℝ} (ha : 0 ≤ a) : Tendsto Lam (𝓝[>] a) (𝓝 (Lam a)) := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [Lam_zero]
    have h1 : Tendsto (fun x : ℝ => Real.log x ^ 4 / x) atTop (𝓝 0) :=
      (Real.isLittleO_pow_log_id_atTop (n := 4)).tendsto_div_nhds_zero
    have h2 : Tendsto (fun x : ℝ => 2 / x) (𝓝[>] 0) atTop :=
      (tendsto_inv_nhdsGT_zero.const_mul_atTop two_pos).congr fun x => (div_eq_mul_inv _ _).symm
    have h3 := (h1.comp h2).const_mul 2
    rw [mul_zero] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have : (x : ℝ) ≠ 0 := ne_of_gt hx
    simp only [Function.comp, Lam]
    field_simp
  · refine ContinuousAt.tendsto ?_ |>.mono_left nhdsWithin_le_nhds
    unfold Lam
    have h2 : (2 / a : ℝ) ≠ 0 := by positivity
    exact continuousAt_id.mul (((continuousAt_const.div continuousAt_id ha.ne').log h2).pow 4)

end CubeMarginal
