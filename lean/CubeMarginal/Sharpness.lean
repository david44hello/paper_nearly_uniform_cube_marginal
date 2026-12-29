-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AllMain

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace CubeMarginal

/-! # The order of the main bound is best possible in the plane -/

/-! ### Integrals over one coordinate -/

private theorem mem_cube_one {x : Vec 1} : x ∈ cube 1 ↔ |x 0| ≤ 1 :=
  ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩

private theorem mem_openCube_one {x : Vec 1} : x ∈ openCube 1 ↔ |x 0| < 1 :=
  ⟨fun h => h 0, fun h i => by rw [Subsingleton.elim i 0]; exact h⟩

private theorem integral_vec_one (F : ℝ → ℝ) : (∫ y : Vec 1, F (y 0)) = ∫ t, F t := by
  have h := (volume_preserving_funUnique (Fin 1) ℝ).integral_comp' F
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_)) h
  exact congrArg F (congrArg y (Subsingleton.elim _ _))

private theorem integral_abs_cut (h : ℝ → ℝ) {a : ℝ} (ha : 0 ≤ a) :
    (∫ y : Vec 1, if |y 0| ≤ a then h |y 0| else 0) = 2 * ∫ t in (0 : ℝ)..a, h t := by
  refine (integral_vec_one fun t => if |t| ≤ a then h |t| else 0).trans ?_
  refine (integral_comp_abs (f := fun t => if t ≤ a then h t else 0)).trans ?_
  rw [intervalIntegral.integral_of_le ha]
  congr 1
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
  congr 1
  funext t
  by_cases h0 : 0 < t <;> by_cases h1 : t ≤ a <;> simp [indicator, h0, h1]

private theorem integral_cube_abs (h : ℝ → ℝ) :
    (∫ x, h |x 0| ∂cubeProb 1) = ∫ t in (0 : ℝ)..1, h t := by
  rw [integral_cubeProb, ← integral_indicator (measurableSet_cube 1)]
  have h1 : (cube 1).indicator (fun x : Vec 1 => h |x 0|) =
      fun x => if |x 0| ≤ 1 then h |x 0| else 0 := by
    funext x
    by_cases hx : |x 0| ≤ 1
    · rw [indicator_of_mem (mem_cube_one.mpr hx), ite_eq_left hx]
    · rw [indicator_of_notMem (fun h' => hx (mem_cube_one.mp h')), ite_eq_right hx]
  rw [h1, integral_abs_cut h zero_le_one, pow_one, inv_mul_cancel_left₀ two_ne_zero]

private theorem integral_odd {F : Vec 1 → ℝ} (h : ∀ y, F (-y) = -F y) : (∫ y, F y) = 0 := by
  have h1 := integral_neg_eq_self F volume
  simp only [h, integral_neg] at h1
  linarith

private theorem integral_snd_odd {F : Vec 1 × Vec 1 → ℝ} (h : ∀ x y, F (x, -y) = -F (x, y)) :
    (∫ z, F z) = 0 := by
  rw [Measure.volume_eq_prod]
  by_cases hi : Integrable F (volume.prod volume)
  · rw [integral_prod F hi]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun x => integral_odd (h x))
  · exact integral_undef hi

private theorem int_exp (a : ℝ) : (∫ t in (0 : ℝ)..a, Real.exp (-t)) = 1 - Real.exp (-a) := by
  have h (t : ℝ) : HasDerivAt (fun t => -Real.exp (-t)) (Real.exp (-t)) t :=
    ((hasDerivAt_neg' t).exp.neg).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    (Continuous.intervalIntegrable (by fun_prop) _ _), neg_zero, Real.exp_zero]
  ring

private theorem int_sq_exp (a : ℝ) : (∫ t in (0 : ℝ)..a, t ^ 2 * Real.exp (-t)) =
    2 - (a ^ 2 + 2 * a + 2) * Real.exp (-a) := by
  have h1 (t : ℝ) : HasDerivAt (fun t : ℝ => t ^ 2 + 2 * t + 2) (2 * t + 2) t :=
    (((hasDerivAt_pow 2 t).add ((hasDerivAt_id' t).const_mul 2)).add_const 2).congr_deriv
      (by norm_num)
  have h (t : ℝ) : HasDerivAt (fun t => -((t ^ 2 + 2 * t + 2) * Real.exp (-t)))
      (t ^ 2 * Real.exp (-t)) t :=
    (((h1 t).mul (hasDerivAt_neg' t).exp).neg).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    (Continuous.intervalIntegrable (by fun_prop) _ _), neg_zero, Real.exp_zero]
  ring

private theorem int_score : (∫ t in (0 : ℝ)..1, (3 * t ^ 2 - 1)) = 0 := by
  have h (t : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3 - t) (3 * t ^ 2 - 1) t :=
    ((hasDerivAt_pow 3 t).sub (hasDerivAt_id' t)).congr_deriv (by norm_num)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  norm_num

private theorem int_score_exp :
    (∫ t in (0 : ℝ)..1, (3 * t ^ 2 - 1) * Real.exp t) = 2 * Real.exp 1 - 5 := by
  have h1 (t : ℝ) : HasDerivAt (fun t : ℝ => 3 * t ^ 2 - 6 * t + 5) (6 * t - 6) t :=
    ((((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_id' t).const_mul 6)).add_const
      5).congr_deriv (by norm_num; ring)
  have h (t : ℝ) : HasDerivAt (fun t => (3 * t ^ 2 - 6 * t + 5) * Real.exp t)
      ((3 * t ^ 2 - 1) * Real.exp t) t :=
    ((h1 t).mul (Real.hasDerivAt_exp t)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
    (Continuous.intervalIntegrable (by fun_prop) _ _), Real.exp_zero]
  ring

/-! ### The profiles of the marginal and of the second moment -/

private def cutBase (R : ℝ) (x : Vec 1) : ℝ := 1 - Real.exp (-R) * Real.exp |x 0|

private def cutSecond (R : ℝ) (x : Vec 1) : ℝ :=
  2 - ((R - |x 0|) ^ 2 + 2 * (R - |x 0|) + 2) * (Real.exp (-R) * Real.exp |x 0|)

private def cutScore (x : Vec 1) : ℝ := 3 * |x 0| ^ 2 - 1

private theorem continuous_cutBase (R : ℝ) : Continuous (cutBase R) := by
  unfold cutBase; fun_prop

private theorem continuous_cutSecond (R : ℝ) : Continuous (cutSecond R) := by
  unfold cutSecond; fun_prop

private theorem continuous_cutScore : Continuous cutScore := by
  unfold cutScore; fun_prop

private theorem continuous_wt : Continuous fun x : Vec 1 => Real.exp |x 0| := by fun_prop

private theorem score_eq (x : Vec 1) : score x = cutScore x := by
  simp [score, sqNorm, cutScore, sq_abs]

private theorem mean_score : (∫ x, cutScore x ∂cubeProb 1) = 0 :=
  (integral_cube_abs fun t => 3 * t ^ 2 - 1).trans int_score

private theorem mean_score_wt :
    (∫ x, cutScore x * Real.exp |x 0| ∂cubeProb 1) = 2 * Real.exp 1 - 5 :=
  (integral_cube_abs fun t => (3 * t ^ 2 - 1) * Real.exp t).trans int_score_exp

private theorem cut_small {R : ℝ} (h : 1000 ≤ R) : 0 < Real.exp (-R) ∧
    Real.exp (-R) * R ^ 2 ≤ 1 / 100 ∧ Real.exp (-R) ≤ 1 / 10 ^ 7 := by
  have h1 := Real.pow_div_factorial_le_exp R (by linarith) 3
  have h2 : Real.exp (-R) * Real.exp R = 1 := by rw [← Real.exp_add]; simp
  have h0 := Real.exp_pos (-R)
  obtain ⟨D, hD⟩ : ∃ D, D = Real.exp (-R) := ⟨_, rfl⟩
  rw [← hD] at h0 h2 ⊢
  have h3 : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [h3] at h1
  have h4 : D * (R ^ 3 / 6) ≤ 1 := h2 ▸ mul_le_mul_of_nonneg_left h1 h0.le
  have h5 : 0 ≤ D * R ^ 2 := by positivity
  have h6 : D * R ^ 2 * 1000 ≤ D * R ^ 2 * R := mul_le_mul_of_nonneg_left h h5
  have h7 : D * R ^ 2 ≤ 6 / 1000 := by nlinarith
  have h8 : (1000 : ℝ) ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (by norm_num) h 2
  have h9 : D * 1000 ^ 2 ≤ D * R ^ 2 := mul_le_mul_of_nonneg_left h8 h0.le
  exact ⟨h0, by linarith, by norm_num at h9 ⊢; linarith⟩

private theorem wt_bounds {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : 1 ≤ Real.exp t ∧ Real.exp t ≤ 3 :=
  ⟨Real.one_le_exp h0, (Real.exp_le_exp.mpr h1).trans (by linarith [Real.exp_one_lt_d9])⟩

variable {R : ℝ} {x : Vec 1}

private theorem base_pt (h : 1000 ≤ R) (hx : |x 0| ≤ 1) :
    1 - 3 * Real.exp (-R) ≤ cutBase R x ∧ cutBase R x ≤ 1 ∧ 1 / 2 ≤ cutBase R x := by
  obtain ⟨h1, -, h3⟩ := cut_small h
  obtain ⟨h4, h5⟩ := wt_bounds (abs_nonneg (x 0)) hx
  have h6 : Real.exp (-R) * Real.exp |x 0| ≤ Real.exp (-R) * 3 :=
    mul_le_mul_of_nonneg_left h5 h1.le
  have h7 : 0 ≤ Real.exp (-R) * Real.exp |x 0| := by positivity
  unfold cutBase
  norm_num at h3
  exact ⟨by linarith, by linarith, by linarith⟩

private theorem second_pt (h : 1000 ≤ R) (hx : |x 0| ≤ 1) :
    cutBase R x ≤ cutSecond R x ∧ cutSecond R x ≤ 2 * cutBase R x := by
  obtain ⟨h1, h2, h3⟩ := cut_small h
  have h0 := abs_nonneg (x 0)
  obtain ⟨h4, h5⟩ := wt_bounds h0 hx
  have h6 : Real.exp (-R) * Real.exp |x 0| ≤ Real.exp (-R) * 3 :=
    mul_le_mul_of_nonneg_left h5 h1.le
  have h7 : 0 ≤ Real.exp (-R) * Real.exp |x 0| := by positivity
  unfold cutBase cutSecond
  generalize Real.exp (-R) * Real.exp |x 0| = u at *
  generalize Real.exp (-R) = D at *
  generalize |x 0| = t at *
  have h8 : (R - t) ^ 2 + 2 * (R - t) + 1 ≤ 2 * R ^ 2 := by nlinarith
  have h9 : 0 ≤ (R - t) ^ 2 + 2 * (R - t) := by
    have : 0 ≤ R - t := by linarith
    positivity
  have h10 : ((R - t) ^ 2 + 2 * (R - t) + 1) * u ≤ 2 * R ^ 2 * (D * 3) :=
    mul_le_mul h8 h6 h7 (by positivity)
  have h11 : 0 ≤ ((R - t) ^ 2 + 2 * (R - t)) * u := mul_nonneg h9 h7
  constructor <;> nlinarith

private theorem neglog_pt (h : 1000 ≤ R) (hx : |x 0| ≤ 1) :
    Real.log (cutBase R x) ≤ 0 ∧
    Real.exp (-R) * Real.exp |x 0| ≤ -Real.log (cutBase R x) ∧
    -Real.log (cutBase R x) ≤ Real.exp (-R) * Real.exp |x 0| + 20 * Real.exp (-R) ^ 2 ∧
    -Real.log (cutBase R x) ≤ 4 * Real.exp (-R) := by
  obtain ⟨h1, h2, h3⟩ := cut_small h
  obtain ⟨-, b2, b3⟩ := base_pt h hx
  obtain ⟨h4, h5⟩ := wt_bounds (abs_nonneg (x 0)) hx
  have h6 : Real.exp (-R) * Real.exp |x 0| ≤ Real.exp (-R) * 3 :=
    mul_le_mul_of_nonneg_left h5 h1.le
  have h7 : 0 ≤ Real.exp (-R) * Real.exp |x 0| := by positivity
  have hb : 0 < cutBase R x := by linarith
  have k1 := Real.log_le_sub_one_of_pos hb
  have k2 := Real.one_sub_inv_le_log_of_pos hb
  have k3 : (cutBase R x)⁻¹ * cutBase R x = 1 := inv_mul_cancel₀ hb.ne'
  have k5 : 0 < (cutBase R x)⁻¹ := inv_pos.mpr hb
  have k4 : cutBase R x = 1 - Real.exp (-R) * Real.exp |x 0| := rfl
  generalize Real.log (cutBase R x) = l at *
  generalize (cutBase R x)⁻¹ = b' at *
  generalize cutBase R x = b at *
  generalize Real.exp (-R) * Real.exp |x 0| = u at *
  generalize Real.exp (-R) = D at *
  norm_num at h3
  have k6 : b' ≤ 1 + u + 2 * u ^ 2 := by
    have : 1 ≤ (1 + u + 2 * u ^ 2) * b := by
      rw [k4]
      have : 0 ≤ u ^ 2 * (1 - 2 * u) := mul_nonneg (sq_nonneg _) (by linarith)
      nlinarith
    have h' : b' * 1 ≤ b' * ((1 + u + 2 * u ^ 2) * b) := mul_le_mul_of_nonneg_left this k5.le
    have : b' * ((1 + u + 2 * u ^ 2) * b) = (1 + u + 2 * u ^ 2) * (b' * b) := by ring
    rw [this, k3] at h'
    linarith
  have k7 : u ^ 2 ≤ (D * 3) ^ 2 := pow_le_pow_left₀ h7 h6 2
  have k8 : D ^ 2 ≤ D * (1 / 100) := by nlinarith
  refine ⟨by linarith, by linarith, by nlinarith, by nlinarith⟩

/-! ### Integrals over the cube -/

private theorem cube_mono {f g : Vec 1 → ℝ} (hf : ContinuousOn f (cube 1))
    (hg : ContinuousOn g (cube 1)) (h : ∀ x : Vec 1, |x 0| ≤ 1 → f x ≤ g x) :
    (∫ x, f x ∂cubeProb 1) ≤ ∫ x, g x ∂cubeProb 1 :=
  integral_mono_ae (integrable_cube hf) (integrable_cube hg)
    ((ae_mem_cube 1).mono fun x hx => h x (mem_cube_one.mp hx))

private theorem cube_const (c : ℝ) : (∫ _x, c ∂cubeProb 1) = c := by simp

private def cutMass (R : ℝ) : ℝ := ∫ x, cutBase R x ∂cubeProb 1

private theorem mass_bounds (h : 1000 ≤ R) : 1 / 2 ≤ cutMass R ∧ cutMass R ≤ 1 := by
  constructor
  · have := cube_mono (f := fun _ => 1 / 2) continuousOn_const (continuous_cutBase R).continuousOn
      fun x hx => (base_pt h hx).2.2
    rwa [cube_const] at this
  · have := cube_mono (g := fun _ => 1) (continuous_cutBase R).continuousOn continuousOn_const
      fun x hx => (base_pt h hx).2.1
    rwa [cube_const] at this

private theorem continuousOn_logBase (h : 1000 ≤ R) :
    ContinuousOn (fun x => Real.log (cutBase R x)) (cube 1) :=
  (continuous_cutBase R).continuousOn.log fun x hx => by
    linarith [(base_pt h (mem_cube_one.mp hx)).2.2]

private theorem mean_score_base (R : ℝ) : (∫ x, cutScore x * cutBase R x ∂cubeProb 1) =
    -(Real.exp (-R) * (2 * Real.exp 1 - 5)) := by
  have i1 : Integrable (fun x => cutScore x) (cubeProb 1) :=
    integrable_cube continuous_cutScore.continuousOn
  have i2 : Integrable (fun x => cutScore x * Real.exp |x 0|) (cubeProb 1) :=
    integrable_cube (continuous_cutScore.mul continuous_wt).continuousOn
  have e : (fun x => cutScore x * cutBase R x) =
      fun x => cutScore x - Real.exp (-R) * (cutScore x * Real.exp |x 0|) := by
    funext x; unfold cutBase; ring
  rw [e, integral_sub i1 (i2.const_mul _), integral_const_mul, mean_score, mean_score_wt]
  ring

private theorem kappa_bounds : 43 / 100 ≤ 2 * Real.exp 1 - 5 ∧ 2 * Real.exp 1 - 5 ≤ 1 := by
  constructor <;> linarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9]

/-! ### The planar weight -/

private def cutSet (R : ℝ) : Set (Vec 1 × Vec 1) := {z | |z.1 0| ≤ 1 ∧ |z.2 0| ≤ R - |z.1 0|}

private theorem cutRaw_mem {z : Vec 1 × Vec 1} (hz : z ∈ cutSet R) :
    cutRaw R z = Real.exp (-|z.2 0|) := ite_eq_left hz

private theorem cutRaw_notMem {z : Vec 1 × Vec 1} (hz : z ∉ cutSet R) : cutRaw R z = 0 :=
  ite_eq_right hz

private theorem cutRaw_nonneg (z : Vec 1 × Vec 1) : 0 ≤ cutRaw R z := by
  unfold cutRaw; split_ifs <;> positivity

private theorem cutSet_compact (R : ℝ) : IsCompact (cutSet R) := by
  have h1 : IsClosed {z : Vec 1 × Vec 1 | |z.1 0| ≤ 1} :=
    isClosed_le (by fun_prop) continuous_const
  have h2 : IsClosed {z : Vec 1 × Vec 1 | |z.2 0| ≤ R - |z.1 0|} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hc : IsClosed (cutSet R) := h1.inter h2
  refine (isCompact_closedBall (0 : Vec 1 × Vec 1) (1 + |R|)).of_isClosed_subset hc fun z hz => ?_
  have h0 : 0 ≤ 1 + |R| := by positivity
  rw [mem_closedBall_zero_iff, Prod.norm_def]
  refine max_le ((pi_norm_le_iff_of_nonneg h0).mpr fun i => ?_)
    ((pi_norm_le_iff_of_nonneg h0).mpr fun i => ?_)
  · rw [Subsingleton.elim i 0, Real.norm_eq_abs]
    linarith [hz.1, abs_nonneg R]
  · rw [Subsingleton.elim i 0, Real.norm_eq_abs]
    linarith [hz.2, abs_nonneg (z.1 0), le_abs_self R]

private theorem mul_cutRaw (R : ℝ) (φ : Vec 1 × Vec 1 → ℝ) : (fun z => φ z * cutRaw R z) =
    (cutSet R).indicator fun z => φ z * Real.exp (-|z.2 0|) := by
  funext z
  by_cases hz : z ∈ cutSet R
  · rw [indicator_of_mem hz, cutRaw_mem hz]
  · rw [indicator_of_notMem hz, cutRaw_notMem hz, mul_zero]

private theorem integrable_cut (R : ℝ) {φ : Vec 1 × Vec 1 → ℝ} (hφ : Continuous φ) :
    Integrable (fun z => φ z * cutRaw R z) (volume.prod volume) := by
  have hc : Continuous fun z : Vec 1 × Vec 1 => φ z * Real.exp (-|z.2 0|) := by fun_prop
  rw [mul_cutRaw, integrable_indicator_iff (cutSet_compact R).measurableSet]
  exact hc.continuousOn.integrableOn_compact (cutSet_compact R)

private theorem measurable_cutRaw (R : ℝ) : Measurable (cutRaw R) := by
  have h := mul_cutRaw R fun _ => 1
  simp only [one_mul] at h
  have hc : Continuous fun z : Vec 1 × Vec 1 => Real.exp (-|z.2 0|) := by fun_prop
  have h' : cutRaw R = (cutSet R).indicator fun z => Real.exp (-|z.2 0|) := h
  rw [h']
  exact hc.measurable.indicator (cutSet_compact R).measurableSet

private theorem cutRaw_out (hx : ¬|x 0| ≤ 1) (y : Vec 1) : cutRaw R (x, y) = 0 :=
  ite_eq_right fun h => hx h.1

private theorem cutRaw_in (hx : |x 0| ≤ 1) (y : Vec 1) :
    cutRaw R (x, y) = if |y 0| ≤ R - |x 0| then Real.exp (-|y 0|) else 0 := by
  simp only [cutRaw, hx, true_and]

private theorem exp_split (R t : ℝ) : Real.exp (-(R - t)) = Real.exp (-R) * Real.exp t := by
  rw [← Real.exp_add]; congr 1; ring

private theorem raw_mass (h : 1000 ≤ R) (hx : |x 0| ≤ 1) :
    (∫ y, cutRaw R (x, y)) = 2 * cutBase R x := by
  simp only [cutRaw_in hx]
  refine (integral_abs_cut (fun t => Real.exp (-t)) (by linarith)).trans ?_
  rw [int_exp, exp_split, cutBase]

private theorem raw_second (h : 1000 ≤ R) (hx : |x 0| ≤ 1) :
    (∫ y : Vec 1, y 0 ^ 2 * cutRaw R (x, y)) = 2 * cutSecond R x := by
  have e : (fun y : Vec 1 => y 0 ^ 2 * cutRaw R (x, y)) =
      fun y => if |y 0| ≤ R - |x 0| then |y 0| ^ 2 * Real.exp (-|y 0|) else 0 := by
    funext y
    rw [cutRaw_in hx, sq_abs]
    split_ifs <;> simp
  rw [e]
  refine (integral_abs_cut (fun t => t ^ 2 * Real.exp (-t)) (by linarith)).trans ?_
  rw [int_sq_exp, exp_split, cutSecond]

private theorem fubini_cut {φ : Vec 1 × Vec 1 → ℝ} (hφ : Continuous φ) {g : Vec 1 → ℝ}
    (hg : ∀ x : Vec 1, |x 0| ≤ 1 → (∫ y, φ (x, y) * cutRaw R (x, y)) = 2 * g x) :
    (∫ z, φ z * cutRaw R z) = 4 * ∫ x, g x ∂cubeProb 1 := by
  have h1 : (∫ z, φ z * cutRaw R z) = ∫ x, ∫ y, φ (x, y) * cutRaw R (x, y) :=
    integral_prod _ (integrable_cut R hφ)
  have h2 : (fun x => ∫ y, φ (x, y) * cutRaw R (x, y)) = (cube 1).indicator fun x => 2 * g x := by
    funext x
    by_cases hx : |x 0| ≤ 1
    · rw [indicator_of_mem (mem_cube_one.mpr hx), hg x hx]
    · rw [indicator_of_notMem fun h' => hx (mem_cube_one.mp h')]
      simp only [cutRaw_out hx, mul_zero, integral_zero]
  rw [h1, h2, integral_indicator (measurableSet_cube 1), integral_const_mul, integral_cubeProb]
  ring

private theorem raw_total (h : 1000 ≤ R) : (∫ z, cutRaw R z) = 4 * cutMass R := by
  have := fubini_cut (R := R) (φ := fun _ => 1) (g := cutBase R) continuous_const fun x hx => by
    simp only [one_mul]; exact raw_mass h hx
  simp only [one_mul] at this
  exact this

private theorem raw_total_second (h : 1000 ≤ R) : (∫ z : Vec 1 × Vec 1, z.2 0 ^ 2 * cutRaw R z) =
    4 * ∫ x, cutSecond R x ∂cubeProb 1 :=
  fubini_cut (φ := fun z => z.2 0 ^ 2) (by fun_prop) fun _ hx => raw_second h hx

/-! ### The density -/

private theorem raw_pos (h : 1000 ≤ R) : 0 < ∫ z, cutRaw R z := by
  rw [raw_total h]; linarith [(mass_bounds h).1]

private theorem abs_combo {a b t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    |(1 - t) * a + t * b| ≤ (1 - t) * |a| + t * |b| := by
  refine (abs_add_le _ _).trans (le_of_eq ?_)
  rw [abs_mul, abs_mul, abs_of_pos h0, abs_of_pos (sub_pos.mpr h1)]

private theorem cut_logConcave (h : 1000 ≤ R) : LogConcave (cutDensity R) := by
  have hZ := raw_pos h
  have hn (z : Vec 1 × Vec 1) : 0 ≤ cutDensity R z := div_nonneg (cutRaw_nonneg z) hZ.le
  have h0' {z : Vec 1 × Vec 1} (hz : z ∉ cutSet R) : cutDensity R z = 0 := by
    rw [cutDensity, cutRaw_notMem hz, zero_div]
  have e {z : Vec 1 × Vec 1} (hz : z ∈ cutSet R) :
      cutDensity R z = Real.exp (-|z.2 0| - Real.log (∫ w, cutRaw R w)) := by
    rw [cutDensity, cutRaw_mem hz, Real.exp_sub, Real.exp_log hZ]
  intro z z' t h0 h1
  by_cases hz : z ∈ cutSet R
  · by_cases hz' : z' ∈ cutSet R
    · have a1 : |((1 - t) • z + t • z').1 0| ≤ (1 - t) * |z.1 0| + t * |z'.1 0| := abs_combo h0 h1
      have a2 : |((1 - t) • z + t • z').2 0| ≤ (1 - t) * |z.2 0| + t * |z'.2 0| := abs_combo h0 h1
      have h1' : 0 ≤ 1 - t := by linarith
      have b1 := mul_nonneg h1' (sub_nonneg.mpr hz.1)
      have b2 := mul_nonneg h0.le (sub_nonneg.mpr hz'.1)
      have b3 := mul_nonneg h1' (sub_nonneg.mpr hz.2)
      have b4 := mul_nonneg h0.le (sub_nonneg.mpr hz'.2)
      have hm : (1 - t) • z + t • z' ∈ cutSet R :=
        ⟨a1.trans (by linarith), a2.trans (by linarith)⟩
      rw [e hz, e hz', e hm, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      linarith
    · rw [h0' hz', Real.zero_rpow h0.ne', mul_zero]; exact hn _
  · rw [h0' hz, Real.zero_rpow (by linarith : (1 - t) ≠ 0), zero_mul]; exact hn _

private theorem cut_density (h : 1000 ≤ R) : EvenLogConcaveDensity (cutDensity R) where
  nonneg z := div_nonneg (cutRaw_nonneg z) (raw_pos h).le
  measurable := (measurable_cutRaw R).div_const _
  logConcave := cut_logConcave h
  even z := by simp only [cutDensity, cutRaw, Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, abs_neg]
  mass := by
    simp only [cutDensity]
    rw [integral_div, div_self (raw_pos h).ne']

private theorem cut_snd (R : ℝ) (x y : Vec 1) : cutDensity R (x, -y) = cutDensity R (x, y) := by
  simp only [cutDensity, cutRaw, Pi.neg_apply, abs_neg]

private theorem cut_marginal (h : 1000 ≤ R) : marginal (cutDensity R) =
    fun x => if |x 0| ≤ 1 then cutBase R x / (2 * cutMass R) else 0 := by
  funext x
  have h1 := (mass_bounds h).1
  simp only [marginal, cutDensity]
  rw [integral_div, raw_total h]
  split_ifs with hx
  · rw [raw_mass h hx]
    have : cutMass R ≠ 0 := by linarith
    field_simp
    ring
  · simp only [cutRaw_out hx, integral_zero, zero_div]

private theorem cut_marginal_in (h : 1000 ≤ R) (hx : |x 0| ≤ 1) :
    marginal (cutDensity R) x = cutBase R x / (2 * cutMass R) := by
  rw [cut_marginal h]; exact ite_eq_left hx

private theorem cut_relDensity (h : 1000 ≤ R) (hx : |x 0| ≤ 1) :
    Real.log (relDensity (cutDensity R) x) = Real.log (cutBase R x) - Real.log (cutMass R) := by
  have h1 := (mass_bounds h).1
  have h2 := (base_pt h hx).2.2
  have h3 : cutMass R ≠ 0 := by linarith
  rw [relDensity, cut_marginal_in h hx, ← Real.log_div (by linarith) h3]
  congr 1
  field_simp

private theorem cut_base (h : 1000 ≤ R) : CubeBase (cutDensity R) where
  supported := Eventually.of_forall fun x hx => by
    rw [cut_marginal h]; exact ite_eq_right fun h' => hx (mem_cube_one.mpr h')
  positive x hx := by
    have hx' : |x 0| ≤ 1 := (mem_openCube_one.mp hx).le
    rw [cut_marginal_in h hx']
    have h1 := (mass_bounds h).1
    have h2 := (base_pt h hx').2.2
    exact div_pos (by linarith) (by linarith)
  logIntegrable :=
    (integrable_cube ((continuousOn_logBase h).sub continuousOn_const)).congr
      ((ae_mem_cube 1).mono fun x hx => (cut_relDensity h (mem_cube_one.mp hx)).symm)

private theorem cut_logRatio (h : 1000 ≤ R) (hx : |x 0| ≤ 1) : logRatio (cutDensity R) x =
    Real.log (cutBase R x) - ∫ z, Real.log (cutBase R z) ∂cubeProb 1 := by
  have h1 : (∫ z, Real.log (relDensity (cutDensity R) z) ∂cubeProb 1) =
      ∫ z, (Real.log (cutBase R z) - Real.log (cutMass R)) ∂cubeProb 1 :=
    integral_congr_ae ((ae_mem_cube 1).mono fun x hx => cut_relDensity h (mem_cube_one.mp hx))
  rw [logRatio, h1, cut_relDensity h hx,
    integral_sub (integrable_cube (continuousOn_logBase h)) (integrable_const _), cube_const]
  ring

/-! ### The numbers `ε` and `Δ` -/

private theorem cut_nearness (h : 1000 ≤ R) : ∃ e : ℝ, nearness (cutDensity R) = (e : EReal) ∧
    (∀ x : Vec 1, |x 0| < 1 → -logRatio (cutDensity R) x ≤ e) ∧ e ≤ 4 * Real.exp (-R) := by
  have hm : (∫ z, Real.log (cutBase R z) ∂cubeProb 1) ≤ 0 := by
    have := cube_mono (g := fun _ => 0) (continuousOn_logBase h) continuousOn_const
      fun x hx => (neglog_pt h hx).1
    rwa [cube_const] at this
  have h1 : nearness (cutDensity R) ≤ ((4 * Real.exp (-R) : ℝ) : EReal) := by
    refine iSup₂_le fun x hx => EReal.coe_le_coe_iff.mpr ?_
    have hx' : |x 0| ≤ 1 := (mem_openCube_one.mp hx).le
    rw [cut_logRatio h hx']
    linarith [(neglog_pt h hx').2.2.2]
  have h2 (x : Vec 1) (hx : |x 0| < 1) :
      ((-logRatio (cutDensity R) x : ℝ) : EReal) ≤ nearness (cutDensity R) :=
    le_iSup₂ (f := fun (x : Vec 1) (_ : x ∈ openCube 1) =>
      ((-logRatio (cutDensity R) x : ℝ) : EReal)) x (mem_openCube_one.mpr hx)
  have h3 : nearness (cutDensity R) ≠ ⊤ := fun ht => by
    rw [ht] at h1; exact absurd (top_le_iff.mp h1) (EReal.coe_ne_top _)
  have h4 : nearness (cutDensity R) ≠ ⊥ := fun ht => by
    have := h2 0 (by simp)
    rw [ht] at this; exact absurd (le_bot_iff.mp this) (EReal.coe_ne_bot _)
  have h5 := EReal.coe_toReal h3 h4
  refine ⟨(nearness (cutDensity R)).toReal, h5.symm, fun x hx => ?_, ?_⟩
  · have := h2 x hx
    rw [← h5] at this
    exact EReal.coe_le_coe_iff.mp this
  · rw [← h5] at h1
    exact EReal.coe_le_coe_iff.mp h1

private theorem cut_delta_eq (h : 1000 ≤ R) : Delta (cutDensity R) =
    -∫ x, cutScore x * Real.log (cutBase R x) ∂cubeProb 1 := by
  have i1 : Integrable (fun x => cutScore x * Real.log (cutBase R x)) (cubeProb 1) :=
    integrable_cube (continuous_cutScore.continuousOn.mul (continuousOn_logBase h))
  have i2 : Integrable (fun x => cutScore x) (cubeProb 1) :=
    integrable_cube continuous_cutScore.continuousOn
  have e : (∫ x, score x * logRatio (cutDensity R) x ∂cubeProb 1) =
      ∫ x, (cutScore x * Real.log (cutBase R x) -
        cutScore x * ∫ z, Real.log (cutBase R z) ∂cubeProb 1) ∂cubeProb 1 := by
    refine integral_congr_ae ((ae_mem_cube 1).mono fun x hx => ?_)
    simp only [cut_logRatio h (mem_cube_one.mp hx), score_eq]
    ring
  rw [Delta, e, integral_sub i1 (i2.mul_const _), integral_mul_const, mean_score, zero_mul,
    sub_zero]

private theorem cut_delta_lower (h : 1000 ≤ R) :
    Real.exp (-R) / 5 ≤ Delta (cutDensity R) := by
  obtain ⟨h1, -, h3⟩ := cut_small h
  have i2 : Integrable (fun x => cutScore x * Real.exp |x 0|) (cubeProb 1) :=
    integrable_cube (continuous_cutScore.mul continuous_wt).continuousOn
  have h4 := cube_mono (f := fun x => Real.exp (-R) * (cutScore x * Real.exp |x 0|) -
      40 * Real.exp (-R) ^ 2) (g := fun x => -(cutScore x * Real.log (cutBase R x)))
    (((continuous_cutScore.mul continuous_wt).const_mul _).sub continuous_const).continuousOn
    (continuous_cutScore.continuousOn.mul (continuousOn_logBase h)).neg fun x hx => by
      obtain ⟨-, n1, n2, -⟩ := neglog_pt h hx
      have s0 : 0 ≤ |x 0| ^ 2 := by positivity
      have s1 : |x 0| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx
      unfold cutScore
      generalize |x 0| ^ 2 = q at *
      generalize Real.exp |x 0| = w at *
      generalize Real.log (cutBase R x) = l at *
      generalize Real.exp (-R) = D at *
      have p1 : 0 ≤ (3 * q) * (-l - D * w) := mul_nonneg (by linarith) (by linarith)
      nlinarith [sq_nonneg D]
  rw [integral_sub (i2.const_mul _) (integrable_const _), integral_const_mul, mean_score_wt,
    cube_const, integral_neg] at h4
  rw [cut_delta_eq h]
  have h5 := kappa_bounds.1
  have h6 : Real.exp (-R) * (43 / 100) ≤ Real.exp (-R) * (2 * Real.exp 1 - 5) :=
    mul_le_mul_of_nonneg_left h5 h1.le
  have h7 : Real.exp (-R) ^ 2 ≤ Real.exp (-R) * (1 / 10 ^ 7) := by
    rw [sq]; exact mul_le_mul_of_nonneg_left h3 h1.le
  norm_num at h7
  linarith

private theorem cut_delta_upper (h : 1000 ≤ R) {e : ℝ}
    (he : ∀ x : Vec 1, |x 0| < 1 → -logRatio (cutDensity R) x ≤ e) :
    Delta (cutDensity R) ≤ e := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ z, Real.log (cutBase R z) ∂cubeProb 1 := ⟨_, rfl⟩
  have i1 : Integrable (fun x => cutScore x * Real.log (cutBase R x)) (cubeProb 1) :=
    integrable_cube (continuous_cutScore.continuousOn.mul (continuousOn_logBase h))
  have i2 : Integrable (fun x => cutScore x) (cubeProb 1) :=
    integrable_cube continuous_cutScore.continuousOn
  have i3 : Integrable (fun x => Real.log (cutBase R x)) (cubeProb 1) :=
    integrable_cube (continuousOn_logBase h)
  have i4 : Integrable (fun x => (e - m) * cutScore x) (cubeProb 1) := i2.const_mul _
  have i5 : Integrable (fun x => (e - m) * cutScore x + (e - m)) (cubeProb 1) :=
    i4.add (integrable_const _)
  have i6 : Integrable (fun x => (e - m) * cutScore x + (e - m) + Real.log (cutBase R x))
    (cubeProb 1) := i5.add i3
  have i7 : Integrable (fun x => (e - m) * cutScore x + (e - m) + Real.log (cutBase R x) +
    cutScore x * Real.log (cutBase R x)) (cubeProb 1) := i6.add i1
  have h1 : 0 ≤ ∫ x, ((e - m) * cutScore x + (e - m) + Real.log (cutBase R x) +
      cutScore x * Real.log (cutBase R x)) ∂cubeProb 1 := by
    refine integral_nonneg_of_ae ((ae_mem_openCube 1).mono fun x hx => ?_)
    have hx' := mem_openCube_one.mp hx
    have h2 := he x hx'
    rw [cut_logRatio h hx'.le, ← hm] at h2
    have h3 : 0 ≤ (cutScore x + 1) * (e - m + Real.log (cutBase R x)) :=
      mul_nonneg (by unfold cutScore; have := sq_nonneg |x 0|; linarith) (by linarith)
    change 0 ≤ (e - m) * cutScore x + (e - m) + Real.log (cutBase R x) +
      cutScore x * Real.log (cutBase R x)
    linarith
  rw [integral_add i6 i1, integral_add i5 i3, integral_add i4 (integrable_const _),
    integral_const_mul, mean_score, cube_const, ← hm] at h1
  rw [cut_delta_eq h]
  linarith

/-! ### The gap of the marginal -/

private theorem exp_logBase (h : 1000 ≤ R) (hx : |x 0| ≤ 1) :
    Real.exp (Real.log (cutBase R x)) = cutBase R x :=
  Real.exp_log (by linarith [(base_pt h hx).2.2])

private theorem integral_exp_logBase (h : 1000 ≤ R) (f : Vec 1 → ℝ) :
    (∫ x, Real.exp (Real.log (cutBase R x)) * f x ∂cubeProb 1) =
      ∫ x, cutBase R x * f x ∂cubeProb 1 :=
  integral_congr_ae ((ae_mem_cube 1).mono fun x hx => by
    simp only [exp_logBase h (mem_cube_one.mp hx)])

private theorem integral_exp_logBase' (h : 1000 ≤ R) :
    (∫ x, Real.exp (Real.log (cutBase R x)) ∂cubeProb 1) = cutMass R :=
  integral_congr_ae ((ae_mem_cube 1).mono fun x hx => by
    simp only [exp_logBase h (mem_cube_one.mp hx)])

private theorem cut_tilt (h : 1000 ≤ R) :
    marginal (cutDensity R) = tiltDensity fun x => Real.log (cutBase R x) := by
  have h1 := integral_cubeProb 1 fun x => Real.exp (Real.log (cutBase R x))
  rw [integral_exp_logBase' h] at h1
  have h2 : (∫ x in cube 1, Real.exp (Real.log (cutBase R x))) = 2 * cutMass R := by
    rw [h1, pow_one, mul_inv_cancel_left₀ two_ne_zero]
  rw [cut_marginal h]
  funext x
  rw [tiltDensity, h2]
  by_cases hx : |x 0| ≤ 1
  · rw [ite_eq_left hx, indicator_of_mem (mem_cube_one.mpr hx), exp_logBase h hx]
  · rw [ite_eq_right hx, indicator_of_notMem fun h' => hx (mem_cube_one.mp h'), zero_div]

private theorem cut_entropy (h : 1000 ≤ R) : entropy (marginal (cutDensity R)) ≤ Real.log 2 := by
  have hA := mass_bounds h
  have hA0 : 0 < cutMass R := by linarith
  have i1 : Integrable (fun x => Real.exp (Real.log (cutBase R x))) (cubeProb 1) :=
    integrable_cube (continuousOn_logBase h).rexp
  have i2 : Integrable (fun x => Real.exp (Real.log (cutBase R x)) * Real.log (cutBase R x))
      (cubeProb 1) :=
    integrable_cube ((continuousOn_logBase h).rexp.mul (continuousOn_logBase h))
  rw [cut_tilt h, entropy_tilt i1 i2, integral_exp_logBase' h,
    integral_exp_logBase h fun x => Real.log (cutBase R x), pow_one]
  have j1 : Integrable (fun x => cutBase R x) (cubeProb 1) :=
    integrable_cube (continuous_cutBase R).continuousOn
  have h1 := cube_mono (f := fun x => (Real.log (cutMass R) + 1) * cutBase R x - cutMass R)
    (g := fun x => cutBase R x * Real.log (cutBase R x))
    (((continuous_cutBase R).const_mul _).sub continuous_const).continuousOn
    ((continuous_cutBase R).continuousOn.mul (continuousOn_logBase h)) fun x hx => by
      have hb : 0 < cutBase R x := by linarith [(base_pt h hx).2.2]
      have h2 := Real.log_le_sub_one_of_pos (div_pos hA0 hb)
      rw [Real.log_div hA0.ne' hb.ne'] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hb.le
      have h4 : cutBase R x * (cutMass R / cutBase R x - 1) = cutMass R - cutBase R x := by
        field_simp
      rw [h4] at h3
      linarith
  rw [integral_sub (j1.const_mul _) (integrable_const _), integral_const_mul, cube_const] at h1
  change (Real.log (cutMass R) + 1) * cutMass R - cutMass R ≤ _ at h1
  have h5 : Real.log (cutMass R) ≤
      (∫ x, cutBase R x * Real.log (cutBase R x) ∂cubeProb 1) / cutMass R := by
    rw [le_div_iff₀ hA0]; linarith
  linarith

private theorem cut_cov (h : 1000 ≤ R) : cov (marginal (cutDensity R)) 0 0 =
    (1 - Real.exp (-R) * (2 * Real.exp 1 - 5) / cutMass R) / 3 := by
  have hA := mass_bounds h
  have hA0 : cutMass R ≠ 0 := by linarith
  have h1 : mean (marginal (cutDensity R)) 0 = 0 := by
    rw [mean, cut_marginal h]
    refine integral_odd fun x => ?_
    simp only [Pi.neg_apply, abs_neg, cutBase]
    ring
  have i1 : Integrable (fun x => cutScore x * cutBase R x) (cubeProb 1) :=
    integrable_cube (continuous_cutScore.mul (continuous_cutBase R)).continuousOn
  have i2 : Integrable (fun x => cutBase R x) (cubeProb 1) :=
    integrable_cube (continuous_cutBase R).continuousOn
  have i3 : Integrable (fun x => cutScore x * cutBase R x + cutBase R x) (cubeProb 1) := i1.add i2
  have h2 : (fun x : Vec 1 => (x 0 - 0) * (x 0 - 0) * marginal (cutDensity R) x) =
      (cube 1).indicator fun x =>
        (6 * cutMass R)⁻¹ * (cutScore x * cutBase R x + cutBase R x) := by
    funext x
    by_cases hx : |x 0| ≤ 1
    · rw [indicator_of_mem (mem_cube_one.mpr hx), cut_marginal_in h hx, cutScore, sq_abs]
      field_simp
      ring
    · rw [indicator_of_notMem fun h' => hx (mem_cube_one.mp h'), cut_marginal h]
      simp only [ite_eq_right hx, mul_zero]
  have h3 := integral_cubeProb 1 fun x => cutScore x * cutBase R x + cutBase R x
  rw [integral_add i1 i2, mean_score_base, pow_one] at h3
  change -(Real.exp (-R) * (2 * Real.exp 1 - 5)) + cutMass R = _ at h3
  have h4 : (∫ x in cube 1, (cutScore x * cutBase R x + cutBase R x)) =
      2 * (-(Real.exp (-R) * (2 * Real.exp 1 - 5)) + cutMass R) := by
    rw [h3, mul_inv_cancel_left₀ two_ne_zero]
  rw [cov, Matrix.of_apply, h1, h2, integral_indicator (measurableSet_cube 1),
    integral_const_mul, h4]
  field_simp
  ring

private theorem cut_gap (h : 1000 ≤ R) :
    gap (marginal (cutDensity R)) ≤ 4 * Real.exp (-R) := by
  have hA := mass_bounds h
  have hA0 : 0 < cutMass R := by linarith
  obtain ⟨h1, -, h3⟩ := cut_small h
  norm_num at h3
  have he := cut_entropy h
  have k := kappa_bounds
  rw [gap, Matrix.det_fin_one, cut_cov h]
  have h4 : Real.exp (-R) * (2 * Real.exp 1 - 5) / cutMass R ≤ 2 * Real.exp (-R) := by
    rw [div_le_iff₀ hA0]
    have : Real.exp (-R) * (2 * Real.exp 1 - 5) ≤ Real.exp (-R) * 1 :=
      mul_le_mul_of_nonneg_left k.2 h1.le
    nlinarith
  generalize Real.exp (-R) * (2 * Real.exp 1 - 5) / cutMass R = s at *
  generalize Real.exp (-R) = D at *
  have hs : 0 < 1 - s := by linarith
  have h5 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  have h6 := Real.one_sub_inv_le_log_of_pos hs
  have h7 : (1 - s)⁻¹ ≤ 1 + 4 * D := by
    rw [inv_le_comm₀ hs (by linarith), inv_le_iff_one_le_mul₀ (by linarith)]
    nlinarith
  rw [Real.log_div hs.ne' (by norm_num), h5, Nat.cast_one]
  linarith

/-! ### The loss -/

private theorem cut_residual (h : 1000 ≤ R) : residualCov (cutDensity R) 0 0 =
    (∫ x, cutSecond R x ∂cubeProb 1) / cutMass R := by
  have hA0 : cutMass R ≠ 0 := by linarith [(mass_bounds h).1]
  have hm (i : Fin 1) : (∫ z : Vec 1 × Vec 1, z.2 i * cutDensity R z) = 0 :=
    integral_snd_odd fun x y => by simp only [cut_snd, Pi.neg_apply]; ring
  have hreg : regression (cutDensity R) = 0 := by
    have : (jointCov (cutDensity R)).submatrix Sum.inr Sum.inl = 0 := by
      ext i j
      have hm' : jointMean (cutDensity R) (Sum.inr i) = 0 := hm i
      simp only [Matrix.submatrix_apply, jointCov, Matrix.of_apply, hm', Matrix.zero_apply]
      refine integral_snd_odd fun x y => ?_
      simp only [cut_snd, jointCoord, Sum.elim_inr, Sum.elim_inl, Pi.neg_apply]
      ring
    rw [regression, this, Matrix.zero_mul]
  have h1 : residualCov (cutDensity R) 0 0 =
      ∫ z : Vec 1 × Vec 1, z.2 0 ^ 2 * cutRaw R z / (4 * cutMass R) := by
    simp only [residualCov, hreg, Matrix.zero_mulVec, sub_zero, Matrix.of_apply, hm]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [cutDensity, raw_total h]
    ring
  rw [h1, integral_div, raw_total_second h]
  field_simp

private theorem cut_fiber (h : 1000 ≤ R) (hx : |x 0| ≤ 1) :
    cov (fiber (cutDensity R) x) 0 0 = cutSecond R x / cutBase R x := by
  have hA0 : cutMass R ≠ 0 := by linarith [(mass_bounds h).1]
  have hb : cutBase R x ≠ 0 := by linarith [(base_pt h hx).2.2]
  have h1 : mean (fiber (cutDensity R) x) 0 = 0 :=
    integral_odd fun y => by simp only [fiber, cut_snd, Pi.neg_apply]; ring
  have h2 : (fun y : Vec 1 => (y 0 - 0) * (y 0 - 0) * fiber (cutDensity R) x y) =
      fun y => (2 * cutBase R x)⁻¹ * (y 0 ^ 2 * cutRaw R (x, y)) := by
    funext y
    rw [fiber, cut_marginal_in h hx, cutDensity, raw_total h]
    field_simp
    ring
  rw [cov, Matrix.of_apply, h1, h2, integral_const_mul, raw_second h hx]
  field_simp

/-- A quadratic refinement of the tangent line of the logarithm. -/
private theorem log_quad {v V : ℝ} (h1 : 1 ≤ v) (h2 : v ≤ 2) (h3 : 1 ≤ V) (h4 : V ≤ 2) :
    Real.log v ≤ Real.log V + (v - V) / V - (v - V) ^ 2 / 24 := by
  have hV : 0 < V := by linarith
  obtain ⟨s, hs, rfl⟩ : ∃ s : ℝ, 0 < s ∧ v = V * s ^ 2 :=
    ⟨Real.sqrt (v / V), Real.sqrt_pos.mpr (by positivity), by
      rw [Real.sq_sqrt (by positivity)]; field_simp⟩
  have e1 : (V * s ^ 2 - V) / V = s ^ 2 - 1 := by field_simp
  have e2 : (V * s ^ 2 - V) ^ 2 = (V ^ 2 * (s + 1) ^ 2) * (s - 1) ^ 2 := by ring
  rw [e1, e2, Real.log_mul hV.ne' (by positivity), Real.log_pow]
  have h5 := Real.log_le_sub_one_of_pos hs
  have h6 : s ^ 2 ≤ 2 := by nlinarith [sq_nonneg s]
  have h7 : s ≤ 3 / 2 := by nlinarith
  have h8 : V ^ 2 ≤ 4 := by nlinarith
  have h9 : (s + 1) ^ 2 ≤ 6 := by nlinarith
  have h10 : V ^ 2 * (s + 1) ^ 2 ≤ 4 * 6 := mul_le_mul h8 h9 (by positivity) (by norm_num)
  have h11 := mul_le_mul_of_nonneg_right h10 (sq_nonneg (s - 1))
  push_cast
  nlinarith

private theorem weighted_log {r N V l s : ℝ} (hr : 0 < r) (h1 : r ≤ N) (h2 : N ≤ 2 * r)
    (h3 : 1 ≤ V) (h4 : V ≤ 2) (hs : s ^ 2 ≤ 4) :
    r * Real.log (N / r) ≤ (Real.log V - 1 + l ^ 2 / 6) * r + 1 / V * N +
      l / 12 * (s * N) + -(l * V / 12) * (s * r) := by
  have hV : 0 < V := by linarith
  obtain ⟨v, hv⟩ : ∃ v, v = N / r := ⟨_, rfl⟩
  have hN : N = v * r := by rw [hv]; field_simp
  have k1 : 1 ≤ v := by rw [hv, le_div_iff₀ hr]; linarith
  have k2 : v ≤ 2 := by rw [hv, div_le_iff₀ hr]; linarith
  have k3 := log_quad k1 k2 h3 h4
  have k4 : -(2 * l * s * (v - V)) - 4 * l ^ 2 ≤ (v - V) ^ 2 := by
    nlinarith [sq_nonneg (v - V + l * s), mul_le_mul_of_nonneg_left hs (sq_nonneg l)]
  have k5 : Real.log v ≤ Real.log V + (v - V) / V +
      (2 * l * s * (v - V) + 4 * l ^ 2) / 24 := by linarith
  have k6 := mul_le_mul_of_nonneg_left k5 hr.le
  rw [← hv, hN]
  refine k6.trans (le_of_eq ?_)
  field_simp
  ring

private theorem cut_moment (h : 1000 ≤ R) : (∫ x, cutScore x * cutSecond R x ∂cubeProb 1) ≤
    -(Real.exp (-R) * R ^ 2 * (2 * Real.exp 1 - 5)) + Real.exp (-R) * (12 * R + 12) := by
  obtain ⟨h1, -, -⟩ := cut_small h
  have i1 : Integrable (fun x => 2 * cutScore x) (cubeProb 1) :=
    integrable_cube (continuous_cutScore.const_mul _).continuousOn
  have i2 : Integrable (fun x => Real.exp (-R) * R ^ 2 * (cutScore x * Real.exp |x 0|))
      (cubeProb 1) :=
    integrable_cube ((continuous_cutScore.mul continuous_wt).const_mul _).continuousOn
  have i3 : Integrable (fun x => 2 * cutScore x -
    Real.exp (-R) * R ^ 2 * (cutScore x * Real.exp |x 0|)) (cubeProb 1) := i1.sub i2
  have h4 := cube_mono (f := fun x => cutScore x * cutSecond R x)
    (g := fun x => 2 * cutScore x - Real.exp (-R) * R ^ 2 * (cutScore x * Real.exp |x 0|) +
      Real.exp (-R) * (12 * R + 12))
    (continuous_cutScore.mul (continuous_cutSecond R)).continuousOn
    (((continuous_cutScore.const_mul _).sub
      ((continuous_cutScore.mul continuous_wt).const_mul _)).add continuous_const).continuousOn
    fun x hx => by
      have t0 := abs_nonneg (x 0)
      obtain ⟨w1, w2⟩ := wt_bounds t0 hx
      unfold cutScore cutSecond
      generalize Real.exp |x 0| = w at *
      generalize Real.exp (-R) = D at *
      generalize |x 0| = t at *
      have s1 : -(3 * t ^ 2 - 1) ≤ 2 := by nlinarith
      have q0 : 0 ≤ (R - t) ^ 2 + 2 * (R - t) + 2 - R ^ 2 := by nlinarith
      have q1 : (R - t) ^ 2 + 2 * (R - t) + 2 - R ^ 2 ≤ 2 * R + 2 := by nlinarith
      have q2 : ((R - t) ^ 2 + 2 * (R - t) + 2 - R ^ 2) * w ≤ (2 * R + 2) * 3 :=
        mul_le_mul q1 w2 (by linarith) (by linarith)
      have q3 : 0 ≤ ((R - t) ^ 2 + 2 * (R - t) + 2 - R ^ 2) * w := mul_nonneg q0 (by linarith)
      have q4 : -(3 * t ^ 2 - 1) * (((R - t) ^ 2 + 2 * (R - t) + 2 - R ^ 2) * w) ≤
          2 * ((2 * R + 2) * 3) :=
        (mul_le_mul_of_nonneg_right s1 q3).trans (by linarith)
      have q5 := mul_le_mul_of_nonneg_left q4 h1.le
      linarith
  rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul,
    integral_const_mul, mean_score, mean_score_wt, cube_const] at h4
  linarith

private theorem cut_loss (h : 1000 ≤ R) (hf : nearness (cutDensity R) ≠ ⊤) :
    (Real.exp (-R) * R ^ 2 / 20) ^ 2 / 6 ≤ loss (cutDensity R) := by
  obtain ⟨hA1, hA2⟩ := mass_bounds h
  have hA0 : 0 < cutMass R := by linarith
  obtain ⟨h1, -, -⟩ := cut_small h
  have i1 : Integrable (fun x => cutBase R x) (cubeProb 1) :=
    integrable_cube (continuous_cutBase R).continuousOn
  have i2 : Integrable (fun x => cutSecond R x) (cubeProb 1) :=
    integrable_cube (continuous_cutSecond R).continuousOn
  have i3 : Integrable (fun x => cutScore x * cutSecond R x) (cubeProb 1) :=
    integrable_cube (continuous_cutScore.mul (continuous_cutSecond R)).continuousOn
  have i4 : Integrable (fun x => cutScore x * cutBase R x) (cubeProb 1) :=
    integrable_cube (continuous_cutScore.mul (continuous_cutBase R)).continuousOn
  obtain ⟨V, hV⟩ : ∃ V, V = (∫ x, cutSecond R x ∂cubeProb 1) / cutMass R := ⟨_, rfl⟩
  have hVm : (∫ x, cutSecond R x ∂cubeProb 1) = V * cutMass R := by rw [hV]; field_simp
  have hV1 : 1 ≤ V := by
    rw [hV, le_div_iff₀ hA0, one_mul]
    exact cube_mono (continuous_cutBase R).continuousOn (continuous_cutSecond R).continuousOn
      fun x hx => (second_pt h hx).1
  have hV2 : V ≤ 2 := by
    rw [hV, div_le_iff₀ hA0]
    have := cube_mono (g := fun x => 2 * cutBase R x) (continuous_cutSecond R).continuousOn
      ((continuous_cutBase R).const_mul 2).continuousOn fun x hx => (second_pt h hx).2
    rwa [integral_const_mul] at this
  have hV0 : V ≠ 0 := by linarith
  have hloss : loss (cutDensity R) = Real.log V -
      (∫ x, cutBase R x * Real.log (cutSecond R x / cutBase R x) ∂cubeProb 1) / cutMass R := by
    have hu : AEMeasurable (fun x => Real.log (cutBase R x)) (cubeProb 1) :=
      (integrable_cube (continuousOn_logBase h)).aemeasurable
    rw [loss_eq le_rfl le_rfl (cut_density h) (cut_base h) hf, Matrix.det_fin_one,
      cut_residual h, ← hV, integral_baseLaw (Eventually.of_forall (congrFun (cut_tilt h))) hu,
      integral_exp_logBase' h, integral_exp_logBase h]
    congr 2
    refine integral_congr_ae ((ae_mem_cube 1).mono fun x hx => ?_)
    simp only [Matrix.det_fin_one, cut_fiber h (mem_cube_one.mp hx)]
  obtain ⟨l, hl⟩ : ∃ l, l = Real.exp (-R) * R ^ 2 / 20 := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by rw [hl]; positivity
  have c1 : ContinuousOn (fun x => cutBase R x * Real.log (cutSecond R x / cutBase R x))
      (cube 1) := by
    refine (continuous_cutBase R).continuousOn.mul (((continuous_cutSecond R).continuousOn.div
      (continuous_cutBase R).continuousOn fun x hx => ?_).log fun x hx => ?_)
    · linarith [(base_pt h (mem_cube_one.mp hx)).2.2]
    · have b := (base_pt h (mem_cube_one.mp hx)).2.2
      have b' := (second_pt h (mem_cube_one.mp hx)).1
      exact (div_pos (by linarith) (by linarith)).ne'
  have j1 : Integrable (fun x => (Real.log V - 1 + l ^ 2 / 6) * cutBase R x) (cubeProb 1) :=
    i1.const_mul _
  have j2 : Integrable (fun x => 1 / V * cutSecond R x) (cubeProb 1) := i2.const_mul _
  have j3 : Integrable (fun x => l / 12 * (cutScore x * cutSecond R x)) (cubeProb 1) :=
    i3.const_mul _
  have j4 : Integrable (fun x => -(l * V / 12) * (cutScore x * cutBase R x)) (cubeProb 1) :=
    i4.const_mul _
  have j5 : Integrable (fun x => (Real.log V - 1 + l ^ 2 / 6) * cutBase R x +
    1 / V * cutSecond R x) (cubeProb 1) := j1.add j2
  have j6 : Integrable (fun x => (Real.log V - 1 + l ^ 2 / 6) * cutBase R x +
    1 / V * cutSecond R x + l / 12 * (cutScore x * cutSecond R x)) (cubeProb 1) := j5.add j3
  have j7 : Integrable (fun x => (Real.log V - 1 + l ^ 2 / 6) * cutBase R x +
    1 / V * cutSecond R x + l / 12 * (cutScore x * cutSecond R x) +
      -(l * V / 12) * (cutScore x * cutBase R x)) (cubeProb 1) := j6.add j4
  have h2 : (∫ x, cutBase R x * Real.log (cutSecond R x / cutBase R x) ∂cubeProb 1) ≤
      ∫ x, ((Real.log V - 1 + l ^ 2 / 6) * cutBase R x + 1 / V * cutSecond R x +
        l / 12 * (cutScore x * cutSecond R x) +
          -(l * V / 12) * (cutScore x * cutBase R x)) ∂cubeProb 1 := by
    refine integral_mono_ae (integrable_cube c1) j7 ((ae_mem_cube 1).mono fun x hx => ?_)
    have hx' := mem_cube_one.mp hx
    obtain ⟨s1, s2⟩ := second_pt h hx'
    refine weighted_log (by linarith [(base_pt h hx').2.2]) s1 s2 hV1 hV2 ?_
    have t1 : |x 0| ^ 2 ≤ 1 := pow_le_one₀ (abs_nonneg _) hx'
    have t0 : 0 ≤ |x 0| ^ 2 := by positivity
    unfold cutScore
    nlinarith
  rw [integral_add j6 j4, integral_add j5 j3, integral_add j1 j2, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul, mean_score_base, hVm] at h2
  change _ ≤ (Real.log V - 1 + l ^ 2 / 6) * cutMass R + _ + _ + _ at h2
  have e1 : 1 / V * (V * cutMass R) = cutMass R := by field_simp
  rw [e1] at h2
  have h3 := cut_moment h
  obtain ⟨k1, k2⟩ := kappa_bounds
  generalize (∫ x, cutScore x * cutSecond R x ∂cubeProb 1) = T at *
  generalize (∫ x, cutBase R x * Real.log (cutSecond R x / cutBase R x) ∂cubeProb 1) = E at *
  generalize 2 * Real.exp 1 - 5 = κ at *
  generalize Real.exp (-R) = D at *
  have h4 : T + V * (D * κ) ≤ -(4 * l) := by
    have m1 : D * R ^ 2 * (43 / 100) ≤ D * R ^ 2 * κ := mul_le_mul_of_nonneg_left k1 (by positivity)
    have m2 : V * (D * κ) ≤ 2 * (D * 1) :=
      mul_le_mul hV2 (mul_le_mul_of_nonneg_left k2 h1.le) (by positivity) (by norm_num)
    have m3 : 12 * R + 14 ≤ R ^ 2 * (23 / 100) := by nlinarith
    have m4 := mul_le_mul_of_nonneg_left m3 h1.le
    rw [hl]
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 hl0
  have h6 : l ^ 2 * cutMass R ≤ l ^ 2 * 1 := mul_le_mul_of_nonneg_left hA2 (sq_nonneg l)
  have h7 : E ≤ Real.log V * cutMass R - l ^ 2 / 6 := by linarith
  rw [hloss, ← hl]
  have h8 : E / cutMass R ≤ Real.log V - l ^ 2 / 6 := by
    rw [div_le_iff₀ hA0]; linarith
  linarith

/-! ### The conclusion -/

private theorem cut_Lam (h : 1000 ≤ R) {e : ℝ} (h1 : Real.exp (-R) / 5 ≤ e)
    (h2 : e ≤ 4 * Real.exp (-R)) : Lam e ≤ 64 * (Real.exp (-R) * R ^ 4) := by
  obtain ⟨h3, -, h5⟩ := cut_small h
  norm_num at h5
  have he : 0 < e := by linarith
  have h6 : 0 ≤ Real.log (2 / e) := Real.log_nonneg (by rw [le_div_iff₀ he]; linarith)
  have h7 : Real.log (2 / e) ≤ 2 * R := by
    have h8 : 2 / e ≤ 10 * Real.exp R := by
      rw [div_le_iff₀ he]
      have h9 : Real.exp (-R) * Real.exp R = 1 := by rw [← Real.exp_add]; simp
      have h10 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos R).le
      linarith
    have h9 := Real.log_le_log (by positivity) h8
    rw [Real.log_mul (by norm_num) (Real.exp_pos R).ne', Real.log_exp] at h9
    have h10 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 10 by norm_num)
    linarith
  have h8 : Real.log (2 / e) ^ 4 ≤ (2 * R) ^ 4 := pow_le_pow_left₀ h6 h7 4
  have h9 : e * Real.log (2 / e) ^ 4 ≤ (4 * Real.exp (-R)) * (2 * R) ^ 4 :=
    mul_le_mul h2 h8 (by positivity) (by positivity)
  rw [Lam]
  linarith

theorem sharp_order : SharpOrder := by
  refine ⟨1 / 10 ^ 7, by norm_num, fun η hη => ⟨1000 + 1 / η, ?_, fun R hR => ?_⟩⟩
  · have : 0 < 1 / η := by positivity
    linarith
  have hη' : 0 < 1 / η := by positivity
  have h : 1000 ≤ R := by linarith
  obtain ⟨h1, h2, -⟩ := cut_small h
  obtain ⟨e, he, hle, hup⟩ := cut_nearness h
  have hlow := cut_delta_lower h
  have hdel := cut_delta_upper h hle
  have he0 : 0 < e := by linarith
  have hL := cut_Lam h (hlow.trans hdel) hup
  have hL0 : 0 ≤ Lam e := Lam_nonneg he0.le
  have hloss := cut_loss h (by rw [he]; exact EReal.coe_ne_top _)
  have hgap := cut_gap h
  have hfin {g : ℝ} (hg : g ≤ 4 * Real.exp (-R)) :
      1 / 10 ^ 7 * Lam e * g ≤ loss (cutDensity R) := by
    have a1 : 1 / 10 ^ 7 * Lam e * g ≤ 1 / 10 ^ 7 * Lam e * (4 * Real.exp (-R)) :=
      mul_le_mul_of_nonneg_left hg (by positivity)
    have a2 : Lam e * Real.exp (-R) ≤ 64 * (Real.exp (-R) * R ^ 4) * Real.exp (-R) :=
      mul_le_mul_of_nonneg_right hL h1.le
    have a3 : 0 ≤ Real.exp (-R) ^ 2 * R ^ 4 := by positivity
    refine a1.trans (le_trans ?_ hloss)
    have a4 : (Real.exp (-R) * R ^ 2 / 20) ^ 2 / 6 = Real.exp (-R) ^ 2 * R ^ 4 / 2400 := by ring
    rw [a4]
    norm_num
    linarith
  rw [he, EReal.toReal_coe]
  refine ⟨cut_density h, cut_base h, EReal.coe_pos.mpr he0, EReal.coe_le_coe_iff.mpr ?_,
    by linarith, hfin (hdel.trans hup), hfin hgap⟩
  have b1 : 1 ≤ η * R := by
    have : η * (1 / η) = 1 := by field_simp
    nlinarith
  have b2 : Real.exp (-R) * R ≤ Real.exp (-R) * R ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) h1.le
  have b3 : 4 * Real.exp (-R) * R ≤ η * R := by linarith
  exact hup.trans (le_of_mul_le_mul_right b3 (by linarith))

end CubeMarginal
