-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.BaseFirst
public import CubeMarginal.Core.BaseTail
public import CubeMarginal.Core.BaseGap
public import CubeMarginal.Core.CubeTools

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

private theorem baseTv_scalar (t : ℝ) :
    |Real.exp t - 1| ≤ |t| + max t 0 ^ 1 * Real.exp (1 * max t 0) := by
  rcases le_total t 0 with h | h
  · rw [max_eq_right h, abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr h])]
    have := Real.add_one_le_exp t
    simp only [pow_one, zero_mul, add_zero]
    linarith
  · rw [max_eq_left h, abs_of_nonneg h, abs_of_nonneg (by linarith [Real.one_le_exp h]), pow_one,
      one_mul]
    have h1 := Real.add_one_le_exp (-t)
    have h2 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos t).le]

/-- The last estimate of Lemma 2.2. -/
theorem base_tv : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ (d : ℕ) (u : Vec d → ℝ) (ε r : ℝ),
    EvenProfile u ε r → ε ≤ ε₀ → 1 ≤ (∫ x, Real.exp (u x) ∂cubeProb d) ∧
      (∫ x, |Real.exp (u x) / (∫ y, Real.exp (u y) ∂cubeProb d) - 1| ∂cubeProb d) ≤
        C * deltaOf u := by
  obtain ⟨ε₁, C₁, hε₁, hC₁, h₁⟩ := base_first
  obtain ⟨ε₂, C₂, hε₂, hC₂, h₂⟩ := base_exp 1 zero_le_one 1
  refine ⟨min ε₁ ε₂, 2 * (C₁ + C₂), lt_min hε₁ hε₂, by positivity, fun d u ε r hu hε => ?_⟩
  obtain ⟨-, -, ha⟩ := h₁ d u ε r hu (hε.trans (min_le_left _ _))
  have hb := h₂ d u ε r hu (hε.trans (min_le_right _ _))
  have hc := hu.continuousOn_cube
  have ie : Integrable (fun x => Real.exp (u x)) (cubeProb d) := integrable_cube hc.rexp
  have iu : Integrable u (cubeProb d) := integrable_cube hc
  have ia : Integrable (fun x => |Real.exp (u x) - 1|) (cubeProb d) :=
    integrable_cube (hc.rexp.sub continuousOn_const).abs
  have im : Integrable (fun x => max (u x) 0 ^ 1 * Real.exp (1 * max (u x) 0)) (cubeProb d) :=
    integrable_cube (((hc.sup continuousOn_const).pow 1).mul
      (continuousOn_const.mul (hc.sup continuousOn_const)).rexp)
  set Z := ∫ y, Real.exp (u y) ∂cubeProb d with hZ
  have hZ1 : 1 ≤ Z := by
    have h : (∫ x, (u x + 1) ∂cubeProb d) ≤ Z :=
      integral_mono (iu.add (integrable_const _)) ie fun x => Real.add_one_le_exp (u x)
    rw [integral_add iu (integrable_const _), hu.mean_zero, integral_const, probReal_univ] at h
    simpa using h
  refine ⟨hZ1, ?_⟩
  have hA : (∫ x, |Real.exp (u x) - 1| ∂cubeProb d) ≤ (C₁ + C₂) * deltaOf u := by
    refine (integral_mono ia (iu.abs.add im) fun x => baseTv_scalar (u x)).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add iu.abs im]
    rw [pow_one] at hb
    linarith
  have hZ2 : Z - 1 ≤ ∫ x, |Real.exp (u x) - 1| ∂cubeProb d := by
    have h := integral_mono (ie.sub (integrable_const 1)) ia fun x => le_abs_self _
    simp only [Pi.sub_apply] at h
    rw [integral_sub ie (integrable_const _), integral_const, probReal_univ] at h
    simpa using h
  have hp (x : Vec d) : |Real.exp (u x) / Z - 1| ≤ |Real.exp (u x) - 1| + (Z - 1) := by
    have h0 : 0 < Z := by linarith
    rw [div_sub_one h0.ne', abs_div, abs_of_pos h0]
    refine (div_le_self (abs_nonneg _) hZ1).trans ?_
    calc |Real.exp (u x) - Z| = |(Real.exp (u x) - 1) - (Z - 1)| := by ring_nf
      _ ≤ |Real.exp (u x) - 1| + |Z - 1| := abs_sub _ _
      _ = _ := by rw [abs_of_nonneg (by linarith : 0 ≤ Z - 1)]
  have ip : Integrable (fun x => |Real.exp (u x) / Z - 1|) (cubeProb d) :=
    integrable_cube ((hc.rexp.div_const _).sub continuousOn_const).abs
  have h := integral_mono ip (ia.add (integrable_const (Z - 1))) hp
  simp only [Pi.add_apply] at h
  rw [integral_add ia (integrable_const _), integral_const, probReal_univ, one_smul] at h
  linarith

end CubeMarginal
