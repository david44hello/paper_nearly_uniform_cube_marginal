-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Core.BaseDefs
public import CubeMarginal.Core.BaseFirst
public import CubeMarginal.Core.BaseTail
public import CubeMarginal.Core.MainTools
public import CubeMarginal.Core.LossFinite

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace CubeMarginal

open LogConcaveEntropy278 (Law)
open LogConcaveEntropy278.Affine (FiniteSecondMoments)

variable {d : ℕ} {u : Vec d → ℝ} {ε r : ℝ}

private theorem score_continuous (d : ℕ) : Continuous (score (d := d)) := by
  unfold score sqNorm; fun_prop

private theorem score_mean (d : ℕ) : (∫ x, score (d := d) x ∂cubeProb d) = 0 := by
  have h := baseFirst_smooth_L_eq (d := d) (g := fun _ => 1) continuous_const
    (fun i => by simp only [CubeLocal.Face.grad, fderiv_fun_const, Pi.zero_apply]; exact continuous_const)
    (differentiable_const 1)
  have hz : (∫ x : Vec d, (∑ i : Fin d, x i * CubeLocal.Face.W x i *
      CubeLocal.Face.grad (fun _ : Vec d => (1 : ℝ)) x i) ∂CubeLocal.Face.μ d) = 0 := by
    simp [CubeLocal.Face.grad]
  rw [hz] at h
  have he : CubeLocal.Face.L (fun _ : Vec d => (1 : ℝ)) = ∫ x, score x * 1 ∂cubeProb d := by
    rw [cubeProb_eq_local]; rfl
  rw [he] at h
  simpa only [mul_one] using h

/-- The change of `Δ` by the exponential, for one smooth approximation. -/
private theorem exp_step {g : Vec d → ℝ} {B : ℝ} (hg : CubeLocal.Face.Smooth g)
    (hB : ∀ y ∈ cube d, g y ≤ B) :
    |∫ x, score x * (Real.exp (-g x) - 1 + g x) ∂cubeProb d| ≤
      ∫ x, 2 * (B - g x) * |Real.exp (-g x) - 1| ∂cubeProb d := by
  set Ψ : Vec d → ℝ := fun x => Real.exp (-g x) - 1 + g x with hΨ
  have hd := hg.diff
  have hgrad (x : Vec d) (i : Fin d) : CubeLocal.Face.grad Ψ x i =
      (1 - Real.exp (-g x)) * CubeLocal.Face.grad g x i := by
    have h1 : HasFDerivAt Ψ (Real.exp (-g x) • -fderiv ℝ g x + fderiv ℝ g x) x :=
      ((hd x).hasFDerivAt.neg.exp.sub_const 1).add (hd x).hasFDerivAt
    simp only [CubeLocal.Face.grad, h1.fderiv]
    change Real.exp (-g x) * -(fderiv ℝ g x (CubeLocal.Face.e i)) +
      fderiv ℝ g x (CubeLocal.Face.e i) = _
    ring
  have hΨd : Differentiable ℝ Ψ := (hd.neg.exp.sub_const 1).add hd
  have hΨg (i : Fin d) : Continuous fun x => CubeLocal.Face.grad Ψ x i := by
    simp only [hgrad]
    exact (continuous_const.sub hg.cont.neg.rexp).mul (hg.cgrad i)
  have h := baseFirst_smooth_L_eq hΨd.continuous hΨg hΨd
  have hL : CubeLocal.Face.L Ψ = ∫ x, score x * Ψ x ∂cubeProb d := by
    rw [cubeProb_eq_local]; rfl
  rw [← hL, h, ← cubeProb_eq_local]
  have hc : Continuous fun x : Vec d => 2 * (B - g x) * |Real.exp (-g x) - 1| :=
    (continuous_const.mul (continuous_const.sub hg.cont)).mul (hg.cont.neg.rexp.sub continuous_const).abs
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrable_cube hc.continuousOn) ?_
  filter_upwards [ae_mem_cube d] with x hx
  have hx' : x ∈ CubeLocal.cube d := by rwa [← cube_eq_local]
  have hgr := baseFirst_smooth_grad_le hg (B := B) (fun y hy => hB y (by rwa [cube_eq_local])) hx'
  rw [Real.norm_eq_abs]
  calc |∑ i, x i * CubeLocal.Face.W x i * CubeLocal.Face.grad Ψ x i|
      ≤ ∑ i, |x i * CubeLocal.Face.W x i * CubeLocal.Face.grad Ψ x i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, CubeLocal.Face.W x i * |CubeLocal.Face.grad g x i| * |Real.exp (-g x) - 1| := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hb := CubeLocal.Face.bounds hx' i
        rw [hgrad, abs_mul, abs_mul, abs_mul, abs_of_nonneg hb.2.1, abs_sub_comm 1]
        have h1 : 0 ≤ CubeLocal.Face.W x i * |CubeLocal.Face.grad g x i| * |Real.exp (-g x) - 1| :=
          mul_nonneg (mul_nonneg hb.2.1 (abs_nonneg _)) (abs_nonneg _)
        calc _ = |x i| * (CubeLocal.Face.W x i * |CubeLocal.Face.grad g x i| *
              |Real.exp (-g x) - 1|) := by ring
          _ ≤ 1 * _ := mul_le_mul_of_nonneg_right hb.1 h1
          _ = _ := one_mul _
    _ = (∑ i, CubeLocal.Face.W x i * |CubeLocal.Face.grad g x i|) * |Real.exp (-g x) - 1| :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hgr (abs_nonneg _)

/-- The same for the function itself, by a limit. -/
private theorem exp_change (hu : EvenProfile u ε r) :
    |∫ x, score x * (Real.exp (u x) - 1 - u x) ∂cubeProb d| ≤
      ∫ x, 2 * (u x + ε) * |Real.exp (u x) - 1| ∂cubeProb d := by
  obtain ⟨K, hK⟩ := baseFirst_lip hu
  obtain ⟨g₀, hcv, hlip, heq⟩ := CubeLocal.Face.extend (baseFirst_convex_cube hu) hK
  have h1 (n : ℕ) : ∃ g : Vec d → ℝ, CubeLocal.Face.Smooth g ∧ ∀ x ∈ cube d,
      |g x + u x| ≤ 1 / ((n : ℝ) + 1) := by
    obtain ⟨g, hg, hgd⟩ := CubeLocal.Face.mollify hcv hlip (η := 1 / ((n : ℝ) + 1)) (by positivity)
    refine ⟨g, hg, fun x hx => ?_⟩
    have := hgd x
    rw [heq (by rwa [← cube_eq_local]), Pi.neg_apply, sub_neg_eq_add] at this
    exact this
  choose g hg hgu using h1
  obtain ⟨U, hU⟩ := (isCompact_cube d).exists_bound_of_continuousOn hu.continuousOn_cube
  obtain ⟨S, hS⟩ := (isCompact_cube d).exists_bound_of_continuousOn
    (score_continuous d).continuousOn
  have hn1 (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hlim (x : Vec d) (hx : x ∈ cube d) : Tendsto (fun n => g n x) atTop (𝓝 (-u x)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun n => norm_nonneg _)
      (fun n => ?_) tendsto_one_div_add_atTop_nhds_zero_nat)
    rw [Real.norm_eq_abs, sub_neg_eq_add]
    exact hgu n x hx
  have hgb (n : ℕ) (x : Vec d) (hx : x ∈ cube d) : |g n x| ≤ U + 1 := by
    have a1 := hgu n x hx
    have a2 := hU x hx
    rw [Real.norm_eq_abs] at a2
    calc |g n x| = |(g n x + u x) - u x| := by ring_nf
      _ ≤ |g n x + u x| + |u x| := abs_sub _ _
      _ ≤ _ := by linarith [hn1 n]
  have hexpb (n : ℕ) (x : Vec d) (hx : x ∈ cube d) : Real.exp (-g n x) ≤ Real.exp (U + 1) :=
    Real.exp_le_exp.mpr ((neg_le_abs _).trans (hgb n x hx))
  have t1 : Tendsto (fun n => ∫ x, score x * (Real.exp (-g n x) - 1 + g n x) ∂cubeProb d) atTop
      (𝓝 (∫ x, score x * (Real.exp (u x) - 1 - u x) ∂cubeProb d)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => S * (Real.exp (U + 1) + 1 + (U + 1))) (fun n => ?_) (integrable_const _)
      (fun n => (ae_mem_cube d).mono fun x hx => ?_) ((ae_mem_cube d).mono fun x hx => ?_)
    · exact ((score_continuous d).mul (((hg n).cont.neg.rexp.sub continuous_const).add
        (hg n).cont)).aestronglyMeasurable
    · rw [norm_mul]
      refine mul_le_mul (hS x hx) ?_ (norm_nonneg _) ((norm_nonneg _).trans (hS x hx))
      rw [Real.norm_eq_abs, abs_le]
      have b1 := hexpb n x hx
      have b2 := abs_le.mp (hgb n x hx)
      have b3 := Real.exp_pos (-g n x)
      have b4 := Real.exp_pos (U + 1)
      constructor <;> linarith [b2.1, b2.2]
    · have := (((hlim x hx).neg.rexp.sub_const 1).add (hlim x hx)).const_mul (score x)
      simpa only [neg_neg, ← sub_eq_add_neg] using this
  have t2 : Tendsto (fun n : ℕ => ∫ x, 2 * ((ε + 1 / ((n : ℝ) + 1)) - g n x) *
      |Real.exp (-g n x) - 1| ∂cubeProb d) atTop
      (𝓝 (∫ x, 2 * (u x + ε) * |Real.exp (u x) - 1| ∂cubeProb d)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun _ => 2 * (ε + 1 + (U + 1)) * (Real.exp (U + 1) + 1)) (fun n => ?_) (integrable_const _)
      (fun n => (ae_mem_cube d).mono fun x hx => ?_) ((ae_mem_cube d).mono fun x hx => ?_)
    · exact ((continuous_const.mul (continuous_const.sub (hg n).cont)).mul
        ((hg n).cont.neg.rexp.sub continuous_const).abs).aestronglyMeasurable
    · have b1 := hexpb n x hx
      have b2 := abs_le.mp (hgb n x hx)
      have b3 := Real.exp_pos (-g n x)
      have b4 := Real.exp_pos (U + 1)
      have b5 := hu.nonneg
      have b6 : 0 < 1 / ((n : ℝ) + 1) := by positivity
      have b7 := hn1 n
      rw [Real.norm_eq_abs, abs_mul, abs_abs]
      refine mul_le_mul ?_ ?_ (abs_nonneg _) (by linarith [b2.1, b2.2])
      · rw [abs_le]; constructor <;> linarith [b2.1, b2.2]
      · rw [abs_le]; constructor <;> linarith
    · have a1 := hlim x hx
      have a2 : Tendsto (fun n : ℕ => 2 * ((ε + 1 / ((n : ℝ) + 1)) - g n x)) atTop
          (𝓝 (2 * ((ε + 0) - -u x))) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat.const_add ε).sub a1).const_mul 2
      have a3 := a2.mul ((a1.neg.rexp.sub_const 1).abs)
      rw [neg_neg, show 2 * ((ε + 0) - -u x) = 2 * (u x + ε) by ring] at a3
      exact a3
  refine le_of_tendsto_of_tendsto' t1.abs t2 fun n => ?_
  refine exp_step (hg n) fun y hy => ?_
  have a1 := (abs_le.mp (hgu n y hy)).2
  have a2 := hu.lower y (cube_subset_box hu.one_lt hy)
  linarith

/-- The pointwise majorant of all error terms. -/
private theorem error_majorant {t e : ℝ} (h0 : 0 ≤ e) (h1 : e ≤ 1) (ht : -e ≤ t) :
    (t + e) * |Real.exp t - 1| ≤
        2 * Real.exp 1 * (e * |t|) + 2 * (max t 0 ^ 2 * Real.exp (1 * max t 0)) ∧
      Real.exp t * t - t ≤
        2 * Real.exp 1 * (e * |t|) + 2 * (max t 0 ^ 2 * Real.exp (1 * max t 0)) ∧
      Real.exp t - 1 - t ≤ Real.exp t * t - t := by
  have hE : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have h3 : Real.exp t - 1 - t ≤ Real.exp t * t - t := by
    have := Real.add_one_le_exp (-t)
    have h4 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left this (Real.exp_pos t).le]
  have hprod : Real.exp t * t - t = |t| * |Real.exp t - 1| := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (by linarith [Real.one_le_exp h])]; ring
    · rw [abs_of_nonpos h, abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr h])]; ring
  have hab : |Real.exp t - 1| ≤ |t| * Real.exp (max t 0) := by
    rcases le_total 0 t with h | h
    · rw [max_eq_left h, abs_of_nonneg h, abs_of_nonneg (by linarith [Real.one_le_exp h])]
      nlinarith [Real.add_one_le_exp (-t), Real.exp_pos t,
        (by rw [← Real.exp_add]; simp : Real.exp t * Real.exp (-t) = 1),
        mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (Real.exp_pos t).le]
    · rw [max_eq_right h, Real.exp_zero, mul_one, abs_of_nonpos h,
        abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr h])]
      linarith [Real.add_one_le_exp t]
  have hsq0 : 0 ≤ 2 * (max t 0 ^ 2 * Real.exp (1 * max t 0)) := by positivity
  have hea : 0 ≤ 2 * Real.exp 1 * (e * |t|) := by positivity
  have main {s : ℝ} (hs0 : 0 ≤ s) (hs : s ≤ 2 * max e t) :
      s * |Real.exp t - 1| ≤
        2 * Real.exp 1 * (e * |t|) + 2 * (max t 0 ^ 2 * Real.exp (1 * max t 0)) := by
    rcases le_total t e with h | h
    · refine le_trans ?_ (le_add_of_nonneg_right hsq0)
      rw [max_eq_left h] at hs
      have h5 : Real.exp (max t 0) ≤ Real.exp 1 :=
        Real.exp_le_exp.mpr (max_le (h.trans h1) zero_le_one)
      calc _ ≤ 2 * e * (|t| * Real.exp 1) := mul_le_mul hs
            (hab.trans (mul_le_mul_of_nonneg_left h5 (abs_nonneg _))) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    · refine le_trans ?_ (le_add_of_nonneg_left hea)
      have ht0 : 0 ≤ t := h0.trans h
      rw [max_eq_right h] at hs
      rw [max_eq_left ht0, one_mul]
      rw [max_eq_left ht0, abs_of_nonneg ht0] at hab
      calc _ ≤ 2 * t * (t * Real.exp t) := mul_le_mul hs hab (abs_nonneg _) (by positivity)
        _ = _ := by ring
  refine ⟨main (by linarith) ?_, ?_, h3⟩
  · linarith [le_max_left e t, le_max_right e t]
  · rw [hprod]
    refine main (abs_nonneg t) (abs_le.mpr ⟨?_, ?_⟩)
    · linarith [le_max_left e t]
    · linarith [le_max_left e t, le_max_right e t]

/-- Integrals against the tilted density. -/
private theorem tilt_integral (u g : Vec d → ℝ) : (∫ x, g x * tiltDensity u x) =
    (∫ x, Real.exp (u x) * g x ∂cubeProb d) / ∫ x, Real.exp (u x) ∂cubeProb d := by
  have he : (fun x => g x * tiltDensity u x) = (cube d).indicator fun x =>
      (∫ y in cube d, Real.exp (u y))⁻¹ * (Real.exp (u x) * g x) := by
    funext x
    by_cases hx : x ∈ cube d
    · simp only [tiltDensity, indicator_of_mem hx]; ring
    · simp only [tiltDensity, indicator_of_notMem hx, zero_div, mul_zero]
  rw [he, integral_indicator (measurableSet_cube d), integral_const_mul, integral_cubeProb,
    integral_cubeProb]
  have : ((2 : ℝ) ^ d)⁻¹ ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ this]
  ring

private theorem logdet_le {M : Mat d} (hM : M.PosDef) :
    Real.log M.det ≤ 3 * M.trace - d - d * Real.log 3 := by
  rw [hM.isHermitian.det_eq_prod_eigenvalues, hM.isHermitian.trace_eq_sum_eigenvalues]
  change Real.log (∏ i, hM.isHermitian.eigenvalues i) ≤
    3 * (∑ i, hM.isHermitian.eigenvalues i) - d - d * Real.log 3
  rw [Real.log_prod (fun i _ => (hM.eigenvalues_pos i).ne')]
  have h (i : Fin d) : Real.log (hM.isHermitian.eigenvalues i) ≤
      3 * hM.isHermitian.eigenvalues i - 1 - Real.log 3 := by
    have hp := hM.eigenvalues_pos i
    have := Real.log_le_sub_one_of_pos (show 0 < 3 * hM.isHermitian.eigenvalues i by positivity)
    rw [Real.log_mul (by norm_num) hp.ne'] at this
    linarith
  refine (Finset.sum_le_sum fun i _ => h i).trans (le_of_eq ?_)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The determinant of the covariance of the tilted density. -/
private theorem tilt_logdet (hc : ContinuousOn u (cube d)) :
    Real.log (cov (tiltDensity u)).det ≤
      (∫ x, Real.exp (u x) * score x ∂cubeProb d) / (∫ x, Real.exp (u x) ∂cubeProb d) -
        d * Real.log 3 := by
  have ie : Integrable (fun x => Real.exp (u x)) (cubeProb d) := integrable_cube hc.rexp
  have hZ : 0 < ∫ x, Real.exp (u x) ∂cubeProb d := integral_exp_pos ie
  set Z := ∫ x, Real.exp (u x) ∂cubeProb d with hZd
  have hZc : (∫ y in cube d, Real.exp (u y)) = 2 ^ d * Z := by
    rw [hZd, integral_cubeProb, mul_inv_cancel_left₀ (by positivity)]
  obtain ⟨U, hU⟩ := (isCompact_cube d).exists_bound_of_continuousOn hc
  have hU0 : 0 ≤ Real.exp U / (2 ^ d * Z) := by positivity
  have hn (x : Vec d) : 0 ≤ tiltDensity u x := by
    rw [tiltDensity, hZc]
    exact div_nonneg (indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _) (by positivity)
  have hb (x : Vec d) : tiltDensity u x ≤ (cube d).indicator (fun _ => Real.exp U / (2 ^ d * Z)) x := by
    rw [tiltDensity, hZc]
    by_cases hx : x ∈ cube d
    · simp only [indicator_of_mem hx]
      exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans (hU x hx)))
        (by positivity)
    · simp only [indicator_of_notMem hx, zero_div, le_refl]
  have hmass : (∫ x, tiltDensity u x) = 1 := by
    have := tilt_integral u fun _ => 1
    simp only [one_mul, mul_one] at this
    rw [this]; exact div_self hZ.ne'
  have hmeas : AEStronglyMeasurable (tiltDensity u) volume := by
    have h1 : AEStronglyMeasurable ((cube d).indicator fun x => Real.exp (u x)) volume :=
      (aestronglyMeasurable_indicator_iff (measurableSet_cube d)).mpr
        (hc.rexp.aestronglyMeasurable (measurableSet_cube d))
    exact (h1.aemeasurable.div_const _).aestronglyMeasurable
  have h2 : FiniteSecondMoments (tiltDensity u) := by
    intro i
    have hi : Integrable ((cube d).indicator fun _ : Vec d => Real.exp U / (2 ^ d * Z)) :=
      (integrable_indicator_iff (measurableSet_cube d)).mpr
        (integrableOn_const (isCompact_cube d).measure_lt_top.ne)
    refine hi.mono' (((measurable_pi_apply i).pow_const 2).aestronglyMeasurable.mul hmeas)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hn x))]
    by_cases hx : x ∈ cube d
    · have h3 : x i ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one _).mpr (hx i)
      calc _ ≤ 1 * tiltDensity u x := mul_le_mul_of_nonneg_right h3 (hn x)
        _ ≤ _ := by rw [one_mul]; exact hb x
    · have h3 : tiltDensity u x = 0 := le_antisymm
        ((hb x).trans_eq (indicator_of_notMem hx _)) (hn x)
      rw [h3, mul_zero, indicator_of_notMem hx]
  have hl : Law volume (tiltDensity u) :=
    LogConcaveEntropy278.Affine.law_of_bounded_finiteSecondMoments hn hmass
      (fun x => (hb x).trans (indicator_le_self' (fun _ _ => hU0) x)) h2
  have hpd : (cov (tiltDensity u)).PosDef := LogConcaveEntropy278.Affine.cov_posDef hl h2
  have hsq (i : Fin d) : Integrable (fun x => Real.exp (u x) * (x i * x i)) (cubeProb d) :=
    integrable_cube (hc.rexp.mul (by fun_prop))
  have htr : (cov (tiltDensity u)).trace ≤ (∫ x, Real.exp (u x) * sqNorm x ∂cubeProb d) / Z := by
    have h3 (i : Fin d) : cov (tiltDensity u) i i ≤
        (∫ x, Real.exp (u x) * (x i * x i) ∂cubeProb d) / Z := by
      rw [lossFinite_cov_eq hl h2 i i, ← tilt_integral u fun x => x i * x i]
      linarith [mul_self_nonneg (mean (tiltDensity u) i)]
    calc _ = ∑ i, cov (tiltDensity u) i i := rfl
      _ ≤ ∑ i, (∫ x, Real.exp (u x) * (x i * x i) ∂cubeProb d) / Z :=
          Finset.sum_le_sum fun i _ => h3 i
      _ = _ := by
          rw [← Finset.sum_div, ← integral_finsetSum _ fun i _ => hsq i]
          congr 1
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [sqNorm, Finset.mul_sum, sq]
  have isq : Integrable (fun x => Real.exp (u x) * sqNorm x) (cubeProb d) :=
    integrable_cube (hc.rexp.mul (by unfold sqNorm; fun_prop))
  have hsc : (∫ x, Real.exp (u x) * score x ∂cubeProb d) =
      3 * (∫ x, Real.exp (u x) * sqNorm x ∂cubeProb d) - d * Z := by
    rw [hZd, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (isq.const_mul 3) (ie.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [score]; ring
  have hfin := logdet_le hpd
  have : (3 * (∫ x, Real.exp (u x) * sqNorm x ∂cubeProb d) - d * Z) / Z =
      3 * ((∫ x, Real.exp (u x) * sqNorm x ∂cubeProb d) / Z) - d := by field_simp
  rw [hsc, this]
  linarith

/-- Lemma 2.2, the gap of the base law. -/
theorem base_gap : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ (d : ℕ) (u : Vec d → ℝ) (ε r : ℝ),
    EvenProfile u ε r → ε ≤ ε₀ → (1 - C * ε) * deltaOf u ≤ gap (tiltDensity u) := by
  obtain ⟨e₁, C₁, he₁, hC₁, h₁⟩ := base_first
  obtain ⟨e₂, C₂, he₂, hC₂, h₂⟩ := base_exp 1 zero_le_one 2
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * Real.exp 1 * C₁ + 4 * C₂ := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  refine ⟨min (min e₁ e₂) 1, 6 * K, lt_min (lt_min he₁ he₂) one_pos, by positivity,
    fun d u ε r hu hle => ?_⟩
  have l1 : ε ≤ e₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have l2 : ε ≤ e₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have l3 : ε ≤ 1 := hle.trans (min_le_right _ _)
  have h0 := hu.nonneg
  obtain ⟨d0, d1, d2⟩ := h₁ d u ε r hu l1
  have d3 := h₂ d u ε r hu l2
  have hc := hu.continuousOn_cube
  have hpc : ContinuousOn (fun x => max (u x) 0) (cube d) := hc.sup continuousOn_const
  have iu : Integrable u (cubeProb d) := integrable_cube hc
  have ie : Integrable (fun x => Real.exp (u x)) (cubeProb d) := integrable_cube hc.rexp
  have ieu : Integrable (fun x => Real.exp (u x) * u x) (cubeProb d) :=
    integrable_cube (hc.rexp.mul hc)
  have hsc := (score_continuous d).continuousOn (s := cube d)
  have ip : Integrable (fun x => max (u x) 0 ^ 2 * Real.exp (1 * max (u x) 0)) (cubeProb d) :=
    integrable_cube ((hpc.pow 2).mul (continuousOn_const.mul hpc).rexp)
  -- the majorant
  have i1 : Integrable (fun x => 2 * Real.exp 1 * (ε * |u x|)) (cubeProb d) :=
    (iu.abs.const_mul ε).const_mul _
  have i2 : Integrable (fun x => 2 * (max (u x) 0 ^ 2 * Real.exp (1 * max (u x) 0))) (cubeProb d) :=
    ip.const_mul 2
  have iQ : Integrable (fun x => 2 * Real.exp 1 * (ε * |u x|) +
      2 * (max (u x) 0 ^ 2 * Real.exp (1 * max (u x) 0))) (cubeProb d) := i1.add i2
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = ∫ x, (2 * Real.exp 1 * (ε * |u x|) +
      2 * (max (u x) 0 ^ 2 * Real.exp (1 * max (u x) 0))) ∂cubeProb d := ⟨_, rfl⟩
  have hQle : Q ≤ K * ε * deltaOf u := by
    rw [hQ, integral_add i1 i2, integral_const_mul, integral_const_mul, integral_const_mul, hK]
    have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left d2 h0)
      (by positivity : 0 ≤ 2 * Real.exp 1)
    have a2 : C₂ * deltaOf u ^ 2 ≤ C₂ * (2 * ε * deltaOf u) :=
      mul_le_mul_of_nonneg_left (by rw [sq]; exact mul_le_mul_of_nonneg_right d1 d0) hC₂.le
    linarith
  have hpt (x : Vec d) (hx : x ∈ cube d) := error_majorant h0 l3
    (hu.lower x (cube_subset_box hu.one_lt hx))
  have hE2 : (∫ x, Real.exp (u x) * u x ∂cubeProb d) ≤ Q := by
    have a1 := integral_mono_ae (ieu.sub iu) iQ ((ae_mem_cube d).mono fun x hx => (hpt x hx).2.1)
    have a2 : (∫ x, ((fun x => Real.exp (u x) * u x) - u) x ∂cubeProb d) =
        ∫ x, Real.exp (u x) * u x ∂cubeProb d := by
      rw [integral_sub' ieu iu, hu.mean_zero, sub_zero]
    rw [a2, ← hQ] at a1
    exact a1
  obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = ∫ x, Real.exp (u x) ∂cubeProb d := ⟨_, rfl⟩
  have hie1 : Integrable (fun x => Real.exp (u x) - 1) (cubeProb d) := ie.sub (integrable_const _)
  have hZ1 : (∫ x, (Real.exp (u x) - 1 - u x) ∂cubeProb d) = Z - 1 := by
    rw [integral_sub hie1 iu, integral_sub ie (integrable_const _), hu.mean_zero, integral_const,
      probReal_univ, one_smul, ← hZ, sub_zero]
  have hie2 : Integrable (fun x => Real.exp (u x) - 1 - u x) (cubeProb d) := hie1.sub iu
  have hZge : 1 ≤ Z := by
    have : 0 ≤ ∫ x, (Real.exp (u x) - 1 - u x) ∂cubeProb d :=
      integral_nonneg fun x => by
        have := Real.add_one_le_exp (u x)
        simp only [Pi.zero_apply]; linarith
    linarith
  have hZle : Z - 1 ≤ Q := by
    rw [← hZ1, hQ]
    exact integral_mono_ae hie2 iQ
      ((ae_mem_cube d).mono fun x hx => (hpt x hx).2.2.trans (hpt x hx).2.1)
  -- the main term
  have hR := exp_change hu
  have hR2 : (∫ x, 2 * (u x + ε) * |Real.exp (u x) - 1| ∂cubeProb d) ≤ 2 * Q := by
    rw [hQ, ← integral_const_mul]
    refine integral_mono_ae (integrable_cube ((continuousOn_const.mul
      (hc.add continuousOn_const)).mul (hc.rexp.sub continuousOn_const).abs)) (iQ.const_mul 2)
      ((ae_mem_cube d).mono fun x hx => ?_)
    have := (hpt x hx).1
    simp only
    linarith
  have hX : (∫ x, Real.exp (u x) * score x ∂cubeProb d) =
      (∫ x, score x * (Real.exp (u x) - 1 - u x) ∂cubeProb d) - deltaOf u := by
    have j1 : Integrable (fun x => score x * (Real.exp (u x) - 1 - u x)) (cubeProb d) :=
      integrable_cube (hsc.mul ((hc.rexp.sub continuousOn_const).sub hc))
    have j2 : Integrable (fun x => score x * u x) (cubeProb d) := integrable_cube (hsc.mul hc)
    have j3 : Integrable (score (d := d)) (cubeProb d) := integrable_cube hsc
    have : (fun x => Real.exp (u x) * score x) = fun x =>
        score x * (Real.exp (u x) - 1 - u x) + (score x * u x + score x) := by funext x; ring
    have j4 : Integrable (fun x => score x * u x + score x) (cubeProb d) := j2.add j3
    rw [this, integral_add j1 j4, integral_add j2 j3, score_mean, deltaOf]
    ring
  have hld := tilt_logdet hc
  rw [← hZ, hX] at hld
  set R := ∫ x, score x * (Real.exp (u x) - 1 - u x) ∂cubeProb d with hRd
  have hRle : R ≤ 2 * Q := (le_abs_self _).trans (hR.trans hR2)
  have hZ0 : 0 < Z := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  rw [gap, entropy_tilt ie ieu, ← hZ]
  have hlogZ : 0 ≤ Real.log Z := Real.log_nonneg hZge
  have hE2Z : (∫ x, Real.exp (u x) * u x ∂cubeProb d) / Z ≤ Q := by
    rw [div_le_iff₀ hZ0]; nlinarith
  have hmain : (R - deltaOf u) / Z ≤ 2 * Q - deltaOf u + deltaOf u * Q := by
    rw [div_le_iff₀ hZ0]
    have a1 : deltaOf u * (Z - 1) ≤ deltaOf u * Q := mul_le_mul_of_nonneg_left hZle d0
    have a2 : 0 ≤ deltaOf u * Q := mul_nonneg d0 hQ0
    have a3 : 2 * Q ≤ 2 * Q * Z := le_mul_of_one_le_right (by linarith) hZge
    have a4 : deltaOf u * Q ≤ deltaOf u * Q * Z := le_mul_of_one_le_right a2 hZge
    nlinarith
  have h12 : (d : ℝ) * Real.log 12 = 2 * Real.log (2 ^ d) + d * Real.log 3 := by
    rw [Real.log_pow, show (12 : ℝ) = 2 ^ 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    push_cast; ring
  have hΔQ : deltaOf u * Q ≤ 2 * Q := mul_le_mul_of_nonneg_right (by linarith) hQ0
  have hfin : (1 - 6 * K * ε) * deltaOf u = deltaOf u - 6 * (K * ε * deltaOf u) := by ring
  rw [h12, hfin]
  linarith

end CubeMarginal
