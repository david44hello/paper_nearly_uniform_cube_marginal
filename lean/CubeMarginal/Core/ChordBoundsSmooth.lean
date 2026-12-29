-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Core.SmoothMass
public import CubeMarginal.Core.SmoothSpeed
public import CubeMarginal.Core.SmoothPath
public import CubeMarginal.Core.SmoothCoupling
public import CubeMarginal.Core.PerturbMoments
public import CubeMarginal.Core.PerturbLaw
public import CubeMarginal.Core.MatrixLogFirst
public import CubeMarginal.Core.MatrixLogContinuous
public import CubeMarginal.Core.MatrixLogSecond
public import CubeMarginal.Core.LineTools

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal

namespace CubeMarginal

open LogConcaveEntropy278 (Law)
open LogConcaveEntropy278.Affine (FiniteSecondMoments transform mat)

variable {k : ℕ} {V : ℝ × Vec k → ℝ} {α β : ℝ}

/-! ### Elementary bounds -/

private theorem frobSq_add_le (A B : Mat k) : frobSq (A + B) ≤ 2 * frobSq A + 2 * frobSq B := by
  simp only [frobSq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.add_apply]
  nlinarith [sq_nonneg (A i j - B i j)]

private theorem frobSq_smul (c : ℝ) (A : Mat k) : frobSq (c • A) = c ^ 2 * frobSq A := by
  simp only [frobSq, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, mul_pow]

private theorem frobSq_trace (A : Mat k) : frobSq A = (A * A.transpose).trace := by
  simp only [frobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    pow_two]

private theorem log_term {g : ℝ} (hg : 0 < g) : 1 ≤ Real.log (Real.exp 1 + 1 / g) := by
  have h1 : 0 ≤ 1 / g := by positivity
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos 1) (by linarith)

private theorem le_defect {g : ℝ} (hg : 0 ≤ g) : g ≤ defect g := by
  rcases hg.eq_or_lt with rfl | hg
  · simp [defect]
  · have h1 := log_term hg
    calc g = g * 1 ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one h1 2) hg.le

private theorem chordCost_le_half {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) : chordCost g t ≤ t / 2 := by
  rcases hg.eq_or_lt with rfl | hg
  · simp only [chordCost, zero_mul]; positivity
  · have h1 : Real.log (1 + t / (2 * g)) ≤ t / (2 * g) := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + t / (2 * g) by positivity)
      linarith
    calc chordCost g t ≤ g * (t / (2 * g)) := mul_le_mul_of_nonneg_left h1 hg.le
      _ = t / 2 := by field_simp

private theorem chordCost_le_defect {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) :
    chordCost g t ≤ (1 + t) * defect g := by
  rcases hg.eq_or_lt with rfl | hg
  · simp [chordCost, defect]
  · have h1 := log_term hg
    set y := Real.log (Real.exp 1 + 1 / g) with hy
    have h2 : Real.log (1 + t / (2 * g)) ≤ t + y := by
      have h3 : 1 + t / (2 * g) ≤ Real.exp t * (Real.exp 1 + 1 / g) := by
        have e1 := Real.add_one_le_exp t
        have e2 := Real.add_one_le_exp 1
        have e3 : 0 < 1 / g := by positivity
        have e4 : t / (2 * g) = t * (1 / g) / 2 := by field_simp
        rw [e4]
        nlinarith [mul_nonneg ht e3.le]
      calc _ ≤ Real.log (Real.exp t * (Real.exp 1 + 1 / g)) := Real.log_le_log (by positivity) h3
        _ = _ := by rw [Real.log_mul (Real.exp_pos t).ne' (by positivity), Real.log_exp]
    have h3 : t + y ≤ (1 + t) * y ^ 2 := by
      have : 1 ≤ y ^ 2 := one_le_pow₀ h1
      nlinarith [mul_nonneg ht (by linarith : 0 ≤ y ^ 2 - 1)]
    calc chordCost g t ≤ g * ((1 + t) * y ^ 2) := mul_le_mul_of_nonneg_left (h2.trans h3) hg.le
      _ = _ := by rw [defect]; ring

/-! ### The curve length -/

private theorem curvature_continuous (h : SmoothPotential V α β) : Continuous (curvature V) := by
  have h1 := (lineLog_smooth h).1
  have h3 : ContDiff ℝ 1 (deriv (lineLog (expPot V))) :=
    ((contDiff_succ_iff_deriv (n := 1)).mp (by rw [one_add_one_eq_two]; exact h1)).2.2
  exact (h3.continuous_deriv le_rfl).neg

private theorem curve_nonneg (V : ℝ × Vec k → ℝ) {a b : ℝ} (hab : a ≤ b) : 0 ≤ curveLength V a b :=
  intervalIntegral.integral_nonneg hab fun _ _ => Real.sqrt_nonneg _

private theorem curve_mono (h : SmoothPotential V α β) {a b : ℝ} (h0 : 0 ≤ a) (hab : a ≤ b)
    (h1 : b ≤ 1) : curveLength V a b ≤ curveLength V 0 1 :=
  intervalIntegral.integral_mono_interval h0 hab h1
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
    ((curvature_continuous h).sqrt.intervalIntegrable _ _)

/-! ### A linear change of the section coordinates -/

private def turnPot (G : Vec k ≃ₗ[ℝ] Vec k) (V : ℝ × Vec k → ℝ) (z : ℝ × Vec k) : ℝ :=
  V (z.1, G.symm z.2)

private theorem linear_bound (G : Vec k ≃ₗ[ℝ] Vec k) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x, sqNorm (G x) ≤ K * sqNorm x := by
  refine ⟨frobSq (mat G) + 1, by linarith [frobSq_nonneg (mat G)], fun x => ?_⟩
  have h1 : sqNorm (G x) ≤ frobSq (mat G) * sqNorm x := by
    unfold sqNorm frobSq
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [LogConcaveEntropy278.Affine.mat_apply]
    exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => mat G i j) x
  nlinarith [sqNorm_nonneg x]

private theorem turn_smooth (h : SmoothPotential V α β) (G : Vec k ≃ₗ[ℝ] Vec k) :
    ∃ α' β' : ℝ, SmoothPotential (turnPot G V) α' β' := by
  obtain ⟨K, hK, hKb⟩ := linear_bound G
  obtain ⟨K', hK', hKb'⟩ := linear_bound G.symm
  have hα := h.alpha_pos
  have hβ : 0 < β := hα.trans_le h.le
  have hline (z w : ℝ × Vec k) : (fun t : ℝ => turnPot G V (z + t • w)) =
      fun t : ℝ => V ((z.1, G.symm z.2) + t • (w.1, G.symm w.2)) := by
    funext t
    simp only [turnPot, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, map_add, map_smul,
      Prod.smul_mk, Prod.mk_add_mk]
  refine ⟨α * K⁻¹, β * K', by positivity, ?_, ?_, fun z w => ?_, fun z w => ?_⟩
  · calc α * K⁻¹ ≤ α * 1 := mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hK) hα.le
      _ ≤ β * K' := mul_le_mul h.le hK' zero_le_one hβ.le
  · exact h.smooth.comp (contDiff_fst.prodMk
      (G.symm.toContinuousLinearEquiv.contDiff.comp contDiff_snd))
  · rw [hline]
    refine le_trans ?_ (h.lower _ _)
    have h1 : sqNorm w.2 ≤ K * sqNorm (G.symm w.2) := by
      have := hKb (G.symm w.2); rwa [G.apply_symm_apply] at this
    have h2 : K⁻¹ * (w.1 ^ 2 + sqNorm w.2) ≤ w.1 ^ 2 + sqNorm (G.symm w.2) := by
      rw [inv_mul_le_iff₀ (by linarith)]
      nlinarith [sq_nonneg w.1]
    calc _ = α * (K⁻¹ * (w.1 ^ 2 + sqNorm w.2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hα.le
  · rw [hline]
    refine (h.upper _ _).trans ?_
    have h1 := hKb' w.2
    have h2 : w.1 ^ 2 + sqNorm (G.symm w.2) ≤ K' * (w.1 ^ 2 + sqNorm w.2) := by
      nlinarith [sq_nonneg w.1]
    calc _ ≤ β * (K' * (w.1 ^ 2 + sqNorm w.2)) := mul_le_mul_of_nonneg_left h2 hβ.le
      _ = _ := by ring

private theorem turn_mass (G : Vec k ≃ₗ[ℝ] Vec k) (V : ℝ × Vec k → ℝ) (s : ℝ) :
    lineMass (expPot (turnPot G V)) s = absDet G * lineMass (expPot V) s := by
  have h := LogConcaveEntropy278.Affine.integral_transform G 0 (fun y => expPot V (s, y))
  simp only [transform, sub_zero, integral_div] at h
  rw [div_eq_iff (LogConcaveEntropy278.Affine.abs_det_ne_zero G)] at h
  exact h.trans (mul_comm _ _)

private theorem turn_fiber (G : Vec k ≃ₗ[ℝ] Vec k) (V : ℝ × Vec k → ℝ) (s : ℝ) :
    lineFiber (expPot (turnPot G V)) s = transform G 0 (lineFiber (expPot V) s) := by
  funext y
  simp only [lineFiber, turn_mass, transform, sub_zero]
  rw [div_div, mul_comm (lineMass (expPot V) s)]
  rfl

private theorem turn_log (h : SmoothPotential V α β) (G : Vec k ≃ₗ[ℝ] Vec k) :
    lineLog (expPot (turnPot G V)) = fun s => Real.log (absDet G) + lineLog (expPot V) s := by
  funext s
  rw [lineLog, turn_mass, Real.log_mul (absDet_pos G).ne' ((lineLog_smooth h).2.2 s).ne']
  rfl

private theorem turn_numbers (h : SmoothPotential V α β) (G : Vec k ≃ₗ[ℝ] Vec k) :
    lineGamma (expPot (turnPot G V)) = lineGamma (expPot V) ∧
      curveLength (turnPot G V) = curveLength V := by
  refine ⟨?_, ?_⟩
  · simp only [lineGamma, turn_log h G]; ring
  · have hc : curvature (turnPot G V) = curvature V := by
      funext s
      have hd : deriv (lineLog (expPot (turnPot G V))) = deriv (lineLog (expPot V)) := by
        rw [turn_log h G]; funext t; exact deriv_const_add _
      simp only [curvature, hd]
    funext a b
    simp only [curveLength, hc]

private theorem turn_moments (h : SmoothPotential V α β) (G : Vec k ≃ₗ[ℝ] Vec k) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 2) :
    cov (lineFiber (expPot (turnPot G V)) s) =
      mat G * cov (lineFiber (expPot V) s) * (mat G).transpose := by
  obtain ⟨-, hl, h2, -⟩ := smooth_section h hs
  rw [turn_fiber]
  exact LogConcaveEntropy278.Affine.cov_transform G 0 hl h2

/-! ### The law of the midpoint of a coupling -/

/-- What the coupling gives for the midpoint law. -/
private theorem midpoint_law (h : SmoothPotential V α β) {c₂ R : ℝ} (hc₂ : 0 ≤ c₂) (hR : 0 ≤ R)
    {π : Measure (Vec k × Vec k)}
    (hπ : Coupling π (densityLaw (lineFiber (expPot V) 0)) (densityLaw (lineFiber (expPot V) 1)))
    (hcost : (∫ z, sqNorm ((z.1 - mean (lineFiber (expPot V) 0)) -
      (z.2 - mean (lineFiber (expPot V) 1))) ∂π) ≤ c₂ * R * curveLength V 0 1 ^ 2) :
    IsProbabilityMeasure (π.map fun z => (1 / 2 : ℝ) • (z.1 + z.2)) ∧
      lawMean (π.map fun z => (1 / 2 : ℝ) • (z.1 + z.2)) =
        (1 / 2 : ℝ) • (mean (lineFiber (expPot V) 0) + mean (lineFiber (expPot V) 1)) ∧
      frobSq (cov (lineFiber (expPot V) 0) + cov (lineFiber (expPot V) 1) -
        (2 : ℝ) • lawCov (π.map fun z => (1 / 2 : ℝ) • (z.1 + z.2))) ≤
          (c₂ * R * curveLength V 0 1 ^ 2) ^ 2 := by
  have m0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 2 := by constructor <;> norm_num
  have m1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 2 := by constructor <;> norm_num
  obtain ⟨-, l0, s0, -⟩ := smooth_section h m0
  obtain ⟨-, l1, s1, -⟩ := smooth_section h m1
  set f₀ := lineFiber (expPot V) 0
  set f₁ := lineFiber (expPot V) 1
  set a₀ := mean f₀ with ha₀
  set a₁ := mean f₁ with ha₁
  have p0 : IsProbabilityMeasure (densityLaw f₀) := l0.prob
  have p1 : IsProbabilityMeasure (densityLaw f₁) := l1.prob
  have hπp : IsProbabilityMeasure π := by
    refine ⟨?_⟩
    have := p0.measure_univ
    rw [← hπ.fst, Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at this
    exact this
  -- integrals of the two marginals
  have fst {g : Vec k → ℝ} (hg : Integrable (fun y => g y * f₀ y)) :
      Integrable (fun z => g z.1) π ∧ (∫ z, g z.1 ∂π) = ∫ y, g y * f₀ y := by
    have h1 : Integrable g (densityLaw f₀) := l0.integrable_iff.mpr hg
    have h2 : (∫ y, g y ∂densityLaw f₀) = ∫ y, g y * f₀ y := l0.integral g
    rw [← hπ.fst] at h1 h2
    exact ⟨h1.comp_measurable measurable_fst, by
      rw [← h2, integral_map measurable_fst.aemeasurable h1.aestronglyMeasurable]⟩
  have snd {g : Vec k → ℝ} (hg : Integrable (fun y => g y * f₁ y)) :
      Integrable (fun z => g z.2) π ∧ (∫ z, g z.2 ∂π) = ∫ y, g y * f₁ y := by
    have h1 : Integrable g (densityLaw f₁) := l1.integrable_iff.mpr hg
    have h2 : (∫ y, g y ∂densityLaw f₁) = ∫ y, g y * f₁ y := l1.integral g
    rw [← hπ.snd] at h1 h2
    exact ⟨h1.comp_measurable measurable_snd, by
      rw [← h2, integral_map measurable_snd.aemeasurable h1.aestronglyMeasurable]⟩
  have hmeas : Measurable fun z : Vec k × Vec k => (1 / 2 : ℝ) • (z.1 + z.2) := by fun_prop
  have hmp : IsProbabilityMeasure (π.map fun z => (1 / 2 : ℝ) • (z.1 + z.2)) :=
    inferInstance
  -- first moments
  have i0 (i : Fin k) := fst (g := fun y => y i)
    (LogConcaveEntropy278.Affine.integrable_coord l0 s0 i)
  have i1 (i : Fin k) := snd (g := fun y => y i)
    (LogConcaveEntropy278.Affine.integrable_coord l1 s1 i)
  have hmean : lawMean (π.map fun z => (1 / 2 : ℝ) • (z.1 + z.2)) = (1 / 2 : ℝ) • (a₀ + a₁) := by
    funext i
    have hc : AEStronglyMeasurable (fun y : Vec k => y i)
        (π.map fun z => (1 / 2 : ℝ) • (z.1 + z.2)) := (measurable_pi_apply i).aestronglyMeasurable
    simp only [lawMean]
    rw [integral_map hmeas.aemeasurable hc]
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [integral_const_mul, integral_add (i0 i).1 (i1 i).1, (i0 i).2, (i1 i).2]
    rfl
  refine ⟨hmp, hmean, ?_⟩
  -- centered second moments
  have j0 (i j : Fin k) := fst (g := fun y => (y i - a₀ i) * (y j - a₀ j))
    (LogConcaveEntropy278.Affine.integrable_shifted_mul l0 s0 a₀ i j)
  have j1 (i j : Fin k) := snd (g := fun y => (y i - a₁ i) * (y j - a₁ j))
    (LogConcaveEntropy278.Affine.integrable_shifted_mul l1 s1 a₁ i j)
  set D : Fin k → Vec k × Vec k → ℝ := fun i z => (z.1 i - a₀ i) - (z.2 i - a₁ i) with hD
  have hDm (i : Fin k) : Measurable (D i) := by simp only [hD]; fun_prop
  have hDsq (i : Fin k) : Integrable (fun z => D i z ^ 2) π := by
    refine (((j0 i i).1.add (j1 i i).1).const_mul 2).mono' ((hDm i).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply, hD]
    nlinarith [sq_nonneg ((z.1 i - a₀ i) + (z.2 i - a₁ i))]
  have hDmul (i j : Fin k) : Integrable (fun z => D i z * D j z) π := by
    refine ((hDsq i).add (hDsq j)).mono' ((hDm i).mul (hDm j)).aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_le]
    simp only [Pi.add_apply]
    constructor <;> nlinarith [sq_nonneg (D i z + D j z), sq_nonneg (D i z - D j z),
      sq_nonneg (D i z), sq_nonneg (D j z)]
  have hentry (i j : Fin k) : (cov f₀ + cov f₁ -
      (2 : ℝ) • lawCov (π.map fun z => (1 / 2 : ℝ) • (z.1 + z.2))) i j =
        1 / 2 * ∫ z, D i z * D j z ∂π := by
    have e0 : cov f₀ i j = ∫ z, (z.1 i - a₀ i) * (z.1 j - a₀ j) ∂π := (j0 i j).2.symm
    have e1 : cov f₁ i j = ∫ z, (z.2 i - a₁ i) * (z.2 j - a₁ j) ∂π := (j1 i j).2.symm
    have hc : AEStronglyMeasurable (fun y : Vec k => (y i - ((1 / 2 : ℝ) • (a₀ + a₁)) i) *
        (y j - ((1 / 2 : ℝ) • (a₀ + a₁)) j)) (π.map fun z => (1 / 2 : ℝ) • (z.1 + z.2)) :=
      (by fun_prop : Measurable _).aestronglyMeasurable
    have e2 : lawCov (π.map fun z => (1 / 2 : ℝ) • (z.1 + z.2)) i j =
        ∫ z, (1 / 2 * ((z.1 i - a₀ i) * (z.1 j - a₀ j)) +
          (1 / 2 * ((z.2 i - a₁ i) * (z.2 j - a₁ j)) - 1 / 4 * (D i z * D j z))) ∂π := by
      simp only [lawCov, Matrix.of_apply, hmean]
      rw [integral_map hmeas.aemeasurable hc]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, hD]
      ring
    have k0 := (j0 i j).1.const_mul (1 / 2)
    have k1 := (j1 i j).1.const_mul (1 / 2)
    have k2 := (hDmul i j).const_mul (1 / 4)
    have k3 : Integrable (fun z : Vec k × Vec k => 1 / 2 * ((z.2 i - a₁ i) * (z.2 j - a₁ j)) -
      1 / 4 * (D i z * D j z)) π := k1.sub k2
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, e2,
      integral_add k0 k3, integral_sub k1 k2, integral_const_mul, integral_const_mul,
      integral_const_mul, ← e0, ← e1]
    ring
  set S : Fin k → ℝ := fun i => ∫ z, D i z ^ 2 ∂π with hS
  have hS0 (i : Fin k) : 0 ≤ S i := integral_nonneg fun z => sq_nonneg _
  have hcs (i j : Fin k) : (∫ z, D i z * D j z ∂π) ^ 2 ≤ S i * S j := by
    have e1 := integral_mul_le_of_sq (hDsq i) (hDsq j) (hDmul i j) (Real.sqrt_nonneg (S i))
      (Real.sqrt_nonneg (S j)) (Real.sq_sqrt (hS0 i)).ge (Real.sq_sqrt (hS0 j)).ge
    have hn : Integrable (fun z => (-D i z) ^ 2) π := by simpa only [neg_sq] using hDsq i
    have hn' : Integrable (fun z => -D i z * D j z) π :=
      (hDmul i j).neg.congr (Eventually.of_forall fun z => by simp only [Pi.neg_apply, neg_mul])
    have e2 := integral_mul_le_of_sq hn (hDsq j) hn' (Real.sqrt_nonneg (S i))
      (Real.sqrt_nonneg (S j)) (by simp only [neg_sq]; exact (Real.sq_sqrt (hS0 i)).ge)
      (Real.sq_sqrt (hS0 j)).ge
    simp only [neg_mul, integral_neg] at e2
    calc _ ≤ (Real.sqrt (S i) * Real.sqrt (S j)) ^ 2 := sq_le_sq' (by linarith) e1
      _ = _ := by rw [mul_pow, Real.sq_sqrt (hS0 i), Real.sq_sqrt (hS0 j)]
  have hsum : ∑ i, S i ≤ c₂ * R * curveLength V 0 1 ^ 2 := by
    refine le_trans (le_of_eq ?_) hcost
    simp only [hS]
    rw [← integral_finsetSum _ fun i _ => hDsq i]
    rfl
  calc _ = ∑ i, ∑ j, (1 / 2 * ∫ z, D i z * D j z ∂π) ^ 2 := by simp only [frobSq, hentry]
    _ ≤ ∑ i, ∑ j, S i * S j := Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        have := hcs i j
        rw [mul_pow]
        nlinarith [mul_nonneg (hS0 i) (hS0 j)]
    _ = (∑ i, S i) ^ 2 := by rw [sq, Finset.sum_mul_sum]
    _ ≤ _ := pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => hS0 i) hsum 2

/-- The trace in the second difference is a Frobenius norm in white coordinates. -/
private theorem trace_white {B O X : Mat k} (hB : O⁻¹ = B.transpose * B) (hX : X.transpose = X) :
    (O⁻¹ * X * O⁻¹ * X).trace = frobSq (B * X * B.transpose) := by
  have ht : (B * X * B.transpose).transpose = B * X * B.transpose := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX, Matrix.mul_assoc]
  rw [frobSq_trace, ht, hB]
  calc _ = (B.transpose * (B * X * B.transpose * B * X)).trace := by
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

/-! ### The three estimates -/

/-- The constants of the pieces, in one place. -/
structure ChordPieces (c₁ c₂ c₃ c₄ : ℝ) : Prop where
  pos : 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄
  path : ∀ (k : ℕ) (V : ℝ × Vec k → ℝ) (α β : ℝ), SmoothPotential V α β → ∀ a b : ℝ, a ≤ b →
    (∀ v, quad (cov (lineFiber (expPot V) a)) v ≤
      Real.exp (c₁ * curveLength V a b) * quad (cov (lineFiber (expPot V) b)) v ∧
      quad (cov (lineFiber (expPot V) b)) v ≤
      Real.exp (c₁ * curveLength V a b) * quad (cov (lineFiber (expPot V) a)) v) ∧
    frobSq (matLog (cov (lineFiber (expPot V) a)) - matLog (cov (lineFiber (expPot V) b))) ≤
      (c₁ * curveLength V a b) ^ 2
  couple : ∀ (k : ℕ) (V : ℝ × Vec k → ℝ) (α β : ℝ), SmoothPotential V α β →
    ∀ a b R : ℝ, a ≤ b → 0 ≤ R →
      (∀ s ∈ Icc a b, ∀ v, quad (cov (lineFiber (expPot V) s)) v ≤ R * sqNorm v) →
      ∃ π : Measure (Vec k × Vec k),
        Coupling π (densityLaw (lineFiber (expPot V) a)) (densityLaw (lineFiber (expPot V) b)) ∧
        Integrable (fun z => sqNorm (z.1 - z.2)) π ∧
        (∫ z, sqNorm ((z.1 - mean (lineFiber (expPot V) a)) -
          (z.2 - mean (lineFiber (expPot V) b))) ∂π) ≤ c₂ * R * curveLength V a b ^ 2 ∧
        π.map (fun z => (1 / 2 : ℝ) • (z.1 + z.2)) ≤
          ENNReal.ofReal (Real.exp (lineLog (expPot V) ((a + b) / 2) -
            (lineLog (expPot V) a + lineLog (expPot V) b) / 2)) •
            densityLaw (lineFiber (expPot V) ((a + b) / 2))
  perturb : ∀ (k : ℕ) (f : Vec k → ℝ) (R γ : ℝ) (ν : Measure (Vec k)), FiberDensity f → 0 ≤ R →
      (∀ v, quad (cov f) v ≤ R * sqNorm v) → 0 ≤ γ → γ ≤ 1 / 4 → IsProbabilityMeasure ν →
      ν ≤ ENNReal.ofReal (Real.exp γ) • densityLaw f →
        sqNorm (lawMean ν - mean f) ≤ c₃ * R * defect γ ^ 2 ∧
        frobSq (lawCov ν - cov f) ≤ c₃ * R ^ 2 * defect γ ^ 2
  second : ∀ (k : ℕ) (A B O : Mat k) (c α β : ℝ),
    A.PosDef → B.PosDef → O.PosDef → 0 < c → c ≤ 1 → 0 ≤ α → 0 ≤ β →
    (∀ v, c * quad O v ≤ quad A v ∧ quad A v ≤ c⁻¹ * quad O v) →
    (∀ v, c * quad O v ≤ quad B v ∧ quad B v ≤ c⁻¹ * quad O v) →
    (O⁻¹ * (A + B - (2 : ℝ) • O) * O⁻¹ * (A + B - (2 : ℝ) • O)).trace ≤ α ^ 2 →
    (O⁻¹ * (A - O) * O⁻¹ * (A - O)).trace ≤ β →
    (O⁻¹ * (B - O) * O⁻¹ * (B - O)).trace ≤ β →
    frobSq (matLog A + matLog B - (2 : ℝ) • matLog O) ≤ (c₄ * c⁻¹ ^ 4 * (α + β)) ^ 2

section Estimates

variable {c₁ c₂ c₃ c₄ : ℝ} (hP : ChordPieces c₁ c₂ c₃ c₄) (h : SmoothPotential V α β)

include hP h

/-- The order of the covariances on `[0,1]`. -/
private theorem order {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (v : Vec k) :
    quad (cov (lineFiber (expPot V) s)) v ≤
      Real.exp (c₁ * curveLength V 0 1) * quad (cov (lineFiber (expPot V) t)) v := by
  have hsec {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ quad (cov (lineFiber (expPot V) x)) v :=
    quad_nonneg (smooth_section h ⟨by linarith [hx.1], by linarith [hx.2]⟩).2.2.2 v
  have hc := hP.pos.1.le
  rcases le_total s t with hst | hst
  · refine ((hP.path k V α β h s t hst).1 v).1.trans (mul_le_mul_of_nonneg_right ?_ (hsec ht))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (curve_mono h hs.1 hst ht.2) hc)
  · refine ((hP.path k V α β h t s hst).1 v).2.trans (mul_le_mul_of_nonneg_right ?_ (hsec ht))
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (curve_mono h ht.1 hst hs.2) hc)

/-- The distance of two logarithms on `[0,1]`. -/
private theorem log_dist {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    frobSq (matLog (cov (lineFiber (expPot V) s)) - matLog (cov (lineFiber (expPot V) t))) ≤
      (c₁ * curveLength V 0 1) ^ 2 := by
  have hc := hP.pos.1.le
  have hsymm (A B : Mat k) : frobSq (A - B) = frobSq (B - A) := by
    simp only [frobSq, Matrix.sub_apply]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rcases le_total s t with hst | hst
  · exact (hP.path k V α β h s t hst).2.trans (pow_le_pow_left₀
      (mul_nonneg hc (curve_nonneg V hst))
      (mul_le_mul_of_nonneg_left (curve_mono h hs.1 hst ht.2) hc) 2)
  · rw [hsymm]
    exact (hP.path k V α β h t s hst).2.trans (pow_le_pow_left₀
      (mul_nonneg hc (curve_nonneg V hst))
      (mul_le_mul_of_nonneg_left (curve_mono h ht.1 hst hs.2) hc) 2)

/-- The midpoint law for a bound `R` of the covariances. -/
private theorem exists_midpoint {R : ℝ} (hR : 0 ≤ R)
    (hq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, quad (cov (lineFiber (expPot V) s)) v ≤ R * sqNorm v) :
    ∃ ν : Measure (Vec k), IsProbabilityMeasure ν ∧
      ν ≤ ENNReal.ofReal (Real.exp (lineGamma (expPot V))) •
        densityLaw (lineFiber (expPot V) (1 / 2)) ∧
      lawMean ν = (1 / 2 : ℝ) • (mean (lineFiber (expPot V) 0) + mean (lineFiber (expPot V) 1)) ∧
      frobSq (cov (lineFiber (expPot V) 0) + cov (lineFiber (expPot V) 1) - (2 : ℝ) • lawCov ν) ≤
        (c₂ * R * curveLength V 0 1 ^ 2) ^ 2 := by
  obtain ⟨π, h1, -, h3, h4⟩ := hP.couple k V α β h 0 1 R zero_le_one hR hq
  obtain ⟨n1, n2, n3⟩ := midpoint_law h hP.pos.2.1.le hR h1 h3
  rw [zero_add] at h4
  exact ⟨_, n1, h4, n2, n3⟩

/-- The comparison in white coordinates for a small defect. -/
private theorem white_estimate (hγ0 : 0 ≤ lineGamma (expPot V)) (hγ : lineGamma (expPot V) ≤ 1 / 4)
    (hone : cov (lineFiber (expPot V) (1 / 2)) = 1) :
    frobSq (cov (lineFiber (expPot V) 0) + cov (lineFiber (expPot V) 1) - (2 : ℝ) • (1 : Mat k)) ≤
      2 * (c₂ * Real.exp (c₁ * curveLength V 0 1) * curveLength V 0 1 ^ 2) ^ 2 +
        8 * c₃ * defect (lineGamma (expPot V)) ^ 2 ∧
    ∀ s ∈ Icc (0 : ℝ) 1, frobSq (cov (lineFiber (expPot V) s) - 1) ≤
      Real.exp (c₁ * curveLength V 0 1) ^ 2 * (c₁ * curveLength V 0 1) ^ 2 := by
  have hh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hq1 (v : Vec k) : quad (1 : Mat k) v = sqNorm v := by
    rw [quad_dot, Matrix.one_mulVec]; simp only [sqNorm, dotProduct, pow_two]
  have hL := curve_nonneg V zero_le_one
  have hexp : 1 ≤ Real.exp (c₁ * curveLength V 0 1) :=
    Real.one_le_exp (mul_nonneg hP.pos.1.le hL)
  have hq : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, quad (cov (lineFiber (expPot V) s)) v ≤
      Real.exp (c₁ * curveLength V 0 1) * sqNorm v := fun s hs v => by
    have := order hP h hs hh v
    rwa [hone, hq1] at this
  constructor
  · obtain ⟨ν, n1, n2, n3, n4⟩ := exists_midpoint hP h (Real.exp_pos _).le hq
    have hfd := (smooth_section h (s := 1 / 2) (by constructor <;> norm_num)).1
    have hp := (hP.perturb k _ 1 _ ν hfd zero_le_one (fun v => by rw [hone, hq1, one_mul])
      hγ0 hγ n1 n2).2
    rw [hone, one_pow, mul_one] at hp
    have he : cov (lineFiber (expPot V) 0) + cov (lineFiber (expPot V) 1) - (2 : ℝ) • (1 : Mat k) =
        (cov (lineFiber (expPot V) 0) + cov (lineFiber (expPot V) 1) - (2 : ℝ) • lawCov ν) +
          (2 : ℝ) • (lawCov ν - 1) := by rw [smul_sub]; abel
    rw [he]
    refine (frobSq_add_le _ _).trans ?_
    rw [frobSq_smul]
    linarith
  · intro s hs
    have hpd := (smooth_section h (s := s) ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2.2
    refine (frobSq_sub_one_le hpd hexp (hq s hs)).trans ?_
    have := log_dist hP h hs hh
    rw [hone, matLog_one, sub_zero] at this
    exact mul_le_mul_of_nonneg_left this (sq_nonneg _)

/-- The second difference for a small defect. -/
private theorem second_small (hγ0 : 0 ≤ lineGamma (expPot V)) (hγ : lineGamma (expPot V) ≤ 1 / 4)
    (hτ : 0 ≤ lineTau (expPot V)) :
    frobSq (matLog (cov (lineFiber (expPot V) 0)) + matLog (cov (lineFiber (expPot V) 1)) -
      (2 : ℝ) • matLog (cov (lineFiber (expPot V) (1 / 2)))) ≤
      (c₄ * (6 * (2 * c₂ + c₁ ^ 2) + 3 * (1 + c₃)) *
        Real.exp (6 * (c₁ * curveLength V 0 1)) * (1 + lineTau (expPot V)) *
          defect (lineGamma (expPot V))) ^ 2 := by
  obtain ⟨p1, p2, p3, p4⟩ := hP.pos
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have mh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hsec {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (cov (lineFiber (expPot V) s)).PosDef :=
    (smooth_section h ⟨by linarith [hs.1], by linarith [hs.2]⟩).2.2.2
  set L := curveLength V 0 1 with hLdef
  set D := defect (lineGamma (expPot V)) with hD
  set τ := lineTau (expPot V) with hτd
  have hL : 0 ≤ L := curve_nonneg V zero_le_one
  have hD0 : 0 ≤ D := defect_nonneg hγ0
  set E := Real.exp (c₁ * L) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (mul_nonneg p1.le hL)
  have hE0 : 0 < E := Real.exp_pos _
  -- white coordinates
  obtain ⟨G, hG1, hG2⟩ := exists_whitening (hsec mh)
  obtain ⟨α', β', h'⟩ := turn_smooth h G
  obtain ⟨n1, n2⟩ := turn_numbers h G
  have hcov {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) := turn_moments h G (s := s)
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hw := white_estimate hP h' (by rw [n1]; exact hγ0) (by rw [n1]; exact hγ)
    (by rw [hcov mh, hG1])
  rw [n1, n2, hcov m0, hcov m1] at hw
  obtain ⟨w1, w2⟩ := hw
  have w20 := w2 0 m0
  have w21 := w2 1 m1
  rw [hcov m0] at w20
  rw [hcov m1] at w21
  have hsymm {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
      (cov (lineFiber (expPot V) s)).transpose = cov (lineFiber (expPot V) s) :=
    (hsec hs).isHermitian.isSymm.eq
  set A := cov (lineFiber (expPot V) 0) with hA
  set B := cov (lineFiber (expPot V) 1) with hB
  set O := cov (lineFiber (expPot V) (1 / 2)) with hO
  have hL2 : L ^ 2 ≤ 6 * ((1 + τ) * D) :=
    (curveLength_sq_le h).trans (mul_le_mul_of_nonneg_left (chordCost_le_defect hγ0 hτ) (by norm_num))
  -- the two numbers of the matrix lemma
  set a : ℝ := 2 * c₂ * E * L ^ 2 + 3 * (1 + c₃) * D with ha
  set b : ℝ := E ^ 2 * (c₁ * L) ^ 2 with hb
  have ha0 : 0 ≤ a := by positivity
  have hb0 : 0 ≤ b := by positivity
  have t1 : (O⁻¹ * (A + B - (2 : ℝ) • O) * O⁻¹ * (A + B - (2 : ℝ) • O)).trace ≤ a ^ 2 := by
    rw [trace_white hG2 (by
      rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul, hsymm m0, hsymm m1,
        hsymm mh])]
    have he : mat G * (A + B - (2 : ℝ) • O) * (mat G).transpose =
        mat G * A * (mat G).transpose + mat G * B * (mat G).transpose - (2 : ℝ) • (1 : Mat k) := by
      rw [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_smul,
        Matrix.smul_mul, hG1]
    rw [he]
    refine w1.trans ?_
    have e1 : 0 ≤ c₂ * E * L ^ 2 := by positivity
    have e2 : 8 * c₃ * D ^ 2 ≤ (3 * (1 + c₃) * D) ^ 2 := by
      have : 8 * c₃ ≤ (3 * (1 + c₃)) ^ 2 := by nlinarith
      calc _ ≤ (3 * (1 + c₃)) ^ 2 * D ^ 2 := mul_le_mul_of_nonneg_right this (sq_nonneg _)
        _ = _ := by ring
    have e3 : 0 ≤ 3 * (1 + c₃) * D := by positivity
    rw [ha]
    nlinarith [mul_nonneg e1 e3]
  have t2 {X : Mat k} (hX : X.transpose = X)
      (hw : frobSq (mat G * X * (mat G).transpose - 1) ≤ E ^ 2 * (c₁ * L) ^ 2) :
      (O⁻¹ * (X - O) * O⁻¹ * (X - O)).trace ≤ b := by
    rw [trace_white hG2 (by rw [Matrix.transpose_sub, hX, hsymm mh]), Matrix.mul_sub, Matrix.sub_mul,
      hG1]
    exact hw
  have hinv : (E⁻¹)⁻¹ = E := inv_inv E
  have hord {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (v : Vec k) :
      E⁻¹ * quad O v ≤ quad (cov (lineFiber (expPot V) s)) v ∧
        quad (cov (lineFiber (expPot V) s)) v ≤ (E⁻¹)⁻¹ * quad O v := by
    rw [hinv]
    exact ⟨(inv_mul_le_iff₀ hE0).mpr (order hP h mh hs v), order hP h hs mh v⟩
  have hmain := hP.second k A B O E⁻¹ a b (hsec m0) (hsec m1) (hsec mh) (inv_pos.mpr hE0)
    (inv_le_one_of_one_le₀ hE1) ha0 hb0 (hord m0) (hord m1) t1 (t2 (hsymm m0) w20)
    (t2 (hsymm m1) w21)
  rw [hinv] at hmain
  refine hmain.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  have hab : a + b ≤ E ^ 2 * ((6 * (2 * c₂ + c₁ ^ 2) + 3 * (1 + c₃)) * (1 + τ) * D) := by
    have hE2 : E ≤ E ^ 2 := by nlinarith
    have hE3 : 1 ≤ E ^ 2 := one_le_pow₀ hE1
    have x1 : 2 * c₂ * E * L ^ 2 ≤ E ^ 2 * (2 * c₂ * (6 * ((1 + τ) * D))) := by
      calc 2 * c₂ * E * L ^ 2 = E * (2 * c₂ * L ^ 2) := by ring
        _ ≤ _ := mul_le_mul hE2 (mul_le_mul_of_nonneg_left hL2 (by positivity)) (by positivity)
          (by positivity)
    have x2 : b ≤ E ^ 2 * (c₁ ^ 2 * (6 * ((1 + τ) * D))) := by
      rw [hb, mul_pow]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hL2 (sq_nonneg _)) (by positivity)
    have x3 : 3 * (1 + c₃) * D ≤ E ^ 2 * (3 * (1 + c₃) * ((1 + τ) * D)) := by
      have : D ≤ (1 + τ) * D := by nlinarith
      calc _ ≤ 1 * (3 * (1 + c₃) * ((1 + τ) * D)) := by
            rw [one_mul]; exact mul_le_mul_of_nonneg_left this (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_right hE3 (by positivity)
    calc a + b ≤ _ := add_le_add (add_le_add x1 x3) x2
      _ = _ := by ring
  have hE6 : Real.exp (6 * (c₁ * L)) = E ^ 4 * E ^ 2 := by
    rw [hE, ← pow_add, ← Real.exp_nat_mul]; norm_num
  calc c₄ * E ^ 4 * (a + b) ≤ c₄ * E ^ 4 *
        (E ^ 2 * ((6 * (2 * c₂ + c₁ ^ 2) + 3 * (1 + c₃)) * (1 + τ) * D)) :=
        mul_le_mul_of_nonneg_left hab (by positivity)
    _ = _ := by rw [hE6]; ring

end Estimates

/-- The numbers of the second difference for a large defect. -/
private theorem large_second {c C t L D : ℝ} (hc : 0 ≤ c) (hC1 : 1 ≤ C) (hcC : 19 * c ≤ C)
    (ht : 0 ≤ t) (hL : L ^ 2 ≤ 3 * t) (hD : 1 / 4 ≤ D) :
    2 * (c * L) ^ 2 + 2 * (c * L) ^ 2 ≤ (C * Real.exp (C * t) * D) ^ 2 := by
  have hCt : 0 ≤ C * t := mul_nonneg (by linarith) ht
  have e3 : 2 * (c * L) ^ 2 + 2 * (c * L) ^ 2 ≤ 12 * c ^ 2 * t := by
    have := mul_le_mul_of_nonneg_left hL (sq_nonneg c)
    calc _ = 4 * (c ^ 2 * L ^ 2) := by ring
      _ ≤ 4 * (c ^ 2 * (3 * t)) := by linarith
      _ = _ := by ring
  have e4 : C * t ≤ Real.exp (C * t) := by linarith [Real.add_one_le_exp (C * t)]
  have e5 : 1 ≤ Real.exp (C * t) := Real.one_le_exp hCt
  have e7 : C * t ≤ Real.exp (C * t) ^ 2 :=
    e4.trans (by rw [sq]; exact le_mul_of_one_le_left (by linarith) e5)
  have e8 : (1 / 4 : ℝ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by norm_num) hD 2
  have e6 : C ^ 2 * (C * t) * (1 / 4) ^ 2 ≤ (C * Real.exp (C * t) * D) ^ 2 := by
    rw [mul_pow, mul_pow]
    exact mul_le_mul (mul_le_mul_of_nonneg_left e7 (sq_nonneg C)) e8 (by positivity) (by positivity)
  have f1 : (19 * c) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ (by positivity) hcC 2
  have f2 : 192 * c ^ 2 ≤ C ^ 2 * C := by
    calc 192 * c ^ 2 ≤ (19 * c) ^ 2 := by nlinarith [sq_nonneg c]
      _ ≤ C ^ 2 := f1
      _ ≤ _ := le_mul_of_one_le_right (sq_nonneg C) hC1
  have f3 := mul_le_mul_of_nonneg_right f2 ht
  have f4 : 12 * c ^ 2 * t ≤ C ^ 2 * (C * t) * (1 / 4) ^ 2 := by linarith
  exact e3.trans (f4.trans e6)

/-- The exponential factor of a small defect. -/
private theorem small_second {c C t L : ℝ} (hc : 0 ≤ c) (hcC : 18 * c + 1 ≤ C) (ht : 0 ≤ t)
    (hL : L ≤ 1 + 3 * t) :
    Real.exp (6 * (c * L)) * (1 + t) ≤ Real.exp (6 * c) * Real.exp (C * t) := by
  have e2 : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  refine (mul_le_mul_of_nonneg_left e2 (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have e3 := mul_le_mul_of_nonneg_left hL hc
  have e4 := mul_le_mul_of_nonneg_right hcC ht
  calc 6 * (c * L) + t ≤ 6 * (c * (1 + 3 * t)) + t := by linarith
    _ = 6 * c + (18 * c + 1) * t := by ring
    _ ≤ _ := by linarith

/-- The factors of the means. -/
private theorem mean_factor {c C t K E : ℝ} (hE : E ≤ Real.exp c * Real.exp (3 * c * t))
    (hC1 : 1 ≤ C) (hcC : 3 * c ≤ C) (ht : 0 ≤ t) (hK0 : 0 ≤ K) (hK : K * Real.exp c ≤ C) :
    K * E ≤ C ^ 2 * Real.exp (C * t) := by
  have hx : Real.exp (3 * c * t) ≤ Real.exp (C * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hcC ht)
  calc K * E ≤ K * (Real.exp c * Real.exp (C * t)) :=
        mul_le_mul_of_nonneg_left (hE.trans (mul_le_mul_of_nonneg_left hx (Real.exp_pos _).le)) hK0
    _ = K * Real.exp c * Real.exp (C * t) := by ring
    _ ≤ C * Real.exp (C * t) := mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_right (by rw [sq]; exact le_mul_of_one_le_left (by linarith) hC1)
        (Real.exp_pos _).le

/-- The chord bounds for smooth potentials. -/
theorem chordBounds_smooth (hSZ : Inputs.SongZhang) : ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℕ) (V : ℝ × Vec k → ℝ) (α β : ℝ), SmoothPotential V α β →
      ChordBounds C (expPot V) := by
  obtain ⟨c₁, p1, h1⟩ := covariance_path hSZ
  obtain ⟨c₂, p2, h2⟩ := centered_coupling hSZ
  obtain ⟨c₃, p3, h3⟩ := perturbed_moments hSZ
  obtain ⟨c₄, p4, h4⟩ := frobSq_log_second_le
  have hP : ChordPieces c₁ c₂ c₃ c₄ := ⟨⟨p1, p2, p3, p4⟩, h1, h2, h3, h4⟩
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ, K₀ = c₄ * (6 * (2 * c₂ + c₁ ^ 2) + 3 * (1 + c₃)) := ⟨_, rfl⟩
  have hK₀0 : 0 < K₀ := by rw [hK₀]; positivity
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 1 + 6 * c₁ ^ 2 + 19 * c₁ + K₀ * Real.exp (6 * c₁) +
    4 * c₃ * Real.exp c₁ + 64 * Real.exp c₁ := ⟨_, rfl⟩
  have q1 : 0 < c₁ ^ 2 := by positivity
  have q2 : 0 < K₀ * Real.exp (6 * c₁) := by positivity
  have q3 : 0 < 4 * c₃ * Real.exp c₁ := by positivity
  have q4 : 0 < 64 * Real.exp c₁ := by positivity
  have hC1 : 1 ≤ C := by linarith
  have hC0 : 0 < C := by linarith
  refine ⟨C, hC0, fun k V α β h => ?_⟩
  obtain ⟨hγ0, hτ0, hγτ⟩ := line_gamma_tau h
  have hL := curve_nonneg V zero_le_one
  set γ := lineGamma (expPot V) with hγd
  set τ := lineTau (expPot V) with hτd
  set L := curveLength V 0 1 with hLd
  have hD0 : 0 ≤ defect γ := defect_nonneg hγ0
  have hcc := curveLength_sq_le h
  have hL2 : L ^ 2 ≤ 3 * τ := hcc.trans (by linarith [chordCost_le_half hγ0 hτ0])
  have hL1 : L ≤ 1 + 3 * τ := by nlinarith [sq_nonneg (L - 1)]
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have mh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hEl : Real.exp (c₁ * L) ≤ Real.exp c₁ * Real.exp (3 * c₁ * τ) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hL1 p1.le])
  have hCτ : 0 ≤ C * τ := mul_nonneg hC0.le hτ0
  refine ⟨?_, ?_, fun R hR hq => ?_⟩
  · -- the first difference
    refine (log_dist hP h m0 m1).trans ?_
    calc (c₁ * L) ^ 2 = c₁ ^ 2 * L ^ 2 := mul_pow _ _ _
      _ ≤ c₁ ^ 2 * (6 * chordCost γ τ) := mul_le_mul_of_nonneg_left hcc (sq_nonneg _)
      _ = 6 * c₁ ^ 2 * chordCost γ τ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (chordCost_nonneg hγ0 hτ0)
  · -- the second difference
    rcases le_or_gt γ (1 / 4) with hγ | hγ
    · refine (second_small hP h hγ0 hγ hτ0).trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      have e1 := small_second (C := C) p1.le (by linarith) hτ0 hL1
      calc _ = K₀ * (Real.exp (6 * (c₁ * L)) * (1 + τ)) * defect γ := by rw [hK₀]; ring
        _ ≤ K₀ * (Real.exp (6 * c₁) * Real.exp (C * τ)) * defect γ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e1 hK₀0.le) hD0
        _ = K₀ * Real.exp (6 * c₁) * (Real.exp (C * τ) * defect γ) := by ring
        _ ≤ C * (Real.exp (C * τ) * defect γ) := mul_le_mul_of_nonneg_right (by linarith)
            (mul_nonneg (Real.exp_pos _).le hD0)
        _ = _ := by ring
    · have hd : 1 / 4 ≤ defect γ := hγ.le.trans (le_defect hγ0)
      have e1 := log_dist hP h m0 mh
      have e2 := log_dist hP h m1 mh
      have he : matLog (cov (lineFiber (expPot V) 0)) + matLog (cov (lineFiber (expPot V) 1)) -
          (2 : ℝ) • matLog (cov (lineFiber (expPot V) (1 / 2))) =
          (matLog (cov (lineFiber (expPot V) 0)) - matLog (cov (lineFiber (expPot V) (1 / 2)))) +
          (matLog (cov (lineFiber (expPot V) 1)) - matLog (cov (lineFiber (expPot V) (1 / 2)))) := by
        rw [two_smul]; abel
      rw [he]
      refine (frobSq_add_le _ _).trans ?_
      have e3 := large_second (C := C) p1.le hC1 (by linarith) hτ0 hL2 hd
      linarith
  · -- the means
    set E := Real.exp (c₁ * L) with hE
    have hq' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, quad (cov (lineFiber (expPot V) s)) v ≤
        E * R * sqNorm v := fun s hs v => by
      calc _ ≤ E * quad (cov (lineFiber (expPot V) 0)) v := order hP h hs m0 v
        _ ≤ E * (R * sqNorm v) := mul_le_mul_of_nonneg_left (hq v) (Real.exp_pos _).le
        _ = _ := by ring
    have hER : 0 ≤ E * R := mul_nonneg (Real.exp_pos _).le hR
    obtain ⟨ν, n1, n2, n3, -⟩ := exists_midpoint hP h hER hq'
    have hfd := (smooth_section h (s := 1 / 2) (by constructor <;> norm_num)).1
    have he : mean (lineFiber (expPot V) 0) + mean (lineFiber (expPot V) 1) -
        (2 : ℝ) • mean (lineFiber (expPot V) (1 / 2)) =
        (2 : ℝ) • (lawMean ν - mean (lineFiber (expPot V) (1 / 2))) := by
      rw [n3, smul_sub, smul_smul]; norm_num
    rw [he, sqNorm_smul]
    have hx1 : 1 ≤ Real.exp (C * τ) := Real.one_le_exp hCτ
    have hxx : Real.exp (C * τ) ≤ Real.exp (C * τ) ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_left (Real.exp_pos _).le hx1
    rcases le_or_gt γ (1 / 4) with hγ | hγ
    · have e1 := (hP.perturb k _ _ _ ν hfd hER (hq' _ mh) hγ0 hγ n1 n2).1
      have e2 : 4 * c₃ * E ≤ (C * Real.exp (C * τ)) ^ 2 := by
        rw [mul_pow]
        exact (mean_factor (K := 4 * c₃) hEl hC1 (by linarith) hτ0 (by positivity)
          (by linarith)).trans (mul_le_mul_of_nonneg_left hxx (sq_nonneg _))
      calc _ ≤ 2 ^ 2 * (c₃ * (E * R) * defect γ ^ 2) := mul_le_mul_of_nonneg_left e1 (by norm_num)
        _ = 4 * c₃ * E * (R * defect γ ^ 2) := by ring
        _ ≤ (C * Real.exp (C * τ)) ^ 2 * (R * defect γ ^ 2) :=
            mul_le_mul_of_nonneg_right e2 (mul_nonneg hR (sq_nonneg _))
        _ = _ := by ring
    · have e1 := perturbed_mean_crude hfd hER (hq' _ mh) n1 n2
      have hd : 1 / 4 ≤ defect γ := hγ.le.trans (le_defect hγ0)
      have e2 : 64 * (Real.exp γ * E) ≤ (C * Real.exp (C * τ)) ^ 2 := by
        have f0 : γ ≤ C * τ := by
          have : τ ≤ C * τ := le_mul_of_one_le_left hτ0 hC1
          linarith
        have f2 := mean_factor (K := 64) hEl hC1 (by linarith) hτ0 (by norm_num) (by linarith)
        calc 64 * (Real.exp γ * E) = Real.exp γ * (64 * E) := by ring
          _ ≤ Real.exp (C * τ) * (C ^ 2 * Real.exp (C * τ)) :=
              mul_le_mul (Real.exp_le_exp.mpr f0) f2 (mul_nonneg (by norm_num) (Real.exp_pos _).le)
                (Real.exp_pos _).le
          _ = _ := by ring
      have e3 : (1 / 4 : ℝ) ^ 2 ≤ defect γ ^ 2 := pow_le_pow_left₀ (by norm_num) hd 2
      calc _ ≤ 2 ^ 2 * (Real.exp γ * (E * R)) := mul_le_mul_of_nonneg_left e1 (by norm_num)
        _ = 64 * (Real.exp γ * E) * (R * (1 / 4) ^ 2) := by ring
        _ ≤ (C * Real.exp (C * τ)) ^ 2 * (R * defect γ ^ 2) :=
            mul_le_mul e2 (mul_le_mul_of_nonneg_left e3 hR) (by positivity) (sq_nonneg _)
        _ = _ := by ring

end CubeMarginal
