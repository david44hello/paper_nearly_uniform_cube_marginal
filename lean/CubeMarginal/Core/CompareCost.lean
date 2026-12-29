-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Chord
public import CubeMarginal.Core.CompareDefs
public import CubeMarginal.Core.CompareLogOnly
public import CubeMarginal.Core.CompareMean
public import CubeMarginal.Core.MatrixLogFirst
public import CubeMarginal.Core.MatrixLogContinuous
public import CubeMarginal.Core.MatrixLogSecond
public import CubeMarginal.Core.BaseFirst
public import CubeMarginal.Core.BaseTail
public import CubeMarginal.Core.BaseGap
public import CubeMarginal.Core.CompareTools

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CubeMarginal

/-- Young's inequality for a weight `W ≥ 1`, scaled by `lam`. -/
private theorem cost_young {p₀ W s lam : ℝ} {n : ℕ} (hp : 2 < p₀) (hn : p₀ / (p₀ - 2) ≤ n)
    (hW : 1 ≤ W) (hs : 0 ≤ s) (hl : 0 < lam) :
    W * s ≤ lam * W ^ n + lam ^ (1 - p₀ / 2) * s ^ (p₀ / 2) := by
  have h2 : 0 < p₀ - 2 := by linarith
  have hconj : (p₀ / (p₀ - 2)).HolderConjugate (p₀ / 2) := by
    rw [Real.holderConjugate_iff]
    constructor
    · rw [lt_div_iff₀ h2]; linarith
    · rw [inv_div, inv_div]; field_simp; ring
  have hy := Real.young_inequality_of_nonneg (by linarith : 0 ≤ W) (by positivity : 0 ≤ s / lam) hconj
  have h1 : W ^ (p₀ / (p₀ - 2)) / (p₀ / (p₀ - 2)) ≤ W ^ n := by
    calc _ ≤ W ^ (p₀ / (p₀ - 2)) := div_le_self (by positivity) hconj.lt.le
      _ ≤ W ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hW hn
      _ = W ^ n := Real.rpow_natCast _ _
  have h3 : (s / lam) ^ (p₀ / 2) / (p₀ / 2) ≤ (s / lam) ^ (p₀ / 2) :=
    div_le_self (by positivity) hconj.symm.lt.le
  have h4 : lam * (s / lam) ^ (p₀ / 2) = lam ^ (1 - p₀ / 2) * s ^ (p₀ / 2) := by
    rw [Real.div_rpow hs hl.le, Real.rpow_sub hl, Real.rpow_one]; ring
  calc W * s = lam * (W * (s / lam)) := by field_simp
    _ ≤ lam * (W ^ n + (s / lam) ^ (p₀ / 2)) :=
        mul_le_mul_of_nonneg_left (hy.trans (add_le_add h1 h3)) hl.le
    _ = _ := by rw [mul_add, h4]

/-- The weighted cost of the conditional means and covariances, for a law in normalized
section coordinates. -/
theorem setup_cost (p₀ C₀ : ℝ) : ∃ ε₀ C : ℝ,
    0 < ε₀ ∧ 0 < C ∧ ∀ (d k : ℕ) (p : Vec d × Vec k → ℝ) (r ε : ℝ)
      (π : Measure (Vec d × Vec d)), Setup p₀ C₀ p r ε π → 0 < ε → ε ≤ ε₀ →
      (∫ x, Real.exp (logRatio p x) *
        ((cov (fiber p x) - 1).trace - Real.log (cov (fiber p x)).det +
          sqNorm (mean (fiber p x) - affProj (fun y => mean (fiber p y)) x)) ∂cubeProb d) ≤
        C * Lam ε * Delta p := by
  by_cases hp : 2 < p₀
  swap
  · exact ⟨1, 1, one_pos, one_pos, fun d k p r ε π h => absurd h.exponent.1 hp⟩
  obtain ⟨n, hn⟩ := exists_nat_ge (p₀ / (p₀ - 2))
  obtain ⟨e₁, C₁, he₁, hC₁, hlogm⟩ := log_moment p₀ C₀
  obtain ⟨e₂, C₂, he₂, hC₂, hmeanm⟩ := mean_moment p₀ C₀
  obtain ⟨e₃, C₃, he₃, -, hfirst⟩ := base_first
  obtain ⟨e₄, C₄, he₄, hC₄, hbad⟩ := bad_moment p₀ C₀ n n (Nat.cast_nonneg n)
  refine ⟨min (min e₁ e₂) (min e₃ (min e₄ 1)), Real.exp 1 * (1 + Real.exp 2) * (C₁ + C₂) + (2 * C₄ + (C₁ + C₂)),
    lt_min (lt_min he₁ he₂) (lt_min he₃ (lt_min he₄ one_pos)), by positivity,
    fun d k p r ε π h h0 hle => ?_⟩
  have l1 : ε ≤ e₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have l2 : ε ≤ e₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have l3 : ε ≤ e₃ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have l5 : ε ≤ min e₄ 1 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have l4 : ε ≤ e₄ := l5.trans (min_le_left _ _)
  have hε1 : ε ≤ 1 := l5.trans (min_le_right _ _)
  have hΔ : 0 ≤ Delta p := (hfirst d _ ε r h.profile l3).1
  have hL : 0 < Real.log (2 / ε) := Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)
  set lam : ℝ := Lam ε with hlam
  have hlam0 : 0 < lam := mul_pos h0 (pow_pos hL 4)
  set F : Vec d → ℝ := fun x => frobSq (matLog (cov (fiber p x))) with hF
  set N : Vec d → ℝ :=
    fun x => sqNorm (mean (fiber p x) - affProj (fun y => mean (fiber p y)) x) with hN
  have hF0 (x : Vec d) : 0 ≤ F x := frobSq_nonneg _
  have hN0 (x : Vec d) : 0 ≤ N x := sqNorm_nonneg _
  have huc := h.profile.continuousOn_cube
  have hSc : ContinuousOn (fun x => cov (fiber p x)) (cube d) :=
    h.regular.cov_continuous.mono h.cube_box
  have hent {A : Vec d → Mat k} (hA : ContinuousOn A (cube d)) (i j : Fin k) :
      ContinuousOn (fun x => A x i j) (cube d) := continuousOn_pi.mp (continuousOn_pi.mp hA i) j
  have hFc : ContinuousOn F (cube d) := by
    simp only [hF, frobSq]
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hent h.log_continuous i j).pow 2
  have hAff : Continuous fun x => affProj (fun y => mean (fiber p y)) x := by
    unfold affProj; fun_prop
  have hNc : ContinuousOn N (cube d) := by
    simp only [hN, sqNorm]
    exact continuousOn_finsetSum _ fun i _ => ContinuousOn.pow
      ((continuousOn_pi.mp (h.regular.mean_continuous.mono h.cube_box) i).sub
        ((continuous_apply i).comp hAff).continuousOn) 2
  have hJc : ContinuousOn (fun x => (cov (fiber p x) - 1).trace -
      Real.log (cov (fiber p x)).det) (cube d) := by
    refine ContinuousOn.sub ?_ (ContinuousOn.log ?_ fun x hx => (h.posDef (h.cube_box hx)).det_pos.ne')
    · simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply]
      exact continuousOn_finsetSum _ fun i _ => (hent hSc i i).sub continuousOn_const
    · exact (Continuous.matrix_det continuous_id).comp_continuousOn hSc
  set W : Vec d → ℝ := fun x => Real.exp (logRatio p x + ε) * (1 + topVar p x) with hW
  have hWn : ContinuousOn (fun x => (1 + topVar p x) ^ n * Real.exp (n * (logRatio p x + ε)))
      (cube d) := ((continuousOn_const.add h.topVar_continuous).pow n).mul
    (continuousOn_const.mul (huc.add continuousOn_const)).rexp
  obtain ⟨b1, b2⟩ := h.bad_indicator hWn
  have hq : 0 ≤ p₀ / 2 := by linarith
  have iF := integrable_cube hFc
  have iN := integrable_cube hNc
  have iFq := integrable_cube (hFc.rpow_const fun x _ => Or.inr hq)
  have iNq := integrable_cube (hNc.rpow_const fun x _ => Or.inr hq)
  have hpt : ∀ᵐ x ∂cubeProb d, Real.exp (logRatio p x) *
        ((cov (fiber p x) - 1).trace - Real.log (cov (fiber p x)).det + N x) ≤
      Real.exp 1 * (1 + Real.exp 2) * (F x + N x) + (2 * lam * (badSet p).indicator (fun x =>
        (1 + topVar p x) ^ n * Real.exp (n * (logRatio p x + ε))) x +
          lam ^ (1 - p₀ / 2) * (F x ^ (p₀ / 2) + N x ^ (p₀ / 2))) := by
    filter_upwards [ae_mem_cube d] with x hx
    have hR := h.topVar_nonneg hx
    have hJ := trace_sub_logdet_le (h.posDef (h.cube_box hx)) (R := 1 + topVar p x) (by linarith)
      fun v => (quad_le_topVar p x v).trans
        (mul_le_mul_of_nonneg_right (by linarith) (sqNorm_nonneg v))
    have hsum : (cov (fiber p x) - 1).trace - Real.log (cov (fiber p x)).det + N x ≤
        (1 + topVar p x) * (F x + N x) := by
      have : 0 ≤ topVar p x * N x := mul_nonneg hR (hN0 x)
      have hJ' : (cov (fiber p x) - 1).trace - Real.log (cov (fiber p x)).det ≤
        (1 + topVar p x) * F x := hJ
      linarith
    have hstep := mul_le_mul_of_nonneg_left hsum (Real.exp_pos (logRatio p x)).le
    refine hstep.trans ?_
    have hrest : 0 ≤ lam ^ (1 - p₀ / 2) * (F x ^ (p₀ / 2) + N x ^ (p₀ / 2)) :=
      mul_nonneg (Real.rpow_nonneg hlam0.le _)
        (add_nonneg (Real.rpow_nonneg (hF0 x) _) (Real.rpow_nonneg (hN0 x) _))
    have hFN : 0 ≤ F x + N x := add_nonneg (hF0 x) (hN0 x)
    by_cases hxb : x ∈ badSet p
    · rw [indicator_of_mem hxb]
      have hW1 : 1 ≤ W x := by
        have h1 : 1 ≤ Real.exp (logRatio p x + ε) :=
          Real.one_le_exp (by linarith [h.lower x (h.cube_box hx)])
        calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
          _ ≤ _ := mul_le_mul h1 (by linarith) zero_le_one (Real.exp_pos _).le
      have hWe : W x ^ n = (1 + topVar p x) ^ n * Real.exp (n * (logRatio p x + ε)) := by
        simp only [hW]; rw [mul_pow, ← Real.exp_nat_mul]; ring
      have y1 := cost_young hp hn hW1 (hF0 x) hlam0
      have y2 := cost_young hp hn hW1 (hN0 x) hlam0
      have hle' : Real.exp (logRatio p x) * ((1 + topVar p x) * (F x + N x)) ≤
          W x * (F x + N x) := by
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by linarith)) (by linarith)) hFN
      have h3 : 0 ≤ Real.exp 1 * (1 + Real.exp 2) * (F x + N x) := by positivity
      rw [← hWe]
      linarith
    · rw [indicator_of_notMem hxb, mul_zero, zero_add]
      simp only [badSet, mem_setOf_eq, not_or, not_lt] at hxb
      have h1 : Real.exp (logRatio p x) * (1 + topVar p x) ≤ Real.exp 1 * (1 + Real.exp 2) :=
        mul_le_mul (Real.exp_le_exp.mpr hxb.2) (by linarith [hxb.1]) (by linarith)
          (Real.exp_pos _).le
      calc _ = Real.exp (logRatio p x) * (1 + topVar p x) * (F x + N x) := by ring
        _ ≤ Real.exp 1 * (1 + Real.exp 2) * (F x + N x) := mul_le_mul_of_nonneg_right h1 hFN
        _ ≤ _ := le_add_of_nonneg_right hrest
  have iFN : Integrable (fun x => F x + N x) (cubeProb d) := iF.add iN
  have iFNq : Integrable (fun x => F x ^ (p₀ / 2) + N x ^ (p₀ / 2)) (cubeProb d) := iFq.add iNq
  have iL : Integrable (fun x => Real.exp (logRatio p x) *
        ((cov (fiber p x) - 1).trace - Real.log (cov (fiber p x)).det + N x)) (cubeProb d) :=
    integrable_cube (huc.rexp.mul (hJc.add hNc))
  have iR : Integrable (fun x => Real.exp 1 * (1 + Real.exp 2) * (F x + N x) +
      (2 * lam * (badSet p).indicator (fun x =>
        (1 + topVar p x) ^ n * Real.exp (n * (logRatio p x + ε))) x +
          lam ^ (1 - p₀ / 2) * (F x ^ (p₀ / 2) + N x ^ (p₀ / 2)))) (cubeProb d) :=
    (iFN.const_mul _).add ((b1.const_mul _).add (iFNq.const_mul _))
  have hmono := integral_mono_ae iL iR hpt
  rw [integral_add_three (iFN.const_mul _) (b1.const_mul _) (iFNq.const_mul _), integral_const_mul,
    integral_const_mul, integral_const_mul, integral_add iF iN, integral_add iFq iNq, b2] at hmono
  have hlam4 : lam = ε * Real.log (2 / ε) ^ (4 : ℝ) := by
    rw [hlam, Lam, ← Real.rpow_natCast]; norm_num
  have two {C : ℝ} {I : ℝ} (hI : I ≤ C * ε ^ ((2 : ℝ) - 1) * Real.log (2 / ε) ^ (2 * (2 : ℝ)) * Delta p) :
      I ≤ C * lam * Delta p := by
    refine hI.trans (le_of_eq ?_)
    rw [hlam4, show (2 : ℝ) - 1 = 1 by norm_num, show 2 * (2 : ℝ) = 4 by norm_num, Real.rpow_one]
    ring
  have m1 : (∫ x, F x ∂cubeProb d) ≤ C₁ * lam * Delta p := by
    have := hlogm d k p r ε π h h0 l1 2 (Or.inl rfl)
    simp only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at this
    exact two (by simpa only [Real.rpow_one] using this)
  have m2 : (∫ x, N x ∂cubeProb d) ≤ C₂ * lam * Delta p := by
    have := hmeanm d k p r ε π h h0 l2 2 (Or.inl rfl)
    simp only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at this
    exact two (by simpa only [Real.rpow_one] using this)
  have hA : lam ^ (1 - p₀ / 2) * (ε ^ (p₀ - 1) * Real.log (2 / ε) ^ (2 * p₀)) ≤ lam := by
    have e1 : lam ^ (1 - p₀ / 2) * (ε ^ (p₀ - 1) * Real.log (2 / ε) ^ (2 * p₀)) =
        ε ^ (p₀ / 2) * Real.log (2 / ε) ^ (4 : ℝ) := by
      rw [hlam4, Real.mul_rpow h0.le (Real.rpow_nonneg hL.le _), ← Real.rpow_mul hL.le]
      calc _ = (ε ^ (1 - p₀ / 2) * ε ^ (p₀ - 1)) *
            (Real.log (2 / ε) ^ (4 * (1 - p₀ / 2)) * Real.log (2 / ε) ^ (2 * p₀)) := by ring
        _ = _ := by rw [← Real.rpow_add h0, ← Real.rpow_add hL]; congr 2 <;> ring
    rw [e1, hlam4]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hL.le _)
    calc ε ^ (p₀ / 2) ≤ ε ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge h0 hε1 (by linarith)
      _ = ε := Real.rpow_one _
  have three {C : ℝ} (hC : 0 < C) {I : ℝ}
      (hI : I ≤ C * ε ^ (p₀ - 1) * Real.log (2 / ε) ^ (2 * p₀) * Delta p) :
      lam ^ (1 - p₀ / 2) * I ≤ C * lam * Delta p := by
    calc _ ≤ lam ^ (1 - p₀ / 2) * (C * ε ^ (p₀ - 1) * Real.log (2 / ε) ^ (2 * p₀) * Delta p) :=
          mul_le_mul_of_nonneg_left hI (Real.rpow_nonneg hlam0.le _)
      _ = C * (lam ^ (1 - p₀ / 2) * (ε ^ (p₀ - 1) * Real.log (2 / ε) ^ (2 * p₀))) * Delta p := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA hC.le) hΔ
  have m3 := three hC₁ (hlogm d k p r ε π h h0 l1 p₀ (Or.inr rfl))
  have m4 := three hC₂ (hmeanm d k p r ε π h h0 l2 p₀ (Or.inr rfl))
  have m5 := mul_le_mul_of_nonneg_left (hbad d k p r ε π h h0 l4)
    (by positivity : 0 ≤ 2 * lam)
  have m6 := mul_le_mul_of_nonneg_left (add_le_add m1 m2)
    (by positivity : 0 ≤ Real.exp 1 * (1 + Real.exp 2))
  refine hmono.trans ?_
  rw [mul_add (lam ^ (1 - p₀ / 2))]
  calc _ ≤ Real.exp 1 * (1 + Real.exp 2) * (C₁ * lam * Delta p + C₂ * lam * Delta p) +
        (2 * lam * (C₄ * Delta p) + (C₁ * lam * Delta p + C₂ * lam * Delta p)) :=
        add_le_add m6 (add_le_add m5 (add_le_add m3 m4))
    _ = _ := by ring

end CubeMarginal
