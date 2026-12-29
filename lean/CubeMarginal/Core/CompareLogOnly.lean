-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Chord
public import CubeMarginal.Core.CompareDefs
public import CubeMarginal.Core.CompareDefect
public import CubeMarginal.Core.CompareTools

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CubeMarginal

/-- The affine part of an even function of mean zero vanishes. -/
private theorem affProj_even {d m : ℕ} {f : Vec d → Vec m} (h : ∀ x, f (-x) = f x)
    (h0 : ∀ j, (∫ y, f y j ∂cubeProb d) = 0) (x : Vec d) : affProj f x = 0 := by
  have h1 (i : Fin d) (j : Fin m) : (∫ y, y i * f y j ∂cubeProb d) = 0 := by
    have hneg : MeasurePreserving (fun y : Vec d => -y) (cubeProb d) (cubeProb d) := by
      refine ⟨measurable_neg, ?_⟩
      have hc : (fun y : Vec d => -y) ⁻¹' cube d = cube d := by
        ext y; simp [cube]
      have := (Measure.measurePreserving_neg (volume : Measure (Vec d))).restrict_preimage
        (measurableSet_cube d)
      rw [hc] at this
      rw [cubeProb, Measure.map_smul, this.map_eq]
      exact measurable_neg.aemeasurable
    have he := hneg.integral_comp (MeasurableEquiv.neg (Vec d)).measurableEmbedding
      fun y => y i * f y j
    simp only [h, Pi.neg_apply, neg_mul, integral_neg] at he
    linarith
  funext j
  simp [affProj, h0, h1]

/-- Equation (5.4): moments of the logarithm of the conditional covariance. -/
theorem log_moment (p₀ C₀ : ℝ) : ∃ ε₀ C : ℝ,
    0 < ε₀ ∧ 0 < C ∧ ∀ (d k : ℕ) (p : Vec d × Vec k → ℝ) (r ε : ℝ)
      (π : Measure (Vec d × Vec d)), Setup p₀ C₀ p r ε π → 0 < ε → ε ≤ ε₀ →
      ∀ j : ℝ, j = 2 ∨ j = p₀ →
      (∫ x, frobSq (matLog (cov (fiber p x))) ^ (j / 2) ∂cubeProb d) ≤
        C * ε ^ (j - 1) * Real.log (2 / ε) ^ (2 * j) * Delta p := by
  -- one exponent at a time
  have key (j : ℝ) (hj2 : 2 ≤ j) : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ (d k : ℕ) (p : Vec d × Vec k → ℝ) (r ε : ℝ)
      (π : Measure (Vec d × Vec d)), Setup p₀ C₀ p r ε π → 0 < ε → ε ≤ ε₀ → j = 2 ∨ j = p₀ →
      (∫ x, frobSq (matLog (cov (fiber p x))) ^ (j / 2) ∂cubeProb d) ≤
        C * ε ^ (j - 1) * Real.log (2 / ε) ^ (2 * j) * Delta p := by
    by_cases hC₀ : 0 < C₀
    · obtain ⟨e, C, he, hC, hmom⟩ := defect_moment p₀ C₀ (j * C₀) j hj2 (by positivity)
      refine ⟨e, C₀ * C₀ ^ j * C, he, by positivity, fun d k p r ε π h h0 hle hj => ?_⟩
      set f : Vec d → Vec (k * k) := fun x => flat (matLog (cov (fiber p x))) with hf
      have hfc : ContinuousOn f (cube d) := by
        refine continuousOn_pi.mpr fun q => ?_
        exact ((continuous_apply _).comp (continuous_apply _)).comp_continuousOn h.log_continuous
      have hproj : ∀ x, affProj f x = 0 := affProj_even
        (fun x => by simp only [hf, h.regular.symmetries.2.2 x]) fun q => h.normalized _ _
      have hmain := h.affine_bound hfc hj
      simp only [hproj, sub_zero] at hmain
      simp only [hf, sqNorm_flat] at hmain
      refine hmain.trans ?_
      have hi := h.cost_integrable (j := j) (by linarith)
        (f := fun x => C₀ ^ j * Real.exp (j * C₀ * (logRatio p x + ε)))
        (continuousOn_const.mul ((continuousOn_const.mul
          (h.profile.continuousOn_cube.add continuousOn_const)).rexp))
      have hb : (∫ z, sqNorm (flat (matLog (cov (fiber p z.1))) + flat (matLog (cov (fiber p z.2))) -
            (2 : ℝ) • flat (matLog (cov (fiber p (mid z))))) ^ (j / 2) ∂π) ≤
          ∫ z, C₀ ^ j * Real.exp (j * C₀ * (logRatio p z.1 + ε)) * defect (gam p z) ^ j ∂π := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
          Real.rpow_nonneg (sqNorm_nonneg _) _) hi ?_
        filter_upwards [h.chord.chord] with z hz
        obtain ⟨g0, -, -⟩ := h.gam_bounds hz
        have hb2 := (h.bounds z.1 z.2 hz).2.1
        have he : flat (matLog (cov (fiber p z.1))) + flat (matLog (cov (fiber p z.2))) -
            (2 : ℝ) • flat (matLog (cov (fiber p (mid z)))) =
            flat (matLog (cov (fiber p z.1)) + matLog (cov (fiber p z.2)) -
              (2 : ℝ) • matLog (cov (fiber p (mid z)))) := rfl
        have hd := defect_nonneg g0
        rw [he, sqNorm_flat]
        have hX : 0 ≤ C₀ * Real.exp (C₀ * (logRatio p z.1 + ε)) * defect (gam p z) := by positivity
        calc _ ≤ ((C₀ * Real.exp (C₀ * (logRatio p z.1 + ε)) * defect (gam p z)) ^ 2) ^ (j / 2) :=
              Real.rpow_le_rpow (frobSq_nonneg _) hb2 (by linarith)
          _ = (C₀ * Real.exp (C₀ * (logRatio p z.1 + ε)) * defect (gam p z)) ^ j := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hX]; congr 1; push_cast; ring
          _ = _ := by
              rw [Real.mul_rpow (by positivity) hd, Real.mul_rpow hC₀.le (Real.exp_pos _).le,
                ← Real.exp_mul]
              ring_nf
      have hm := hmom d k p r ε π h h0 hle
      calc _ ≤ C₀ * ∫ z, C₀ ^ j * Real.exp (j * C₀ * (logRatio p z.1 + ε)) *
              defect (gam p z) ^ j ∂π := mul_le_mul_of_nonneg_left hb hC₀.le
        _ = C₀ * (C₀ ^ j * ∫ z, Real.exp (j * C₀ * (logRatio p z.1 + ε)) *
              defect (gam p z) ^ j ∂π) := by
            congr 1
            rw [← integral_const_mul]
            exact integral_congr_ae (Filter.Eventually.of_forall fun z => mul_assoc _ _ _)
        _ ≤ C₀ * (C₀ ^ j * (C * ε ^ (j - 1) * Real.log (2 / ε) ^ (2 * j) * Delta p)) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by positivity)) hC₀.le
        _ = _ := by ring
    · exact ⟨1, 1, one_pos, one_pos, fun d k p r ε π h => absurd h.constant hC₀⟩
  by_cases hp : 2 < p₀
  · obtain ⟨e₁, C₁, he₁, hC₁, h₁⟩ := key 2 le_rfl
    obtain ⟨e₂, C₂, he₂, hC₂, h₂⟩ := key p₀ hp.le
    obtain ⟨e₃, C₃, he₃, -, h₃⟩ := base_first
    refine ⟨min (min e₁ e₂) (min e₃ 1), C₁ + C₂, lt_min (lt_min he₁ he₂) (lt_min he₃ one_pos),
      by positivity, fun d k p r ε π h h0 hle j hj => ?_⟩
    have hΔ : 0 ≤ Delta p := (h₃ d _ ε r h.profile
      (hle.trans ((min_le_right _ _).trans (min_le_left _ _)))).1
    have hε1 : ε ≤ 1 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hL : 0 ≤ Real.log (2 / ε) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
    have hup {C : ℝ} (hC : C ≤ C₁ + C₂) {j : ℝ} :
        C * ε ^ (j - 1) * Real.log (2 / ε) ^ (2 * j) * Delta p ≤
          (C₁ + C₂) * ε ^ (j - 1) * Real.log (2 / ε) ^ (2 * j) * Delta p := by
      have := Real.rpow_nonneg hL (2 * j)
      gcongr
    rcases hj with rfl | rfl
    · exact (h₁ d k p r ε π h h0 (hle.trans ((min_le_left _ _).trans (min_le_left _ _)))
        (Or.inl rfl)).trans (hup (by linarith))
    · exact (h₂ d k p r ε π h h0 (hle.trans ((min_le_left _ _).trans (min_le_right _ _)))
        (Or.inr rfl)).trans (hup (by linarith))
  · exact ⟨1, 1, one_pos, one_pos, fun d k p r ε π h => absurd h.exponent.1 hp⟩

end CubeMarginal
