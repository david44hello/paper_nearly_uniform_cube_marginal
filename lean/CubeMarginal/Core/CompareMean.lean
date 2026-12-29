-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Chord
public import CubeMarginal.Core.CompareDefs
public import CubeMarginal.Core.CompareDefect
public import CubeMarginal.Core.CompareBad
public import CubeMarginal.Core.CompareTools

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CubeMarginal

/-- The product of a weight and a power of the defect, split by the exceptional set. -/
private theorem mean_split {R E D j lam B : ℝ} (hR : 0 ≤ R) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hj2 : 2 ≤ j) (hj3 : j ≤ 3) (hl : 0 < lam) (hB : R ≤ Real.exp 2 ∨ (1 + R) ^ 3 * E ^ 2 ≤ B)
    (hB0 : 0 ≤ B) :
    R ^ (j / 2) * E * D ≤ Real.exp j * (E * D) + (lam * B + lam⁻¹ * D ^ 2) := by
  have hrest : 0 ≤ lam * B + lam⁻¹ * D ^ 2 := by positivity
  rcases hB with h | h
  · have h1 : R ^ (j / 2) ≤ Real.exp j := by
      calc R ^ (j / 2) ≤ Real.exp 2 ^ (j / 2) := Real.rpow_le_rpow hR h (by linarith)
        _ = Real.exp j := by rw [← Real.exp_mul]; congr 1; ring
    calc R ^ (j / 2) * E * D = R ^ (j / 2) * (E * D) := by ring
      _ ≤ Real.exp j * (E * D) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ ≤ _ := le_add_of_nonneg_right hrest
  · have h1 : (R ^ (j / 2)) ^ 2 ≤ (1 + R) ^ 3 := by
      calc (R ^ (j / 2)) ^ 2 = R ^ j := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hR]; congr 1; push_cast; ring
        _ ≤ (1 + R) ^ j := Real.rpow_le_rpow hR (by linarith) (by linarith)
        _ ≤ (1 + R) ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hj3
        _ = (1 + R) ^ 3 := by rw [← Real.rpow_natCast]; norm_num
    have h2 : (R ^ (j / 2) * E) ^ 2 ≤ B := by
      rw [mul_pow]; exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg E)).trans h
    have h3 : R ^ (j / 2) * E * D ≤ lam * (R ^ (j / 2) * E) ^ 2 + lam⁻¹ * D ^ 2 := by
      set X := R ^ (j / 2) * E
      have h4 : 0 ≤ lam⁻¹ * (lam * X - D) ^ 2 := by positivity
      have h5 : lam⁻¹ * (lam * X - D) ^ 2 = lam * X ^ 2 - 2 * (X * D) + lam⁻¹ * D ^ 2 := by
        field_simp; ring
      have h6 : 0 ≤ X * D := by positivity
      linarith
    have h7 : 0 ≤ Real.exp j * (E * D) := by positivity
    have h8 := mul_le_mul_of_nonneg_left h2 hl.le
    linarith

/-- Moments of the conditional mean minus its linear part. -/
theorem mean_moment (p₀ C₀ : ℝ) : ∃ ε₀ C : ℝ,
    0 < ε₀ ∧ 0 < C ∧ ∀ (d k : ℕ) (p : Vec d × Vec k → ℝ) (r ε : ℝ)
      (π : Measure (Vec d × Vec d)), Setup p₀ C₀ p r ε π → 0 < ε → ε ≤ ε₀ →
      ∀ j : ℝ, j = 2 ∨ j = p₀ →
      (∫ x, sqNorm (mean (fiber p x) - affProj (fun y => mean (fiber p y)) x) ^ (j / 2)
        ∂cubeProb d) ≤ C * ε ^ (j - 1) * Real.log (2 / ε) ^ (2 * j) * Delta p := by
  obtain ⟨e₃, C₃, he₃, -, h₃⟩ := base_first
  have key (j : ℝ) (hj2 : 2 ≤ j) (hj3 : j ≤ 3) : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ (d k : ℕ) (p : Vec d × Vec k → ℝ) (r ε : ℝ)
      (π : Measure (Vec d × Vec d)), Setup p₀ C₀ p r ε π → 0 < ε → ε ≤ ε₀ → j = 2 ∨ j = p₀ →
      (∫ x, sqNorm (mean (fiber p x) - affProj (fun y => mean (fiber p y)) x) ^ (j / 2)
        ∂cubeProb d) ≤ C * ε ^ (j - 1) * Real.log (2 / ε) ^ (2 * j) * Delta p := by
    by_cases hC₀ : 0 < C₀
    · obtain ⟨e₁, C₁, he₁, hC₁, hmom⟩ := defect_moment p₀ C₀ (j * C₀) j hj2 (by positivity)
      obtain ⟨e₂, C₂, he₂, hC₂, hmom'⟩ := defect_moment p₀ C₀ 0 (2 * j) (by linarith) le_rfl
      obtain ⟨e₄, C₄, he₄, hC₄, hbad⟩ := bad_moment p₀ C₀ (2 * j * C₀) 3 (by positivity)
      refine ⟨min (min e₁ e₂) (min e₃ (min e₄ 1)), C₀ * C₀ ^ j * (Real.exp j * C₁ + (C₄ + C₂)),
        lt_min (lt_min he₁ he₂) (lt_min he₃ (lt_min he₄ one_pos)), by positivity,
        fun d k p r ε π h h0 hle hj => ?_⟩
      have l1 : ε ≤ e₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
      have l2 : ε ≤ e₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
      have l3 : ε ≤ e₃ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
      have l5 : ε ≤ min e₄ 1 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
      have l4 : ε ≤ e₄ := l5.trans (min_le_left _ _)
      have hε1 : ε ≤ 1 := l5.trans (min_le_right _ _)
      have hΔ : 0 ≤ Delta p := (h₃ d _ ε r h.profile l3).1
      have hL : 0 < Real.log (2 / ε) := Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)
      set lam : ℝ := ε ^ (j - 1) * Real.log (2 / ε) ^ (2 * j) with hlam
      have hlam0 : 0 < lam := mul_pos (Real.rpow_pos_of_pos h0 _) (Real.rpow_pos_of_pos hL _)
      have hMc : ContinuousOn (fun x => mean (fiber p x)) (cube d) :=
        h.regular.mean_continuous.mono h.cube_box
      have hmain := h.affine_bound hMc hj
      have huc := h.profile.continuousOn_cube
      -- the three majorants
      have i1 := h.cost_integrable (j := j) (by linarith)
        (f := fun x => Real.exp (j * C₀ * (logRatio p x + ε)))
        (continuousOn_const.mul (huc.add continuousOn_const)).rexp
      have i2 := h.cost_integrable (j := 2 * j) (by linarith) (f := fun _ => 1) continuousOn_const
      obtain ⟨b1, b2⟩ := h.bad_indicator
        (g := fun x => (1 + topVar p x) ^ 3 * Real.exp (2 * j * C₀ * (logRatio p x + ε)))
        (((continuousOn_const.add h.topVar_continuous).pow 3).mul
          (continuousOn_const.mul (huc.add continuousOn_const)).rexp)
      obtain ⟨i3, e3⟩ := h.integral_fst b1
      have hint : Integrable (fun z => C₀ ^ j * (Real.exp j *
            (Real.exp (j * C₀ * (logRatio p z.1 + ε)) * defect (gam p z) ^ j) +
          (lam * (badSet p).indicator (fun x => (1 + topVar p x) ^ 3 *
              Real.exp (2 * j * C₀ * (logRatio p x + ε))) z.1 +
            lam⁻¹ * (1 * defect (gam p z) ^ (2 * j))))) π :=
        ((i1.const_mul _).add ((i3.const_mul _).add (i2.const_mul _))).const_mul _
      have hb : (∫ z, sqNorm (mean (fiber p z.1) + mean (fiber p z.2) -
            (2 : ℝ) • mean (fiber p (mid z))) ^ (j / 2) ∂π) ≤
          ∫ z, C₀ ^ j * (Real.exp j *
            (Real.exp (j * C₀ * (logRatio p z.1 + ε)) * defect (gam p z) ^ j) +
          (lam * (badSet p).indicator (fun x => (1 + topVar p x) ^ 3 *
              Real.exp (2 * j * C₀ * (logRatio p x + ε))) z.1 +
            lam⁻¹ * (1 * defect (gam p z) ^ (2 * j)))) ∂π := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
          Real.rpow_nonneg (sqNorm_nonneg _) _) hint ?_
        filter_upwards [h.chord.chord] with z hz
        obtain ⟨g0, -, -⟩ := h.gam_bounds hz
        have hz1 := openCube_subset_cube d (chord_points hz).1
        have hR := h.topVar_nonneg hz1
        have hb3 := (h.bounds z.1 z.2 hz).2.2 _ hR (quad_le_topVar p z.1)
        have hd := defect_nonneg g0
        have hX : 0 ≤ C₀ * Real.exp (C₀ * (logRatio p z.1 + ε)) * defect (gam p z) := by positivity
        have hsplit := mean_split (R := topVar p z.1)
          (E := Real.exp (j * C₀ * (logRatio p z.1 + ε))) (D := defect (gam p z) ^ j) (j := j)
          (lam := lam) (B := (badSet p).indicator (fun x => (1 + topVar p x) ^ 3 *
              Real.exp (2 * j * C₀ * (logRatio p x + ε))) z.1) hR (Real.exp_pos _).le
          (Real.rpow_nonneg hd _) hj2 hj3 hlam0 (by
            by_cases hzb : z.1 ∈ badSet p
            · right
              rw [indicator_of_mem hzb, ← Real.exp_nat_mul]
              refine le_of_eq ?_
              congr 2; push_cast; ring
            · left
              by_contra hcon
              exact hzb (Or.inl (not_le.mp hcon)))
          (by
            by_cases hzb : z.1 ∈ badSet p
            · rw [indicator_of_mem hzb]; positivity
            · rw [indicator_of_notMem hzb])
        have hDD : (defect (gam p z) ^ j) ^ 2 = 1 * defect (gam p z) ^ (2 * j) := by
          rw [one_mul, ← Real.rpow_natCast, ← Real.rpow_mul hd]; congr 1; push_cast; ring
        rw [hDD] at hsplit
        calc _ ≤ (topVar p z.1 * (C₀ * Real.exp (C₀ * (logRatio p z.1 + ε)) *
                defect (gam p z)) ^ 2) ^ (j / 2) :=
              Real.rpow_le_rpow (sqNorm_nonneg _) hb3 (by linarith)
          _ = topVar p z.1 ^ (j / 2) *
                (C₀ * Real.exp (C₀ * (logRatio p z.1 + ε)) * defect (gam p z)) ^ j := by
              rw [Real.mul_rpow hR (sq_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul hX]
              congr 2; push_cast; ring
          _ = C₀ ^ j * (topVar p z.1 ^ (j / 2) * Real.exp (j * C₀ * (logRatio p z.1 + ε)) *
                defect (gam p z) ^ j) := by
              rw [Real.mul_rpow (by positivity) hd, Real.mul_rpow hC₀.le (Real.exp_pos _).le,
                ← Real.exp_mul,
                show C₀ * (logRatio p z.1 + ε) * j = j * C₀ * (logRatio p z.1 + ε) by ring]
              ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hsplit (by positivity)
      have m1 : (∫ z, Real.exp (j * C₀ * (logRatio p z.1 + ε)) * defect (gam p z) ^ j ∂π) ≤
          C₁ * lam * Delta p := by
        refine (hmom d k p r ε π h h0 l1).trans (le_of_eq ?_)
        rw [hlam]; ring
      have m2 : (∫ z, 1 * defect (gam p z) ^ (2 * j) ∂π) ≤ C₂ * (lam ^ 2 * ε) * Delta p := by
        have hm := hmom' d k p r ε π h h0 l2
        simp only [zero_mul, Real.exp_zero] at hm
        refine hm.trans (le_of_eq ?_)
        have a1 : ε ^ (2 * j - 1) = (ε ^ (j - 1)) ^ 2 * ε := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le, ← Real.rpow_add_one h0.ne']
          congr 1; push_cast; ring
        have a2 : Real.log (2 / ε) ^ (2 * (2 * j)) = (Real.log (2 / ε) ^ (2 * j)) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hL.le]; congr 1; push_cast; ring
        rw [a1, a2, hlam]; ring
      have m3 : (∫ x, (badSet p).indicator (fun x => (1 + topVar p x) ^ 3 *
          Real.exp (2 * j * C₀ * (logRatio p x + ε))) x ∂cubeProb d) ≤ C₄ * Delta p := by
        rw [b2]; exact hbad d k p r ε π h h0 l4
      rw [integral_const_mul, integral_add_three (i1.const_mul _) (i3.const_mul _) (i2.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul, e3] at hb
      refine hmain.trans ((mul_le_mul_of_nonneg_left hb hC₀.le).trans ?_)
      have m2' : lam⁻¹ * (∫ z, 1 * defect (gam p z) ^ (2 * j) ∂π) ≤ C₂ * lam * Delta p := by
        calc _ ≤ lam⁻¹ * (C₂ * (lam ^ 2 * ε) * Delta p) :=
              mul_le_mul_of_nonneg_left m2 (inv_nonneg.mpr hlam0.le)
          _ = C₂ * lam * Delta p * ε := by field_simp
          _ ≤ C₂ * lam * Delta p * 1 := mul_le_mul_of_nonneg_left hε1 (by positivity)
          _ = _ := mul_one _
      have m3' := mul_le_mul_of_nonneg_left m3 hlam0.le
      have m1' := mul_le_mul_of_nonneg_left m1 (Real.exp_pos j).le
      calc _ ≤ C₀ * (C₀ ^ j * (Real.exp j * (C₁ * lam * Delta p) +
            (lam * (C₄ * Delta p) + C₂ * lam * Delta p))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) hC₀.le
            exact add_le_add m1' (add_le_add m3' m2')
        _ = _ := by rw [hlam]; ring
    · exact ⟨1, 1, one_pos, one_pos, fun d k p r ε π h => absurd h.constant hC₀⟩
  by_cases hp : 2 < p₀ ∧ p₀ ≤ 3
  · obtain ⟨e₁, C₁, he₁, hC₁, h₁⟩ := key 2 le_rfl (by norm_num)
    obtain ⟨e₂, C₂, he₂, hC₂, h₂⟩ := key p₀ hp.1.le hp.2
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
  · exact ⟨1, 1, one_pos, one_pos, fun d k p r ε π h => absurd h.exponent hp⟩

end CubeMarginal
