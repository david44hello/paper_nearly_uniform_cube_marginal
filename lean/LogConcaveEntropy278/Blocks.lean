-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Basic
public import LogConcaveEntropy278.Box
public import LogConcaveEntropy278.Product

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace LogConcaveEntropy278.Cube

/-! # Uniform measures on regions with centered cube sections

Compactness makes continuous observables integrable on the region, even when no
regularity of the signed half-width is assumed. Only the vertical coordinates
are centered by symmetry. The section, mean and covariance identities are algebraic
at zero volume. To use them for a probability law take positive real volume, as in
`mass_pos` and the gap limit.
-/

open LogConcaveEntropy278.Affine

variable {n k : ℕ} {r : Vec n → ℝ}

private theorem indicator_section (r : Vec n → ℝ) (k : ℕ) (c : ℝ) (x : Vec n) (y : Vec k) :
    (region r k).indicator (fun _ => c) (x, y) =
      (box k (r x)).indicator (fun _ => c) y :=
  (indicator_comp_right (s := region r k) (g := fun _ => c) (fun t => (x, t)) (x := y)).symm

/-- Integrate the section volumes over the base. -/
theorem volume_region (hK : IsCompact (region r k)) :
    (volume.prod volume).real (region r k) = 2 ^ k * mass r k := by
  have hi : Integrable ((region r k).indicator (fun _ => (1 : ℝ))) (volume.prod volume) :=
    (integrable_indicator_iff hK.measurableSet).mpr (integrableOn_const hK.measure_lt_top.ne)
  rw [← mul_one ((volume.prod volume).real (region r k)), ← smul_eq_mul,
    ← integral_indicator_const _ hK.measurableSet, integral_prod _ hi]
  simp_rw [indicator_section, box_mass, mul_one, mul_pow]
  exact integral_const_mul _ (weight r k)

theorem mass_pos (hK : IsCompact (region r k))
    (hV : 0 < (volume.prod volume).real (region r k)) : 0 < mass r k := by
  rw [volume_region hK] at hV
  exact pos_of_mul_pos_right hV (by positivity)

/-- The horizontal marginal is the normalized power of the positive part of the width. -/
theorem integral_joint (hK : IsCompact (region r k)) (x : Vec n) :
    (∫ y, joint r k (x, y)) = horizontal r k x := by
  simp_rw [joint, uniform, indicator_section, box_mass]
  rw [volume_region hK, mul_pow, ← div_eq_mul_inv, horizontal, weight,
    mul_div_mul_left _ _ (by positivity)]

/-- A continuous observable times the joint density is integrable by compactness. -/
theorem integrable_mul_joint (hK : IsCompact (region r k))
    {u : Vec n × Vec k → ℝ} (hu : Continuous u) :
    Integrable (fun z => u z * joint r k z) (volume.prod volume) := by
  simp only [joint, uniform, ← indicator_mul_right]
  exact (integrable_indicator_iff hK.measurableSet).mpr
    (ContinuousOn.integrableOn_compact hK (hu.mul continuous_const).continuousOn)

/-- Horizontal observables can be integrated against the marginal. -/
theorem integral_fst_mul_joint (hK : IsCompact (region r k))
    (u : Vec n → ℝ) (hu : Continuous u) :
    (∫ z, u z.1 * joint r k z ∂volume.prod volume) = ∫ x, u x * horizontal r k x := by
  rw [integral_prod _ (integrable_mul_joint hK (u := fun z => u z.1) (by fun_prop))]
  simp_rw [integral_const_mul, integral_joint hK]

/-- Each vertical first moment vanishes even after weighting by a horizontal observable. -/
theorem integral_mixed_joint (hK : IsCompact (region r k))
    (u : Vec n → ℝ) (hu : Continuous u) (j : Fin k) :
    (∫ z : Vec n × Vec k, u z.1 * z.2 j * joint r k z ∂volume.prod volume) = 0 := by
  rw [integral_prod _ (integrable_mul_joint hK (u := fun z => u z.1 * z.2 j) (by fun_prop))]
  simp_rw [mul_assoc, integral_const_mul, joint, uniform, indicator_section, box_first,
    mul_zero, integral_zero]

/-- The horizontal mean may be nonzero. Every vertical section is centered. -/
theorem jointMean_joint (hK : IsCompact (region r k)) :
    jointMean (joint r k) = Sum.elim (mean (horizontal r k)) (0 : Vec k) := by
  funext i
  cases i with
  | inl i => exact integral_fst_mul_joint hK (fun x => x i) (continuous_apply i)
  | inr j =>
    simpa only [one_mul, jointMean, Sum.elim_inr, Pi.zero_apply] using
      integral_mixed_joint hK (fun _ => 1) continuous_const j

private theorem integral_vertical_joint (hk : 1 ≤ k) (hK : IsCompact (region r k))
    (i j : Fin k) :
    (∫ z : Vec n × Vec k, z.2 i * z.2 j * joint r k z ∂volume.prod volume) =
      if i = j then widthSq r k / 3 else 0 := by
  rw [integral_prod _ (integrable_mul_joint hK (u := fun z => z.2 i * z.2 j) (by fun_prop))]
  have hsec (x : Vec n) :
      (∫ y, y i * y j * joint r k (x, y)) =
        (if i = j then r x ^ 2 / 3 else 0) * horizontal r k x := by
    rw [← integral_joint hK x]
    simp_rw [joint, uniform, indicator_section, box_second, box_mass]
  simp_rw [hsec]
  by_cases hij : i = j
  · simp only [hij, ite_true, widthSq, ← integral_div]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rcases le_total 0 (r x) with hx | hx
    · rw [max_eq_left hx, div_mul_eq_mul_div]
    · simp [horizontal, weight, max_eq_right hx, zero_pow (Nat.ne_of_gt hk)]
  · simp [hij]

/-- Centering at the actual horizontal mean leaves zero mixed blocks and a scalar
vertical covariance equal to one third of the mean squared half-width. -/
theorem jointCov_joint (hk : 1 ≤ k) (hK : IsCompact (region r k)) :
    jointCov (joint r k) = Matrix.fromBlocks (Affine.cov (horizontal r k)) 0 0
      (Matrix.diagonal fun _ : Fin k => widthSq r k / 3) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp only [jointCov, Matrix.of_apply, jointMean_joint hK, Pi.sub_apply,
      Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, sub_zero, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, Matrix.diagonal_apply]
  · exact integral_fst_mul_joint hK
      (fun x => (x i - mean (horizontal r k) i) * (x j - mean (horizontal r k) j))
      (by fun_prop)
  · exact integral_mixed_joint hK (fun x => x i - mean (horizontal r k) i) (by fun_prop) j
  · simp_rw [mul_comm _ (_ - _)]
    exact integral_mixed_joint hK (fun x => x j - mean (horizontal r k) j) (by fun_prop) i
  · exact integral_vertical_joint hk hK i j

end LogConcaveEntropy278.Cube
