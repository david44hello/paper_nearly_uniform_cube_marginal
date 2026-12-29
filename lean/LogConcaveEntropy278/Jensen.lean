-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Basic

@[expose] public section
noncomputable section
open MeasureTheory
open scoped Matrix MatrixOrder Matrix.Norms.Elementwise

namespace LogConcaveEntropy278

variable {n : ℕ} {S M : Matrix (Fin n) (Fin n) ℝ}

/-- The supporting affine bound for the log determinant at the identity. -/
theorem logdet_le_trace_sub_dim (hM : M.PosDef) : Real.log M.det ≤ M.trace - n := by
  rw [hM.isHermitian.det_eq_prod_eigenvalues, hM.isHermitian.trace_eq_sum_eigenvalues]
  change Real.log (∏ i, hM.isHermitian.eigenvalues i) ≤ (∑ i, hM.isHermitian.eigenvalues i) - n
  rw [Real.log_prod (fun i _ => (hM.eigenvalues_pos i).ne')]
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Real.log_le_sub_one_of_pos (hM.eigenvalues_pos i)

private theorem exists_inv_factor (hS : S.PosDef) :
    ∃ B : Matrix (Fin n) (Fin n) ℝ, IsUnit B ∧ B * Bᴴ = S⁻¹ := by
  let B := CFC.sqrt S⁻¹
  have hB : B.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hBB : B * B = S⁻¹ := CFC.sqrt_mul_sqrt_self _ hS.inv.posSemidef.nonneg
  have hu := hS.inv.isUnit
  rw [← hBB] at hu
  exact ⟨B, ((Commute.refl B).isUnit_mul_iff.mp hu).1, by rw [hB.isHermitian.eq, hBB]⟩

/-- The tangent inequality for the log determinant at a positive definite matrix. -/
theorem logdet_sub_le_trace_inv_mul (hS : S.PosDef) (hM : M.PosDef) :
    Real.log M.det - Real.log S.det ≤ (S⁻¹ * M).trace - n := by
  obtain ⟨B, hu, hB⟩ := exists_inv_factor hS
  have h := logdet_le_trace_sub_dim
    (hM.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hu))
  rw [Matrix.det_mul_comm (Bᴴ * M) B, ← Matrix.mul_assoc, hB, Matrix.det_mul,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv, mul_comm _ M.det, ← div_eq_mul_inv,
    Real.log_div hM.det_pos.ne' hS.det_pos.ne', Matrix.trace_mul_cycle, hB] at h
  exact h

-- Identify the matrix topology with the one induced by the elementwise norm.
set_option backward.isDefEq.respectTransparency false in
/-- Jensen's inequality for the log determinant when the mean is bounded above
by a positive definite matrix in the positive semidefinite order. -/
theorem logdet_jensen_le {X : Type*} [MeasurableSpace X] {n : ℕ}
    {μ : Measure X} [IsProbabilityMeasure μ] {C : X → Matrix (Fin n) (Fin n) ℝ}
    {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (hC : ∀ᵐ x ∂μ, (C x).PosDef) (hi : Integrable C μ)
    (hl : Integrable (fun x => Real.log (C x).det) μ)
    (hle : (S - ∫ x, C x ∂μ).PosSemidef) :
    (∫ x, Real.log (C x).det ∂μ) ≤ Real.log S.det := by
  let L : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    ((Matrix.traceLinearMap (Fin n) ℝ ℝ).comp (LinearMap.mulLeft ℝ S⁻¹)).toContinuousLinearMap
  have htr : L (∫ x, C x ∂μ) ≤ n := by
    obtain ⟨B, _, hB⟩ := exists_inv_factor hS
    have hp := (hle.conjTranspose_mul_mul_same B).trace_nonneg
    rw [Matrix.trace_mul_cycle, hB, Matrix.mul_sub,
      Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
      Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin] at hp
    exact sub_nonneg.mp hp
  have h := integral_mono_ae (hl.sub' (integrable_const (Real.log S.det)))
    ((L.integrable_comp hi).sub' (integrable_const (n : ℝ)))
    (hC.mono fun _ hx => logdet_sub_le_trace_inv_mul hS hx)
  rw [integral_sub hl (integrable_const _),
    integral_sub (L.integrable_comp hi) (integrable_const _),
    L.integral_comp_comm hi, integral_const, integral_const] at h
  simp only [probReal_univ, one_smul] at h
  exact sub_nonpos.mp (h.trans (sub_nonpos.mpr htr))

end LogConcaveEntropy278
