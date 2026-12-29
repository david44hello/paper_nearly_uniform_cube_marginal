/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
-- Adapted from TauCeti 8da081f38942, module TauCeti.Analysis.Matrix.Sqrt.
-- Selected declarations and adjusted imports for Lean 4.37.1. See NOTICE.

public import LogConcaveEntropy278.Prerequisites
public import LogConcaveEntropy278.Port.TauCeti.Analysis.Matrix.EuclideanLin

public section

noncomputable section

open scoped ComplexOrder InnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]

/-- For positive-semidefinite `S`, the inverse of the square root squares to the inverse of
`S`. Here `⁻¹` is Lean's totalized matrix inverse, which is `0` on a singular matrix; for singular
`S` both sides are `0`. -/
@[simp]
theorem PosSemidef.inv_sqrt_mul_inv_sqrt [DecidableEq ι] {S : Matrix ι ι 𝕜} (hS : S.PosSemidef) :
    (CFC.sqrt S)⁻¹ * (CFC.sqrt S)⁻¹ = S⁻¹ := by
  rw [← Matrix.mul_inv_rev, CFC.sqrt_mul_sqrt_self S hS.nonneg]

/-- For positive-semidefinite `S`, the squared length of `(CFC.sqrt S)⁻¹ x` is the quadratic form
of `S⁻¹` at `x`. Here `⁻¹` is Lean's totalized matrix inverse, which is `0` on a singular matrix;
for singular `S` both sides are `0`. -/
theorem PosSemidef.norm_sq_toEuclideanLin_inv_sqrt [DecidableEq ι] {S : Matrix ι ι 𝕜}
    (hS : S.PosSemidef) (x : EuclideanSpace 𝕜 ι) :
    (‖(CFC.sqrt S)⁻¹.toEuclideanLin x‖ : 𝕜) ^ 2 = ⟪x, S⁻¹.toEuclideanLin x⟫_𝕜 := by
  have hconj : ((CFC.sqrt S)⁻¹)ᴴ * 1 * (CFC.sqrt S)⁻¹ = S⁻¹ := by
    rw [mul_one, (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.inv.eq,
      hS.inv_sqrt_mul_inv_sqrt]
  rw [← inner_self_eq_norm_sq_to_K, ← hconj, ← inner_toEuclideanLin_toEuclideanLin]
  simp

end Matrix
