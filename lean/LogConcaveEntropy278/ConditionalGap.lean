-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Marginals
public import LogConcaveEntropy278.Mixture
public import LogConcaveEntropy278.Regression
public import LogConcaveEntropy278.Jensen

@[expose] public section
noncomputable section
open MeasureTheory LogConcaveEntropy278.Affine
open scoped Matrix.Norms.Elementwise

namespace LogConcaveEntropy278

variable {m k : ℕ} {f : Vec m → ℝ} {g : Vec m → Vec k → ℝ} {p : Vec m × Vec k → ℝ}

/-- Covariance block between the base and the remaining coordinates. -/
def mixedBlock (p : Vec m × Vec k → ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  (jointCov p).submatrix Sum.inl Sum.inr

def lastBlock (p : Vec m × Vec k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  (jointCov p).submatrix Sum.inr Sum.inr

def residualCov (f : Vec m → ℝ) (p : Vec m × Vec k → ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  lastBlock p - (mixedBlock p).transpose * (cov f)⁻¹ * mixedBlock p

theorem conditional_joint_marginal (hf : Law volume f)
    (hg : ∀ᵐ x ∂densityMeasure volume f, Law volume (g x)) :
    ∀ᵐ x, (∫ y, jointDensity f g (x,y)) = f x := by
  filter_upwards [conditional_mass hf hg] with x hx
  simp only [jointDensity, integral_const_mul]
  by_cases hz : f x = 0
  · rw [hz, zero_mul]
  · rw [hx hz, mul_one]

theorem jointCov_eq_blocks (hp : Law (volume.prod volume) p) (hm : JointMoments p)
    (hfst : ∀ᵐ x, (∫ y, p (x,y)) = f x) :
    jointCov p = Matrix.fromBlocks (cov f) (mixedBlock p) (mixedBlock p).transpose
      (lastBlock p) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · exact (hm.fst hp hfst).2.2 i j
  · rfl
  · change jointCov p (.inr i) (.inl j) = jointCov p (.inl j) (.inr i)
    simp only [jointCov, Matrix.of_apply, mul_comm]
  · rfl

/-- Conditional entropy loss equals the difference between the log determinant
of the regression residual and the conditional average log determinant. The
joint, base, and almost all conditional covariances have positive determinant. -/
theorem conditional_gap_identity (hf : Law volume f)
    (hg : ∀ᵐ x ∂densityMeasure volume f, Law volume (g x))
    (hp : Law (volume.prod volume) (jointDensity f g))
    (hm : JointMoments (jointDensity f g))
    (hl : Integrable (fun x => Real.log (cov (g x)).det) (densityMeasure volume f)) :
    cubeGap f + (∫ x, cubeGap (g x) ∂densityMeasure volume f) - jointGap (jointDensity f g) =
      Real.log (residualCov f (jointDensity f g)).det -
        ∫ x, Real.log (cov (g x)).det ∂densityMeasure volume f := by
  have he := jointCov_eq_blocks hp hm (conditional_joint_marginal hf hg)
  have hpd := hm.posDef hp
  rw [he] at hpd
  rw [conditional_gap_algebra hf hg hp hl, he, log_det_schur_of_posDef hpd, residualCov]
  ring

set_option backward.isDefEq.respectTransparency false in
/-- Subadditivity for conditional gaps. The conditional covariance and its log
determinant are integrable under the horizontal probability. No symmetry of
the individual conditional densities is required. -/
theorem conditional_gap_nonneg (hf : Law volume f)
    (hg : ∀ᵐ x ∂densityMeasure volume f, Law volume (g x))
    (hp : Law (volume.prod volume) (jointDensity f g))
    (hm : JointMoments (jointDensity f g))
    (hi : Integrable (fun x => cov (g x)) (densityMeasure volume f))
    (hl : Integrable (fun x => Real.log (cov (g x)).det) (densityMeasure volume f)) :
    0 ≤ cubeGap f + (∫ x, cubeGap (g x) ∂densityMeasure volume f) - jointGap (jointDensity f g) := by
  let _ := hf.prob
  rw [conditional_gap_identity hf hg hp hm hl, sub_nonneg]
  have he := jointCov_eq_blocks hp hm (conditional_joint_marginal hf hg)
  have hpd := hm.posDef hp
  rw [he] at hpd
  apply logdet_jensen_le (schur_posDef hpd) (hm.cond_posDef hf hg) hi hl
  have h := jointCov_sub_integral_cov_posSemidef hf hp (hg.and (hm.conditional hf)) hi
    (hm.centered hp)
  change (jointCov (jointDensity f g) - Matrix.fromBlocks 0 0 0
    (∫ x, cov (g x) ∂densityMeasure volume f)).PosSemidef at h
  rw [he] at h
  apply schur_cov_ge (posDef_leading_block hpd)
  convert h using 1
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp

end LogConcaveEntropy278
