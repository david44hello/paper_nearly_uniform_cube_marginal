-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Match

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory InformationTheory LogConcaveEntropy278.Affine
open scoped ENNReal

namespace LogConcaveEntropy278

variable {n : ℕ} {f : Vec n → ℝ}

/-- The identity and zero conditions refer to the actual covariance and mean. -/
structure Isotropic (f : Vec n → ℝ) : Prop extends Law volume f where
  moments : FiniteSecondMoments f
  centered : mean f = 0
  normalized : cov f = 1

/-- The entropy convention in dimension zero follows from the mass condition. -/
theorem entropy_zero_dim {f : Vec 0 → ℝ} (hf : Law volume f) : entropy volume f = 0 := by
  have h := hf.mass
  rw [Measure.volume_pi_eq_dirac (0 : Vec 0), integral_dirac] at h
  rw [entropy, Measure.volume_pi_eq_dirac (0 : Vec 0), integral_dirac, h, Real.log_one, mul_zero, neg_zero]

theorem euclidean_mean (hf : Law volume f) (h2 : FiniteSecondMoments f) :
    (∫ x, x ∂densityMeasure volume (euclidean f)).ofLp = mean f := by
  let _ := (euclidean_law hf).prob
  have hi := (euclidean_moment hf h2).integrable one_le_two
  funext i
  exact ((EuclideanSpace.proj i).integral_comp_comm hi).symm.trans
    (integral_euclidean hf (fun x => x i))

/-- Divergence from the standard Gaussian after the canonical coordinate identification. -/
def standardKL (f : Vec n → ℝ) : ℝ≥0∞ :=
  klDiv (densityMeasure volume (euclidean f)) (multivariateGaussian 0 1)

theorem Isotropic.kl_eq (hf : Isotropic f) :
    (standardKL f : EReal) = ((deficit n (entropy volume f) : ℝ) : EReal) := by
  have h0 : (∫ x, x ∂densityMeasure volume (euclidean f)) = 0 := by
    ext i
    exact congrFun ((euclidean_mean hf.toLaw hf.moments).trans hf.centered) i
  have hi := (euclidean_cov hf.toLaw).trans hf.normalized
  have h := (euclidean_law hf.toLaw).kl_standard (euclidean_moment hf.toLaw hf.moments) h0 hi
  rw [euclidean_entropy, Fintype.card_fin] at h
  exact h

theorem Isotropic.kl_finite (hf : Isotropic f) : standardKL f ≠ ⊤ := by
  intro h
  have he := hf.kl_eq
  rw [h, EReal.coe_ennreal_top] at he
  exact EReal.coe_ne_top _ he.symm

theorem Isotropic.kl_toReal (hf : Isotropic f) :
    (standardKL f).toReal = deficit n (entropy volume f) := by
  simpa using congrArg EReal.toReal hf.kl_eq

end LogConcaveEntropy278
