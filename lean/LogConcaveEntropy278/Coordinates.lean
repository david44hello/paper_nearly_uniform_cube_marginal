-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Gaussian
public import LogConcaveEntropy278.Affine

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace LogConcaveEntropy278.Affine

variable {n : ℕ} {f : Vec n → ℝ}

/-- Write a density on product coordinates as a density on Euclidean space. -/
def euclidean (f : Vec n → ℝ) (x : EuclideanSpace ℝ (Fin n)) := f x.ofLp

theorem euclidean_law (hf : Law volume f) : Law volume (euclidean f) := by
  have hp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  exact ⟨fun x => hf.nonneg _, hp.integrable_comp_of_integrable hf.integrable,
    (hp.integral_comp' f).trans hf.mass, hp.integrable_comp_of_integrable hf.logInt⟩

theorem euclidean_entropy (f : Vec n → ℝ) : entropy volume (euclidean f) = entropy volume f :=
  congrArg Neg.neg ((EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp'
    (fun x => f x * Real.log (f x)))

theorem euclidean_moment (hf : Law volume f) (h2 : FiniteSecondMoments f) :
    MemLp id 2 (densityMeasure volume (euclidean f)) := by
  rw [memLp_two_iff_integrable_sq_norm (by fun_prop), (euclidean_law hf).integrable_iff]
  simp only [id_eq, EuclideanSpace.real_norm_sq_eq, Finset.sum_mul]
  exact integrable_finsetSum _ (fun i _ =>
    (PiLp.volume_preserving_ofLp (Fin n)).integrable_comp_of_integrable (h2 i))

theorem integral_euclidean (hf : Law volume f) (g : Vec n → ℝ) :
    (∫ x, g x.ofLp ∂densityMeasure volume (euclidean f)) = ∫ x, g x * f x := by
  rw [(euclidean_law hf).integral]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).integral_comp'
    (fun x => g x * f x)

/-- Transport of the integral expressions. They compute the probabilistic covariances
when the coordinate second moments are finite, as in the two results below. -/
theorem euclidean_cov (hf : Law volume f) :
    TauCeti.covMatrix (densityMeasure volume (euclidean f)) = cov f := by
  ext i j
  rw [TauCeti.covMatrix_apply, covariance, integral_euclidean hf (fun x => x i),
    integral_euclidean hf (fun x => x j)]
  exact integral_euclidean hf (fun x => (x - mean f) i * (x - mean f) j)

theorem cov_posDef (hf : Law volume f) (h2 : FiniteSecondMoments f) : (cov f).PosDef := by
  rw [← euclidean_cov hf]
  exact (euclidean_law hf).covMatrix_posDef (euclidean_moment hf h2)

/-- Sharp bound for arbitrary densities with finite entropy and coordinate second moments.
The covariance is centered at the actual mean, with no symmetry hypothesis. -/
theorem entropy_le_gaussian (hf : Law volume f) (h2 : FiniteSecondMoments f) :
    entropy volume f ≤ gaussianEntropy n + Real.log (cov f).det / 2 := by
  have h := (euclidean_law hf).entropy_le_gaussian (euclidean_moment hf h2)
  rw [euclidean_entropy, euclidean_cov hf, Fintype.card_fin] at h
  exact h

theorem entropy_le_gaussian_of_cov_one (hf : Law volume f) (h2 : FiniteSecondMoments f)
    (hI : cov f = 1) : entropy volume f ≤ gaussianEntropy n := by
  simpa only [hI, Matrix.det_one, Real.log_one, zero_div, add_zero] using entropy_le_gaussian hf h2

theorem gap_invariant (A : Vec n ≃ₗ[ℝ] Vec n) (b : Vec n)
    (hf : Law volume f) (h2 : FiniteSecondMoments f) :
    gap (entropy volume (transform A b f)) (cov (transform A b f)) =
      gap (entropy volume f) (cov f) :=
  gap_transform A b hf h2 (cov_posDef hf h2).det_pos.ne'

end LogConcaveEntropy278.Affine
