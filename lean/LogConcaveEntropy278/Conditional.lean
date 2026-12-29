-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Deficit
public import LogConcaveEntropy278.Processing

@[expose] public section
noncomputable section
open MeasureTheory LogConcaveEntropy278.Affine

namespace LogConcaveEntropy278

variable {m k : ℕ} {f : Vec m → ℝ} {g : Vec m → Vec k → ℝ}

def jointDensity (f : Vec m → ℝ) (g : Vec m → Vec k → ℝ) (z : Vec m × Vec k) : ℝ :=
  f z.1 * g z.1 z.2

/-- Conditioning is only needed on a set of full horizontal probability. -/
theorem conditional_mass (hf : Law volume f)
    (hg : ∀ᵐ x ∂densityMeasure volume f, Law volume (g x)) :
    ∀ᵐ x, f x ≠ 0 → (∫ y, g x y) = 1 := by
  filter_upwards [(ae_densityMeasure_iff hf.integrable.aemeasurable).mp hg] with x hx
  exact fun h => (hx (lt_of_le_of_ne (hf.nonneg x) (Ne.symm h))).mass

theorem conditional_integrable (hf : Law volume f)
    (hg : ∀ᵐ x ∂densityMeasure volume f, Law volume (g x))
    (hp : Law (volume.prod volume) (jointDensity f g)) :
    Integrable (fun x => entropy volume (g x)) (densityMeasure volume f) := by
  rw [hf.integrable_iff]
  simp_rw [mul_comm _ (f _)]
  exact integrable_conditional_entropy hf.logInt (conditional_mass hf hg) hp.logInt

theorem entropy_jointDensity (hf : Law volume f)
    (hg : ∀ᵐ x ∂densityMeasure volume f, Law volume (g x))
    (hp : Law (volume.prod volume) (jointDensity f g)) :
    entropy (volume.prod volume) (jointDensity f g) =
      entropy volume f + ∫ x, entropy volume (g x) ∂densityMeasure volume f := by
  rw [hf.integral]
  simp_rw [mul_comm _ (f _)]
  exact entropy_chain_rule hf.logInt (conditional_mass hf hg) hp.logInt

/-- Algebraic cancellation of the entropy terms. This statement alone does not
establish finite second moments or positive determinants. The probability
interpretation requires those facts for the joint law and almost all fibers. -/
theorem conditional_gap_algebra (hf : Law volume f)
    (hg : ∀ᵐ x ∂densityMeasure volume f, Law volume (g x))
    (hp : Law (volume.prod volume) (jointDensity f g))
    (hl : Integrable (fun x => Real.log (cov (g x)).det) (densityMeasure volume f)) :
    cubeGap f + (∫ x, cubeGap (g x) ∂densityMeasure volume f) - jointGap (jointDensity f g) =
      Real.log (jointCov (jointDensity f g)).det - Real.log (cov f).det -
        ∫ x, Real.log (cov (g x)).det ∂densityMeasure volume f := by
  let _ := hf.prob
  have hi := (conditional_integrable hf hg hp).const_mul 2
  have hc : Integrable (fun _ => (k:ℝ) * Real.log 12) (densityMeasure volume f) :=
    integrable_const _
  simp only [cubeGap, gap, jointGap, entropy_jointDensity hf hg hp, Fintype.card_sum,
    Fintype.card_fin, Nat.cast_add]
  rw [integral_sub (hi.sub' hc) hl, integral_sub hi hc, integral_const_mul, integral_const,
    probReal_univ, one_smul]
  ring

/-- Integrability of the outer expression, given integrability of the log
determinant expression. The existence of the inner moments is a separate matter. -/
theorem conditional_gap_integrable (hf : Law volume f)
    (hg : ∀ᵐ x ∂densityMeasure volume f, Law volume (g x))
    (hp : Law (volume.prod volume) (jointDensity f g))
    (hl : Integrable (fun x => Real.log (cov (g x)).det) (densityMeasure volume f)) :
    Integrable (fun x => cubeGap (g x)) (densityMeasure volume f) := by
  let _ := hf.prob
  exact (((conditional_integrable hf hg hp).const_mul 2).sub' (integrable_const _)).sub' hl

end LogConcaveEntropy278
