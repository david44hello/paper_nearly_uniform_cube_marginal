-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.JointMoments
public import LogConcaveEntropy278.Split
public import LogConcaveEntropy278.Standard

@[expose] public section
noncomputable section

open MeasureTheory LogConcaveEntropy278.Affine

namespace LogConcaveEntropy278

variable {m k : ℕ} {p : Vec m × Vec k → ℝ} {f s : Vec m → ℝ} {g : Vec k → ℝ}

theorem jointMoments_iff :
    JointMoments p ↔ FiniteSecondMoments (p ∘ split m k) := by
  rw [finiteSecondMoments_split_iff]
  constructor
  · exact fun h => ⟨fun i => h (.inl i), fun j => h (.inr j)⟩
  · rintro ⟨h₁,h₂⟩ (i | j)
    · exact h₁ i
    · exact h₂ j

theorem JointMoments.posDef (hm : JointMoments p) (hp : Law (volume.prod volume) p) :
    (jointCov p).PosDef := by
  rw [← cov_split]
  exact (cov_posDef ((law_split_iff p).mpr hp) (jointMoments_iff.mp hm)).submatrix
    finSumFinEquiv.injective

/-- Projection onto the first m coordinates written as a drop in KL to the standard
normal. The horizontal and deleted marginal densities are f and g. -/
theorem kl_loss_of_profile (hp : Isotropic (p ∘ split m k))
    (hf : Isotropic f) (hg : Isotropic g)
    (hfst : ∀ᵐ x, (∫ y, p (x,y)) = f x) (hsnd : ∀ᵐ y, (∫ x, p (x,y)) = g y)
    (hdom : ∀ᵐ z ∂volume.prod volume, p z ≤ s z.1) (hs : Integrable s)
    {C : ℝ} (hC : 0 < C) (hk : 0 < k)
    (hbound : (∫ y, s y) ≤ (C * Real.sqrt (((m+k:ℕ) : ℝ) / k)) ^ k) :
    let loss := (standardKL (p ∘ split m k)).toReal - (standardKL f).toReal
    standardKL (p ∘ split m k) ≠ ⊤ ∧ standardKL f ≠ ⊤ ∧
      0 ≤ loss ∧ loss ≤ (k:ℝ)/2 * Real.log (((m+k:ℕ) : ℝ) / k) +
        k * (Real.log (2 * Real.pi * Real.exp 1) / 2 + Real.log C) := by
  refine ⟨hp.kl_finite,hf.kl_finite,?_⟩
  rw [hp.kl_toReal, hf.kl_toReal, entropy_split]
  exact deficit_projection ((law_split_iff p).mp hp.toLaw) hf.toLaw hg.toLaw
    hfst hsnd hg.moments hg.normalized hdom hs hC hk hbound

end LogConcaveEntropy278
