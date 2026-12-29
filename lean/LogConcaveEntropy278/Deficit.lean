-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Coordinates
public import LogConcaveEntropy278.Tensor
public import LogConcaveEntropy278.Product
public import LogConcaveEntropy278.Profile
public import LogConcaveEntropy278.Uniform

@[expose] public section
noncomputable section
open MeasureTheory LogConcaveEntropy278.Affine

namespace LogConcaveEntropy278

variable {m k : ℕ} {p : Vec m × Vec k → ℝ} {f s : Vec m → ℝ} {g : Vec k → ℝ}

def cubeGap (f : Vec m → ℝ) : ℝ := gap (entropy volume f) (cov f)

def jointGap (p : Vec m × Vec k → ℝ) : ℝ :=
  gap (entropy (volume.prod volume) p) (jointCov p)

theorem cubeGap_affine (A : Vec m ≃ₗ[ℝ] Vec m) (b : Vec m)
    (hf : Law volume f) (h2 : FiniteSecondMoments f) :
    cubeGap (transform A b f) = cubeGap f := gap_invariant A b hf h2

theorem jointGap_prod (hf : Law volume f) (hg : Law volume g)
    (h2f : FiniteSecondMoments f) (h2g : FiniteSecondMoments g) :
    jointGap (fun z => f z.1 * g z.2) = cubeGap f + cubeGap g := by
  rw [jointGap, cov_prod hf hg h2f h2g, entropy_prod hf hg]
  exact gap_block_add _ _ (cov_posDef hf h2f).det_pos.ne' (cov_posDef hg h2g).det_pos.ne'

theorem jointGap_le_of_block_cov (hp : Law (volume.prod volume) p)
    (hf : Law volume f) (hg : Law volume g)
    (h2f : FiniteSecondMoments f) (h2g : FiniteSecondMoments g)
    (hfst : ∀ᵐ x, (∫ y, p (x,y)) = f x) (hsnd : ∀ᵐ y, (∫ x, p (x,y)) = g y)
    (hcov : jointCov p = Matrix.fromBlocks (cov f) 0 0 (cov g)) :
    jointGap p ≤ cubeGap f + cubeGap g := by
  rw [jointGap, hcov]
  exact gap_block_le (cov_posDef hf h2f).det_pos.ne' (cov_posDef hg h2g).det_pos.ne'
    (entropy_subadditive hp hf.logInt hg.logInt hfst hsnd)

theorem cubeGap_uniform {K : Set (Vec m)} (hm : 0 < m) (hK : IsCompact K)
    (hV : 0 < volume.real K) :
    cubeGap (uniform volume K) = -2 * (m : ℝ) *
      Real.log (Real.sqrt 12 * isotropicConstant (volume.real K) (cov (uniform volume K))) := by
  have h2 : FiniteSecondMoments (uniform volume K) := by
    intro i
    have h : (fun x => x i ^ 2 * uniform volume K x) =
        K.indicator (fun x => x i ^ 2 * (volume.real K)⁻¹) := by
      funext x
      by_cases hx : x ∈ K <;> simp [uniform, hx]
    rw [h, integrable_indicator_iff hK.measurableSet]
    exact (show Continuous (fun x : Vec m => x i ^ 2 * (volume.real K)⁻¹) by fun_prop).continuousOn.integrableOn_compact hK
  let _ : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  simpa only [cubeGap, Fintype.card_fin] using
    gap_uniform hK.measurableSet hV (cov_posDef (law_uniform hK.measurableSet hV) h2).det_pos

/-- The difference from the entropy of a standard normal. In isotropic position
this is the relative entropy to that normal. -/
def deficit (n : ℕ) (h : ℝ) : ℝ := gaussianEntropy n - h

theorem deficit_projection (hp : Law (volume.prod volume) p)
    (hf : Law volume f) (hg : Law volume g)
    (hfst : ∀ᵐ x, (∫ y, p (x,y)) = f x) (hsnd : ∀ᵐ y, (∫ x, p (x,y)) = g y)
    (h2 : FiniteSecondMoments g) (hi : cov g = 1)
    (hdom : ∀ᵐ z ∂volume.prod volume, p z ≤ s z.1) (hs : Integrable s)
    {C : ℝ} (hC : 0 < C) (hk : 0 < k)
    (hbound : (∫ y, s y) ≤ (C * Real.sqrt (((m+k:ℕ) : ℝ) / k)) ^ k) :
    let loss := deficit (m+k) (entropy (volume.prod volume) p) - deficit m (entropy volume f)
    0 ≤ loss ∧ loss ≤ (k:ℝ)/2 * Real.log (((m+k:ℕ) : ℝ) / k) +
      k * (Real.log (2 * Real.pi * Real.exp 1) / 2 + Real.log C) := by
  have hsub := entropy_subadditive hp hf.logInt hg.logInt hfst hsnd
  have hgauss := entropy_le_gaussian_of_cov_one hg h2 hi
  have hprof := entropy_sub_ge_of_profile_bound hp hf (hfst.mono fun _ h => h.symm)
    hdom hs hC (show 0 < m+k by omega) hk hbound
  simp only [deficit, gaussianEntropy, Nat.cast_add] at hgauss hprof ⊢
  constructor <;> linarith

end LogConcaveEntropy278
