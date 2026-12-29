-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Joint

@[expose] public section
noncomputable section

open MeasureTheory LogConcaveEntropy278.Affine

namespace LogConcaveEntropy278

variable {m k : ℕ} {p : Vec m × Vec k → ℝ} {f s : Vec m → ℝ} {g : Vec k → ℝ}

theorem JointMoments.integrable_coord (hm : JointMoments p) (hp : Law (volume.prod volume) p)
    (i : Fin m ⊕ Fin k) :
    Integrable (fun z => jointCoord i z * p z) (volume.prod volume) := by
  have h : Continuous (jointCoord i) := by
    unfold jointCoord
    cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> fun_prop
  refine ((hm i).add hp.integrable).mono'
    (h.aestronglyMeasurable.mul hp.integrable.aestronglyMeasurable) ?_
  filter_upwards with z
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.nonneg z)]
  have hh : |jointCoord i z| ≤ jointCoord i z ^ 2 + 1 := by
    nlinarith [sq_nonneg (|jointCoord i z| - 1), sq_abs (jointCoord i z), abs_nonneg (jointCoord i z)]
  simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hh (hp.nonneg z)

theorem JointMoments.fst (hm : JointMoments p) (hp : Law (volume.prod volume) p)
    (hfst : ∀ᵐ x, (∫ y, p (x,y)) = f x) :
    FiniteSecondMoments f ∧ (∀ i, jointMean p (.inl i) = mean f i) ∧
      ∀ i j, jointCov p (.inl i) (.inl j) = cov f i j := by
  have he (i : Fin m) : jointMean p (.inl i) = mean f i := by
    change (∫ z, jointCoord (.inl i) z * p z ∂volume.prod volume) = _
    rw [integral_prod _ (hm.integrable_coord hp _)]
    refine integral_congr_ae ?_
    filter_upwards [hfst] with x hx
    change (∫ y, x i * p (x,y)) = x i * f x
    rw [integral_const_mul, hx]
  refine ⟨?_,he,?_⟩
  · intro i
    refine (hm (.inl i)).integral_prod_left.congr ?_
    filter_upwards [hfst] with x hx
    change (∫ y, x i ^ 2 * p (x,y)) = x i ^ 2 * f x
    rw [integral_const_mul, hx]
  · intro i j
    rw [jointCov, Matrix.of_apply, integral_prod _ (hm.centered hp _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hfst] with x hx
    simp only [Pi.sub_apply, Sum.elim_inl, he, integral_const_mul, hx]

theorem JointMoments.snd (hm : JointMoments p) (hp : Law (volume.prod volume) p)
    (hsnd : ∀ᵐ y, (∫ x, p (x,y)) = g y) :
    FiniteSecondMoments g ∧ (∀ j, jointMean p (.inr j) = mean g j) ∧
      ∀ i j, jointCov p (.inr i) (.inr j) = cov g i j := by
  have he (i : Fin k) : jointMean p (.inr i) = mean g i := by
    change (∫ z, jointCoord (.inr i) z * p z ∂volume.prod volume) = _
    rw [integral_prod_symm _ (hm.integrable_coord hp _)]
    refine integral_congr_ae ?_
    filter_upwards [hsnd] with y hy
    change (∫ x, y i * p (x,y)) = y i * g y
    rw [integral_const_mul, hy]
  refine ⟨?_,he,?_⟩
  · intro i
    refine (hm (.inr i)).integral_prod_right.congr ?_
    filter_upwards [hsnd] with y hy
    change (∫ x, y i ^ 2 * p (x,y)) = y i ^ 2 * g y
    rw [integral_const_mul, hy]
  · intro i j
    rw [jointCov, Matrix.of_apply, integral_prod_symm _ (hm.centered hp _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hsnd] with y hy
    simp only [Pi.sub_apply, Sum.elim_inr, he, integral_const_mul, hy]

theorem isotropic_marginals (hp : Isotropic (p ∘ split m k))
    (hf : Law volume f) (hg : Law volume g)
    (hfst : ∀ᵐ x, (∫ y, p (x,y)) = f x) (hsnd : ∀ᵐ y, (∫ x, p (x,y)) = g y) :
    Isotropic f ∧ Isotropic g := by
  have hm := jointMoments_iff.mpr hp.moments
  have hl := (law_split_iff p).mp hp.toLaw
  obtain ⟨h2f,hfm,hfc⟩ := hm.fst hl hfst
  obtain ⟨h2g,hgm,hgc⟩ := hm.snd hl hsnd
  have h0 : jointMean p = 0 := by rw [← mean_split, hp.centered]; rfl
  have hI : jointCov p = 1 := by rw [← cov_split, hp.normalized]; simp
  refine ⟨⟨hf,h2f,?_,?_⟩,⟨hg,h2g,?_,?_⟩⟩
  · funext i
    rw [← hfm, h0]
    rfl
  · ext i j
    simp [← hfc, hI, Matrix.one_apply]
  · funext i
    rw [← hgm, h0]
    rfl
  · ext i j
    simp [← hgc, hI, Matrix.one_apply]

/-- The projection loss for a single isotropic joint law, conditional on the
analytical profile estimate. Marginal isotropy follows by integration. -/
theorem kl_loss (hp : Isotropic (p ∘ split m k))
    (hf : Law volume f) (hg : Law volume g)
    (hfst : ∀ᵐ x, (∫ y, p (x,y)) = f x) (hsnd : ∀ᵐ y, (∫ x, p (x,y)) = g y)
    (hdom : ∀ᵐ z ∂volume.prod volume, p z ≤ s z.1) (hs : Integrable s)
    {C : ℝ} (hC : 0 < C) (hk : 0 < k)
    (hbound : (∫ y, s y) ≤ (C * Real.sqrt (((m+k:ℕ) : ℝ) / k)) ^ k) :
    let loss := (standardKL (p ∘ split m k)).toReal - (standardKL f).toReal
    standardKL (p ∘ split m k) ≠ ⊤ ∧ standardKL f ≠ ⊤ ∧
      0 ≤ loss ∧ loss ≤ (k:ℝ)/2 * Real.log (((m+k:ℕ) : ℝ) / k) +
        k * (Real.log (2 * Real.pi * Real.exp 1) / 2 + Real.log C) := by
  obtain ⟨h₁,h₂⟩ := isotropic_marginals hp hf hg hfst hsnd
  exact kl_loss_of_profile hp h₁ h₂ hfst hsnd hdom hs hC hk hbound

end LogConcaveEntropy278
