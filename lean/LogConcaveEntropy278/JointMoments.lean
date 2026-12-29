-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Conditional

@[expose] public section
noncomputable section
open MeasureTheory LogConcaveEntropy278.Affine

namespace LogConcaveEntropy278

variable {m k : ℕ} {f : Vec m → ℝ} {g : Vec m → Vec k → ℝ} {p : Vec m × Vec k → ℝ}

def jointCoord (i : Fin m ⊕ Fin k) (z : Vec m × Vec k) := Sum.elim z.1 z.2 i

/-- Each of the coordinate second moments of a product-space density exists. -/
def JointMoments (p : Vec m × Vec k → ℝ) : Prop :=
  ∀ i, Integrable (fun z => jointCoord i z ^ 2 * p z) (volume.prod volume)

theorem JointMoments.centered (hm : JointMoments p) (hp : Law (volume.prod volume) p)
    (i j : Fin m ⊕ Fin k) :
    Integrable (fun z => (Sum.elim z.1 z.2 - jointMean p) i *
      (Sum.elim z.1 z.2 - jointMean p) j * p z) (volume.prod volume) := by
  have meas (l : Fin m ⊕ Fin k) : Continuous (jointCoord l) := by
    unfold jointCoord
    cases l <;> simp only [Sum.elim_inr, Sum.elim_inl] <;> fun_prop
  have h : Continuous (fun z => (jointCoord i z - jointMean p i) *
      (jointCoord j z - jointMean p j)) :=
    ((meas i).sub continuous_const).mul ((meas j).sub continuous_const)
  refine (((hm i).add (hm j)).add (hp.integrable.const_mul
    (jointMean p i ^ 2 + jointMean p j ^ 2))).mono'
    (h.aestronglyMeasurable.mul hp.integrable.aestronglyMeasurable) ?_
  filter_upwards with z
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.nonneg z), Pi.sub_apply]
  rw [← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hp.nonneg z)
  change |jointCoord i z - jointMean p i| * |jointCoord j z - jointMean p j| ≤ _
  have aux := two_mul_le_add_sq |jointCoord i z - jointMean p i| |jointCoord j z - jointMean p j|
  rw [sq_abs, sq_abs] at aux
  nlinarith [sq_nonneg (jointCoord i z + jointMean p i),
    sq_nonneg (jointCoord j z + jointMean p j)]

theorem JointMoments.conditional (hm : JointMoments (jointDensity f g))
    (hf : Law volume f) :
    ∀ᵐ x ∂densityMeasure volume f, FiniteSecondMoments (g x) := by
  rw [ae_densityMeasure_iff hf.integrable.aemeasurable]
  have he : ∀ᵐ x, ∀ j : Fin k,
      Integrable (fun y => y j ^ 2 * jointDensity f g (x,y)) :=
    ae_all_iff.mpr fun j => (hm (.inr j)).prod_right_ae
  filter_upwards [he] with x hx hpos
  intro j
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hpos.ne') _).mp
  simpa only [jointDensity, mul_left_comm _ (f x)] using hx j

theorem JointMoments.first (hm : JointMoments (jointDensity f g)) (hf : Law volume f)
    (hg : ∀ᵐ x ∂densityMeasure volume f, Law volume (g x)) : FiniteSecondMoments f := by
  intro i
  refine (hm (.inl i)).integral_prod_left.congr ?_
  filter_upwards [conditional_mass hf hg] with x hx
  change (∫ y, x i ^ 2 * (f x * g x y)) = x i ^ 2 * f x
  rw [integral_const_mul, integral_const_mul]
  by_cases hz : f x = 0
  · rw [hz, zero_mul]
  · rw [hx hz, mul_one]

theorem JointMoments.cond_posDef (hm : JointMoments (jointDensity f g)) (hf : Law volume f)
    (hg : ∀ᵐ x ∂densityMeasure volume f, Law volume (g x)) :
    ∀ᵐ x ∂densityMeasure volume f, (cov (g x)).PosDef := by
  filter_upwards [hg, hm.conditional hf] with x hx h2
  exact cov_posDef hx h2

end LogConcaveEntropy278
