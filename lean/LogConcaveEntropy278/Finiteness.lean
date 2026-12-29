-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Basic
public import LogConcaveEntropy278.Affine

@[expose] public section
noncomputable section

open MeasureTheory

namespace LogConcaveEntropy278

/-! # Entropy of bounded densities with finite second moments

The negative part of `f log f` is controlled by comparing with `exp (-V)`.
For Lebesgue measure we take `V` to be the sum of the coordinate squares.
-/

private theorem neg_exp_sub_mul_le_mul_log {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    -Real.exp (-t) - t * a ≤ a * Real.log a := by
  rcases ha.eq_or_lt with h | h
  · subst a
    simpa using (Real.exp_pos (-t)).le
  have hlog := Real.log_le_self (Real.exp_pos (-t - Real.log a)).le
  rw [Real.log_exp, Real.exp_sub, Real.exp_log h] at hlog
  linarith only [(le_div_iff₀ h).mp hlog]

section Comparison

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f V : X → ℝ} {M : ℝ}

/-- A bounded nonnegative integrable function has integrable `f log f` if its
`V`-moment is finite and `exp (-V)` is integrable. -/
theorem integrable_mul_log_of_bounded_of_integrable_exp_neg
    (hf : Integrable f μ) (hn : ∀ᵐ x ∂μ, 0 ≤ f x) (hb : ∀ᵐ x ∂μ, f x ≤ M)
    (hV : Integrable (fun x => Real.exp (-V x)) μ)
    (hm : Integrable (fun x => V x * f x) μ) :
    Integrable (fun x => f x * Real.log (f x)) μ := by
  refine integrable_of_le_of_le (hf.aemeasurable.mul hf.aemeasurable.log).aestronglyMeasurable
    ?_ ?_ (hV.neg.sub hm) (hf.mul_const M)
  · filter_upwards [hn] with x hx
    exact neg_exp_sub_mul_le_mul_log hx (V x)
  · filter_upwards [hn, hb] with x hx hxb
    exact mul_le_mul_of_nonneg_left ((Real.log_le_self hx).trans hxb) hx

private theorem integrable_of_mass_one (hmass : (∫ x, f x ∂μ) = 1) : Integrable f μ := by
  by_contra h
  exact one_ne_zero (hmass.symm.trans (integral_undef h))

/-- Comparison with an integrable exponential gives a law. Mass one already
implies integrability by the zero convention for the Bochner integral. -/
theorem Law.of_bounded_of_integrable_exp_neg
    (hn : ∀ x, 0 ≤ f x) (hmass : (∫ x, f x ∂μ) = 1) (hb : ∀ᵐ x ∂μ, f x ≤ M)
    (hV : Integrable (fun x => Real.exp (-V x)) μ)
    (hm : Integrable (fun x => V x * f x) μ) : Law μ f := by
  have hf := integrable_of_mass_one hmass
  exact ⟨hn, hf, hmass, integrable_mul_log_of_bounded_of_integrable_exp_neg
    hf (.of_forall hn) hb hV hm⟩

end Comparison

namespace Affine

/-- The unnormalized product Gaussian on coordinate space is integrable. -/
theorem integrable_exp_neg_sum_sq (n : ℕ) :
    Integrable (fun x : Vec n => Real.exp (-(∑ i, x i ^ 2))) := by
  have hi : Integrable (fun t : ℝ => Real.exp (-(t ^ 2))) := by
    simpa using integrable_exp_neg_mul_sq (b := 1) one_pos
  simp_rw [← Finset.sum_neg_distrib, Real.exp_sum]
  exact Integrable.fintype_prod (μ := fun _ : Fin n => volume)
    (f := fun _ (t : ℝ) => Real.exp (-(t ^ 2))) (fun _ => hi)

variable {n : ℕ} {f : Vec n → ℝ} {M : ℝ}

/-- A probability density with an almost everywhere upper bound and finite
coordinate second moments has finite differential entropy. -/
theorem law_of_ae_bounded_finiteSecondMoments
    (hn : ∀ x, 0 ≤ f x) (hmass : (∫ x, f x) = 1) (hb : ∀ᵐ x, f x ≤ M)
    (hm : FiniteSecondMoments f) : Law volume f := by
  refine Law.of_bounded_of_integrable_exp_neg hn hmass hb (integrable_exp_neg_sum_sq n) ?_
  simp_rw [Finset.sum_mul]
  exact integrable_finsetSum _ fun i _ => hm i

/-- A bounded probability density with finite coordinate second moments is a law. -/
theorem law_of_bounded_finiteSecondMoments
    (hn : ∀ x, 0 ≤ f x) (hmass : (∫ x, f x) = 1) (hb : ∀ x, f x ≤ M)
    (hm : FiniteSecondMoments f) : Law volume f :=
  law_of_ae_bounded_finiteSecondMoments hn hmass (.of_forall hb) hm

variable {m : ℕ} {p : Vec m × Vec n → ℝ}

/-- A jointly bounded density with finite second moments in both coordinate
blocks has finite entropy. The two blocks may be dependent. -/
theorem law_prod_of_ae_bounded_finiteSecondMoments
    (hn : ∀ z, 0 ≤ p z) (hmass : (∫ z, p z ∂volume.prod volume) = 1)
    (hb : ∀ᵐ z ∂volume.prod volume, p z ≤ M)
    (hl : ∀ i, Integrable (fun z => z.1 i ^ 2 * p z) (volume.prod volume))
    (hr : ∀ j, Integrable (fun z => z.2 j ^ 2 * p z) (volume.prod volume)) :
    Law (volume.prod volume) p := by
  refine Law.of_bounded_of_integrable_exp_neg
    (V := fun z => (∑ i, z.1 i ^ 2) + ∑ j, z.2 j ^ 2) hn hmass hb ?_ ?_
  · simp_rw [neg_add, Real.exp_add]
    exact (integrable_exp_neg_sum_sq m).mul_prod (integrable_exp_neg_sum_sq n)
  · simp_rw [add_mul, Finset.sum_mul]
    exact (integrable_finsetSum _ fun i _ => hl i).add (integrable_finsetSum _ fun j _ => hr j)

private theorem integrable_sq_mul_fst_of_marginal {g : Vec m → ℝ}
    (hp : Integrable p (volume.prod volume)) (hn : ∀ z, 0 ≤ p z)
    (hg : ∀ᵐ x, (∫ y, p (x, y)) = g x) (hm : FiniteSecondMoments g) (i : Fin m) :
    Integrable (fun z => z.1 i ^ 2 * p z) (volume.prod volume) := by
  have hc : Continuous (fun z : Vec m × Vec n => z.1 i ^ 2) := by fun_prop
  refine (integrable_prod_iff (hc.aestronglyMeasurable.mul hp.aestronglyMeasurable)).2
    ⟨?_, (hm i).congr ?_⟩
  · filter_upwards [hp.prod_right_ae] with x hx
    exact hx.const_mul (x i ^ 2)
  · filter_upwards [hg] with x hx
    change x i ^ 2 * g x = ∫ y, ‖x i ^ 2 * p (x, y)‖
    simp_rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hn _))]
    rw [integral_const_mul, hx]

/-- The two second moment hypotheses may instead be checked on versions of
the marginal densities, with the marginal identities holding almost everywhere. -/
theorem law_prod_of_ae_bounded_marginal_moments {g : Vec m → ℝ}
    (hn : ∀ z, 0 ≤ p z) (hmass : (∫ z, p z ∂volume.prod volume) = 1)
    (hb : ∀ᵐ z ∂volume.prod volume, p z ≤ M)
    (hg : ∀ᵐ x, (∫ y, p (x, y)) = g x) (hf : ∀ᵐ y, (∫ x, p (x, y)) = f y)
    (hmg : FiniteSecondMoments g) (hmf : FiniteSecondMoments f) :
    Law (volume.prod volume) p := by
  have hp := integrable_of_mass_one hmass
  exact law_prod_of_ae_bounded_finiteSecondMoments hn hmass hb
    (integrable_sq_mul_fst_of_marginal hp hn hg hmg)
    (fun j => (integrable_sq_mul_fst_of_marginal hp.swap
      (fun z => hn z.swap) hf hmf j).swap)

end Affine
end LogConcaveEntropy278
