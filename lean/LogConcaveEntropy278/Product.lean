-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Basic
public import LogConcaveEntropy278.Affine

@[expose] public section
noncomputable section
open MeasureTheory

namespace LogConcaveEntropy278

/-! # Means and centered covariances on a product of coordinate spaces -/

open LogConcaveEntropy278.Affine

variable {n m : ℕ} {f : Vec n → ℝ} {g : Vec m → ℝ}

/-- The coordinate means of a joint density, indexed by the two blocks. -/
def jointMean (p : Vec n × Vec m → ℝ) : Fin n ⊕ Fin m → ℝ :=
  fun i => ∫ z, Sum.elim z.1 z.2 i * p z ∂volume.prod volume

/-- The covariance of a joint density, centered at its own coordinate means. -/
def jointCov (p : Vec n × Vec m → ℝ) : Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.of fun i j => ∫ z, (Sum.elim z.1 z.2 - jointMean p) i *
    (Sum.elim z.1 z.2 - jointMean p) j * p z ∂volume.prod volume

private theorem integral_left (f : Vec n → ℝ) (hg : Law volume g) (u : Vec n → ℝ) :
    (∫ z : Vec n × Vec m, u z.1 * (f z.1 * g z.2) ∂volume.prod volume) =
      ∫ x, u x * f x := by
  simp_rw [← mul_assoc]
  rw [integral_prod_mul (fun x => u x * f x) g, hg.mass, mul_one]

private theorem integral_right (hf : Law volume f) (g : Vec m → ℝ) (v : Vec m → ℝ) :
    (∫ z : Vec n × Vec m, v z.2 * (f z.1 * g z.2) ∂volume.prod volume) =
      ∫ y, v y * g y := by
  simp_rw [mul_left_comm _ (f _) (g _)]
  rw [integral_prod_mul f (fun y => v y * g y), hf.mass, one_mul]

/-- Equality of the coordinate integral expressions. With integrable first moments
these are the means of the factors. -/
theorem mean_prod (hf : Law volume f) (hg : Law volume g) :
    jointMean (fun z => f z.1 * g z.2) = Sum.elim (mean f) (mean g) := by
  funext i
  cases i with
  | inl i => exact integral_left f hg (fun x => x i)
  | inr i => exact integral_right hf g (fun y => y i)

/-- Joint centering is the concatenation of the two centered coordinate vectors. -/
theorem centered_prod (hf : Law volume f) (hg : Law volume g) (z : Vec n × Vec m) :
    Sum.elim z.1 z.2 - jointMean (fun w => f w.1 * g w.2) =
      Sum.elim (z.1 - mean f) (z.2 - mean g) := by
  rw [mean_prod hf hg]
  funext i
  cases i <;> rfl

/-- Finiteness of every coordinate integral defining the joint mean. -/
theorem integrable_mean_prod (hf : Law volume f) (hg : Law volume g)
    (hmf : FiniteSecondMoments f) (hmg : FiniteSecondMoments g) (i : Fin n ⊕ Fin m) :
    Integrable (fun z : Vec n × Vec m => Sum.elim z.1 z.2 i * (f z.1 * g z.2))
      (volume.prod volume) := by
  cases i with
  | inl i =>
    simpa only [Sum.elim_inl, mul_assoc] using (integrable_coord hf hmf i).mul_prod hg.integrable
  | inr i =>
    simp only [Sum.elim_inr, mul_left_comm _ (f _) (g _)]
    exact hf.integrable.mul_prod (integrable_coord hg hmg i)

theorem Affine.integrable_centered_coord (hf : Law volume f) (hm : FiniteSecondMoments f)
    (i : Fin n) : Integrable (fun x => (x - mean f) i * f x) := by
  simp only [Pi.sub_apply, sub_mul]
  exact (integrable_coord hf hm i).sub (hf.integrable.const_mul (mean f i))

theorem Affine.integral_centered_coord (hf : Law volume f) (hm : FiniteSecondMoments f)
    (i : Fin n) : (∫ x, (x - mean f) i * f x) = 0 := by
  simp only [Pi.sub_apply, sub_mul]
  rw [integral_sub (integrable_coord hf hm i) (hf.integrable.const_mul _),
    integral_const_mul, hf.mass, mul_one]
  exact sub_self _

/-- Every integral defining the joint covariance is finite, including the mixed entries. -/
theorem integrable_cov_prod (hf : Law volume f) (hg : Law volume g)
    (hmf : FiniteSecondMoments f) (hmg : FiniteSecondMoments g) (i j : Fin n ⊕ Fin m) :
    Integrable (fun z : Vec n × Vec m =>
      (Sum.elim z.1 z.2 - jointMean (fun w => f w.1 * g w.2)) i *
      (Sum.elim z.1 z.2 - jointMean (fun w => f w.1 * g w.2)) j * (f z.1 * g z.2))
      (volume.prod volume) := by
  simp_rw [centered_prod hf hg]
  rcases i with i | i <;> rcases j with j | j <;> simp only [Sum.elim_inl, Sum.elim_inr]
  · simpa only [mul_assoc] using
      (integrable_shifted_mul hf hmf (mean f) i j).mul_prod hg.integrable
  · simp_rw [mul_mul_mul_comm _ _ (f _) (g _)]
    exact (integrable_centered_coord hf hmf i).mul_prod (integrable_centered_coord hg hmg j)
  · simp_rw [mul_comm ((_ - mean g) i) ((_ - mean f) j), mul_mul_mul_comm _ _ (f _) (g _)]
    exact (integrable_centered_coord hf hmf j).mul_prod (integrable_centered_coord hg hmg i)
  · simp_rw [mul_left_comm _ (f _) (g _)]
    exact hf.integrable.mul_prod (integrable_shifted_mul hg hmg (mean g) i j)

/-- Independence factors a mixed centered moment into two zero first moments. -/
theorem cov_prod_inl_inr (hf : Law volume f) (hg : Law volume g)
    (hmf : FiniteSecondMoments f) (hmg : FiniteSecondMoments g) (i : Fin n) (j : Fin m) :
    jointCov (fun z => f z.1 * g z.2) (.inl i) (.inr j) = 0 := by
  simp only [jointCov, Matrix.of_apply, centered_prod hf hg, Sum.elim_inl,
    Sum.elim_inr, mul_mul_mul_comm _ _ (f _) (g _)]
  rw [integral_prod_mul (fun x => (x - mean f) i * f x) (fun y => (y - mean g) j * g y),
    integral_centered_coord hf hmf, integral_centered_coord hg hmg, mul_zero]

theorem cov_prod_inr_inl (hf : Law volume f) (hg : Law volume g)
    (hmf : FiniteSecondMoments f) (hmg : FiniteSecondMoments g) (i : Fin m) (j : Fin n) :
    jointCov (fun z => f z.1 * g z.2) (.inr i) (.inl j) = 0 := by
  rw [← cov_prod_inl_inr hf hg hmf hmg j i]
  simp only [jointCov, Matrix.of_apply, mul_comm]

/-- Independent factors give the two diagonal blocks of the centered covariance. -/
theorem cov_prod (hf : Law volume f) (hg : Law volume g)
    (hmf : FiniteSecondMoments f) (hmg : FiniteSecondMoments g) :
    jointCov (fun z => f z.1 * g z.2) = Matrix.fromBlocks (cov f) 0 0 (cov g) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · simp only [jointCov, Matrix.of_apply, centered_prod hf hg, Matrix.fromBlocks_apply₁₁]
    exact integral_left f hg (fun x => (x - mean f) i * (x - mean f) j)
  · exact cov_prod_inl_inr hf hg hmf hmg _ _
  · exact cov_prod_inr_inl hf hg hmf hmg _ _
  · simp only [jointCov, Matrix.of_apply, centered_prod hf hg, Matrix.fromBlocks_apply₂₂]
    exact integral_right hf g (fun y => (y - mean g) i * (y - mean g) j)

end LogConcaveEntropy278
