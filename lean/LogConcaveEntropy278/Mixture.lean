-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Basic
public import LogConcaveEntropy278.Product
public import LogConcaveEntropy278.Density

@[expose] public section
noncomputable section

open MeasureTheory
open scoped Matrix.Norms.Elementwise

namespace LogConcaveEntropy278

open LogConcaveEntropy278.Affine

/-! # Covariance of a conditional density -/

variable {m k : ℕ} {f : Vec m → ℝ} {g : Vec m → Vec k → ℝ}

/-- Fubini for a single moment, absorbing the marginal density into its measure. -/
private theorem mixture_integral (hf : Law volume f) (u : Vec m × Vec k → ℝ)
    (hu : Integrable (fun z => u z * (f z.1 * g z.1 z.2)) (volume.prod volume)) :
    Integrable (fun x => ∫ y, u (x, y) * g x y) (densityMeasure volume f) ∧
    (∫ z, u z * (f z.1 * g z.1 z.2) ∂volume.prod volume) =
      ∫ x, ∫ y, u (x, y) * g x y ∂volume ∂densityMeasure volume f := by
  have he : (fun x => ∫ y, u (x, y) * (f x * g x y)) =
      fun x => (∫ y, u (x, y) * g x y) * f x := by
    funext x
    rw [← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [hf.integrable_iff, hf.integral, integral_prod _ hu]
  exact ⟨he ▸ hu.integral_prod_left, congrArg (fun h => ∫ x, h x) he⟩

/-- A matrix whose entries are integrals of pairwise products has a nonnegative
quadratic form, given by integrating the square of a linear combination. -/
private theorem posSemidef_of_integral_products {X ι : Type} [MeasurableSpace X]
    [Fintype ι] {μ : Measure X} {A : Matrix ι ι ℝ} (v : X → ι → ℝ)
    (h : ∀ i j, Integrable (fun x => v x i * v x j) μ ∧
      A i j = ∫ x, v x i * v x j ∂μ) : A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext ?_) ?_
  · intro i j
    rw [star_trivial, (h j i).2, (h i j).2]
    simp only [mul_comm]
  intro w
  have hi := fun i j => ((h i j).1.mul_const (w j)).const_mul (w i)
  have he : (∫ x, (∑ i, w i * v x i) ^ 2 ∂μ) = star w ⬝ᵥ A.mulVec w := by
    have hexp : ∀ x, (∑ i, w i * v x i) ^ 2 =
        ∑ i, ∑ j, w i * ((v x i * v x j) * w j) := by
      intro x
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
    simp_rw [integral_finsetSum _ fun j _ => hi _ j, integral_const_mul,
      integral_mul_const, ← (h _ _).2]
    simp only [star_trivial, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [← he]
  exact integral_nonneg fun x => sq_nonneg _

/-- Centering a slice at an arbitrary vector leaves the conditional covariance
and the outer product of the displacement of the slice mean. -/
private theorem slice_moment {d : Vec k → ℝ} (hd : Law volume d)
    (hm : FiniteSecondMoments d) (x : Vec m) (c : Fin m ⊕ Fin k → ℝ)
    (i j : Fin m ⊕ Fin k) :
    (∫ y, (Sum.elim x y - c) i * (Sum.elim x y - c) j * d y) -
      (Matrix.fromBlocks 0 0 0 (cov d)) i j =
    (Sum.elim x (mean d) - c) i * (Sum.elim x (mean d) - c) j := by
  let w (y : Vec k) := Sum.elim (0 : Vec m) (y - mean d)
  let a := Sum.elim x (mean d) - c
  have hw (s : Fin m ⊕ Fin k) :
      Integrable (fun y => w y s * d y) ∧ (∫ y, w y s * d y) = 0 := by
    cases s with
    | inl s => simp [w]
    | inr s => exact ⟨integrable_centered_coord hd hm s, integral_centered_coord hd hm s⟩
  have hww : Integrable (fun y => w y i * w y j * d y) ∧
      (∫ y, w y i * w y j * d y) = (Matrix.fromBlocks 0 0 0 (cov d)) i j := by
    rcases i with i | i <;> rcases j with j | j
    · simp [w]
    · simp [w]
    · simp [w]
    · exact ⟨integrable_shifted_mul hd hm (mean d) i j, rfl⟩
  have shift (y : Vec k) (s : Fin m ⊕ Fin k) :
      (Sum.elim x y - c) s = w y s + a s := by
    cases s <;> simp [w, a]
  have he : (fun y => (Sum.elim x y - c) i * (Sum.elim x y - c) j * d y) =
      fun y => w y i * w y j * d y + a j * (w y i * d y) +
        a i * (w y j * d y) + (a i * a j) * d y := by
    funext y
    rw [shift, shift]
    ring
  have hi := (hw i).1.const_mul (a j)
  have hj := (hw j).1.const_mul (a i)
  have h1 : Integrable (fun y => w y i * w y j * d y + a j * (w y i * d y)) :=
    hww.1.add hi
  have h2 : Integrable (fun y => w y i * w y j * d y + a j * (w y i * d y) +
      a i * (w y j * d y)) := h1.add hj
  rw [he, integral_add h2 (hd.integrable.const_mul (a i * a j)),
    integral_add h1 hj, integral_add hww.1 hi, integral_const_mul,
    integral_const_mul, integral_const_mul, hww.2, (hw i).2, (hw j).2, hd.mass]
  simp [a]

set_option backward.isDefEq.respectTransparency false in
/-- Extending a matrix by three zero blocks commutes entrywise with integration. -/
private theorem block_integral {X : Type} [MeasurableSpace X] {μ : Measure X}
    {C : X → Matrix (Fin k) (Fin k) ℝ} (hC : Integrable C μ)
    (i j : Fin m ⊕ Fin k) :
    Integrable (fun x => (Matrix.fromBlocks 0 0 0 (C x)) i j) μ ∧
      (Matrix.fromBlocks 0 0 0 (∫ x, C x ∂μ)) i j =
        ∫ x, (Matrix.fromBlocks 0 0 0 (C x)) i j ∂μ := by
  rcases i with i | i <;> rcases j with j | j
  · simp
  · simp
  · simp
  · let L := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
    exact ⟨L.integrable_comp hC, (L.integral_comp_comm hC).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- The joint covariance dominates the expected conditional covariance in
the lower diagonal block. The difference integrates the outer product of
the slice means centered at the joint mean. -/
theorem jointCov_sub_integral_cov_posSemidef (hf : Law volume f)
    (_hp : Law (volume.prod volume) (fun z : Vec m × Vec k => f z.1 * g z.1 z.2))
    (hg : ∀ᵐ x ∂densityMeasure volume f, Law volume (g x) ∧ FiniteSecondMoments (g x))
    (hC : Integrable (fun x => cov (g x)) (densityMeasure volume f))
    (hint : ∀ i j : Fin m ⊕ Fin k, Integrable (fun z : Vec m × Vec k =>
      (Sum.elim z.1 z.2 - jointMean (fun w => f w.1 * g w.1 w.2)) i *
      (Sum.elim z.1 z.2 - jointMean (fun w => f w.1 * g w.1 w.2)) j *
      (f z.1 * g z.1 z.2)) (volume.prod volume)) :
    (jointCov (fun z => f z.1 * g z.1 z.2) -
      Matrix.fromBlocks 0 0 0 (∫ x, cov (g x) ∂densityMeasure volume f)).PosSemidef := by
  let p (z : Vec m × Vec k) := f z.1 * g z.1 z.2
  let v (x : Vec m) := Sum.elim x (mean (g x)) - jointMean p
  refine posSemidef_of_integral_products (μ := densityMeasure volume f) v ?_
  intro i j
  let u (z : Vec m × Vec k) :=
    (Sum.elim z.1 z.2 - jointMean p) i * (Sum.elim z.1 z.2 - jointMean p) j
  obtain ⟨hu, eu⟩ := mixture_integral (g := g) hf u (hint i j)
  obtain ⟨hb, eb⟩ := block_integral hC i j
  have he : (fun x => (∫ y, u (x, y) * g x y) -
      (Matrix.fromBlocks 0 0 0 (cov (g x))) i j) =ᵐ[densityMeasure volume f]
      fun x => v x i * v x j := by
    filter_upwards [hg] with x hx
    exact slice_moment hx.1 hx.2 x (jointMean p) i j
  refine ⟨(hu.sub hb).congr he, ?_⟩
  rw [Matrix.sub_apply, eb, ← integral_congr_ae he, integral_sub hu hb, ← eu]
  rfl

end LogConcaveEntropy278
