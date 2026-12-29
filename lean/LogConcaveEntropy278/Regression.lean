-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Basic

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory

namespace LogConcaveEntropy278

/-! # Schur complements and covariance under conditioning -/

variable {ι κ : Type*}

section Schur

variable [Fintype ι] [DecidableEq ι]
  {A : Matrix ι ι ℝ} {B : Matrix ι κ ℝ} {D E : Matrix κ κ ℝ}

/-- A lower bound on the final block that preserves positivity is also a lower
bound on the Schur complement. -/
theorem schur_cov_ge (hA : A.PosDef)
    (h : (Matrix.fromBlocks A B B.transpose (D - E)).PosSemidef) :
    ((D - B.transpose * A⁻¹ * B) - E).PosSemidef := by
  let := hA.isUnit.invertible
  have hs := Matrix.PosDef.fromBlocks₁₁ B (D - E) hA
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hs
  rw [sub_right_comm]
  exact hs.mp h

omit [Fintype ι] [DecidableEq ι] in
/-- The leading covariance block of a positive definite joint covariance is
positive definite. -/
theorem posDef_leading_block (h : (Matrix.fromBlocks A B B.transpose D).PosDef) :
    A.PosDef :=
  h.submatrix (e := Sum.inl) Sum.inl_injective

variable [Fintype κ] [DecidableEq κ]

/-- Factor the joint determinant into the predictor and residual determinants. -/
theorem det_fromBlocks_schur (hA : A.PosDef) (B : Matrix ι κ ℝ) (D : Matrix κ κ ℝ) :
    (Matrix.fromBlocks A B B.transpose D).det =
      A.det * (D - B.transpose * A⁻¹ * B).det := by
  let := hA.isUnit.invertible
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv]

/-- Positive definiteness of the joint covariance suffices for the factorization. -/
theorem det_schur_of_posDef (h : (Matrix.fromBlocks A B B.transpose D).PosDef) :
    (Matrix.fromBlocks A B B.transpose D).det =
      A.det * (D - B.transpose * A⁻¹ * B).det :=
  det_fromBlocks_schur (posDef_leading_block h) B D

/-- A nondegenerate joint covariance has nondegenerate regression residual. -/
theorem schur_posDef (h : (Matrix.fromBlocks A B B.transpose D).PosDef) :
    (D - B.transpose * A⁻¹ * B).PosDef := by
  have hs : (D - B.transpose * A⁻¹ * B).PosSemidef := by
    simpa only [sub_zero] using schur_cov_ge (E := 0) (D := D) (B := B)
      (posDef_leading_block h) (by simpa only [sub_zero] using h.posSemidef)
  apply hs.posDef_iff_det_ne_zero.mpr
  have hd := h.det_pos.ne'
  rw [det_schur_of_posDef h] at hd
  exact (mul_ne_zero_iff.mp hd).2

/-- The logarithmic determinant splits into its input and residual terms. -/
theorem log_det_schur_of_posDef (h : (Matrix.fromBlocks A B B.transpose D).PosDef) :
    Real.log (Matrix.fromBlocks A B B.transpose D).det =
      Real.log A.det + Real.log (D - B.transpose * A⁻¹ * B).det := by
  rw [det_schur_of_posDef h,
    Real.log_mul (posDef_leading_block h).det_pos.ne' (schur_posDef h).det_pos.ne']

end Schur

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
  {X : ι → Ω → ℝ} {Y M : κ → Ω → ℝ}

/-- The matrix of centered mixed moments, with coordinates indexed first. -/
def crossCov (μ : Measure Ω) (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun i j => covariance (X i) (Y j) μ

/-- Covariance of a concatenated family, in block form. -/
theorem crossCov_sum_elim (μ : Measure Ω) (X : ι → Ω → ℝ) (Y : κ → Ω → ℝ) :
    crossCov μ (Sum.elim X Y) (Sum.elim X Y) =
      Matrix.fromBlocks (crossCov μ X X) (crossCov μ X Y)
        (crossCov μ X Y).transpose (crossCov μ Y Y) := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · rfl
  · rfl
  · exact covariance_comm (Y i) (X j)
  · rfl

section Residual

variable [IsFiniteMeasure μ]

theorem crossCov_posSemidef [Finite ι] (hX : ∀ i, MemLp (X i) 2 μ) :
    (crossCov μ X X).PosSemidef :=
  posSemidef_covariance hX

theorem crossCov_sum_elim_posSemidef [Finite ι] [Finite κ]
    (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ j, MemLp (Y j) 2 μ) :
    (crossCov μ (Sum.elim X Y) (Sum.elim X Y)).PosSemidef := by
  apply crossCov_posSemidef
  rintro (i | j)
  · exact hX i
  · exact hY j

/-- If the prediction errors are uncorrelated with both the inputs and the
predictions, removing their covariance leaves the joint covariance of the
inputs and predictions. -/
theorem residual_block_eq_cov
    (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ j, MemLp (Y j) 2 μ)
    (hM : ∀ j, MemLp (M j) 2 μ)
    (hXr : ∀ i j, covariance (X i) (Y j - M j) μ = 0)
    (hMr : ∀ i j, covariance (M i) (Y j - M j) μ = 0) :
    Matrix.fromBlocks (crossCov μ X X) (crossCov μ X Y) (crossCov μ X Y).transpose
      (crossCov μ Y Y - crossCov μ (Y - M) (Y - M)) =
        crossCov μ (Sum.elim X M) (Sum.elim X M) := by
  have hB : crossCov μ X Y = crossCov μ X M := by
    ext i j
    exact sub_eq_zero.mp ((covariance_sub_right (hX i) (hY j) (hM j)).symm.trans (hXr i j))
  have hD : crossCov μ Y Y - crossCov μ (Y - M) (Y - M) = crossCov μ M M := by
    ext i j
    change covariance (Y i) (Y j) μ - covariance (Y i - M i) (Y j - M j) μ =
      covariance (M i) (M j) μ
    rw [covariance_sub_left (hY i) (hM i) ((hY j).sub (hM j)), hMr i j, sub_zero,
      covariance_sub_right (hY i) (hY j) (hM j), sub_sub_cancel, covariance_comm (Y i),
      covariance_comm (M i)]
    exact sub_eq_zero.mp ((covariance_sub_right (hM j) (hY i) (hM i)).symm.trans (hMr j i))
  rw [hB, hD, crossCov_sum_elim]

/-- The block inequality for any square-integrable predictor satisfying the
two orthogonality conditions. -/
theorem residual_block_posSemidef [Finite ι] [Finite κ]
    (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ j, MemLp (Y j) 2 μ)
    (hM : ∀ j, MemLp (M j) 2 μ)
    (hXr : ∀ i j, covariance (X i) (Y j - M j) μ = 0)
    (hMr : ∀ i j, covariance (M i) (Y j - M j) μ = 0) :
    (Matrix.fromBlocks (crossCov μ X X) (crossCov μ X Y) (crossCov μ X Y).transpose
      (crossCov μ Y Y - crossCov μ (Y - M) (Y - M))).PosSemidef := by
  rw [residual_block_eq_cov hX hY hM hXr hMr]
  exact crossCov_sum_elim_posSemidef hX hM

end Residual

section Conditional

variable {m : MeasurableSpace Ω}

/-- Coordinatewise conditional means with respect to the sub-σ-algebra `m`. -/
def condMean (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (Y : κ → Ω → ℝ) : κ → Ω → ℝ :=
  fun j => μ[Y j | m]

/-- Conditional covariance of two real random variables, defined by conditioning
the product of their prediction errors. -/
def condCov (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (U V : Ω → ℝ) : Ω → ℝ :=
  μ[(U - μ[U | m]) * (V - μ[V | m]) | m]

/-- Entrywise expectation of the conditional covariance matrix. -/
def meanCondCov (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (Y : κ → Ω → ℝ) :
    Matrix κ κ ℝ :=
  Matrix.of fun i j => ∫ ω, condCov μ m (Y i) (Y j) ω ∂μ

/-- A matrix-valued version of the conditional covariance. -/
def condCovMatrix (μ : Measure[m₀] Ω) (m : MeasurableSpace Ω) (Y : κ → Ω → ℝ)
    (ω : Ω) : Matrix κ κ ℝ :=
  Matrix.of fun i j => condCov μ m (Y i) (Y j) ω

open scoped Matrix.Norms.Elementwise in
/-- The entrywise expectation agrees with the Bochner integral of the matrix. -/
theorem meanCondCov_eq_integral [Fintype κ] :
    meanCondCov μ m Y = ∫ ω, condCovMatrix μ m Y ω ∂μ := by
  let F : Ω → κ → κ → ℝ := fun ω i j => condCov μ m (Y i) (Y j) ω
  have hF : Integrable F μ :=
    Integrable.of_eval fun _ => Integrable.of_eval fun _ => integrable_condExp
  ext i j
  change (∫ ω, F ω i j ∂μ) = (∫ ω, F ω ∂μ) i j
  rw [eval_integral hF.eval i, eval_integral (hF.eval i).eval j]

variable [IsProbabilityMeasure μ]

/-- A square-integrable observable measurable with respect to the conditioning
information is uncorrelated with the conditional prediction error. -/
theorem covariance_condExp_error {U V : Ω → ℝ} (hm : m ≤ m₀)
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) (hUm : AEStronglyMeasurable[m] U μ) :
    covariance U (V - μ[V | m]) μ = 0 := by
  have hp : (∫ ω, (U * μ[V | m]) ω ∂μ) = ∫ ω, (U * V) ω ∂μ := by
    rw [← integral_condExp (μ := μ) (f := U * V) hm]
    exact integral_congr_ae (condExp_mul_of_aestronglyMeasurable_left hUm
      (hU.integrable_mul hV) (hV.integrable one_le_two)).symm
  rw [covariance_sub_right hU hV (hV.condExp one_le_two),
    covariance_eq_sub hU hV, covariance_eq_sub hU (hV.condExp one_le_two),
    integral_condExp hm, hp, sub_self]

/-- Prediction errors have zero mean, so their centered covariance is exactly
the expectation of the conditional covariance. -/
theorem meanCondCov_eq_residual (hm : m ≤ m₀) (hY : ∀ j, MemLp (Y j) 2 μ) :
    meanCondCov μ m Y = crossCov μ (Y - condMean μ m Y) (Y - condMean μ m Y) := by
  ext i j
  change (∫ ω, condCov μ m (Y i) (Y j) ω ∂μ) =
    covariance (Y i - μ[Y i | m]) (Y j - μ[Y j | m]) μ
  have hr (k : κ) : MemLp (Y k - μ[Y k | m]) 2 μ :=
    (hY k).sub ((hY k).condExp one_le_two)
  rw [condCov, integral_condExp hm, covariance_eq_sub (hr i) (hr j),
    integral_sub' ((hY i).integrable one_le_two) integrable_condExp, integral_condExp hm,
    sub_self, zero_mul, sub_zero]

/-- The expectation of a conditional covariance is positive semidefinite. -/
theorem meanCondCov_posSemidef [Finite κ] (hm : m ≤ m₀) (hY : ∀ j, MemLp (Y j) 2 μ) :
    (meanCondCov μ m Y).PosSemidef := by
  rw [meanCondCov_eq_residual hm hY]
  exact crossCov_posSemidef fun j => (hY j).sub ((hY j).condExp one_le_two)

/-- Removing the mean conditional covariance from the final block gives
the covariance of the inputs paired with the conditional means. -/
theorem condCov_block_eq_cov (hm : m ≤ m₀)
    (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ j, MemLp (Y j) 2 μ)
    (hXm : ∀ i, AEStronglyMeasurable[m] (X i) μ) :
    Matrix.fromBlocks (crossCov μ X X) (crossCov μ X Y) (crossCov μ X Y).transpose
      (crossCov μ Y Y - meanCondCov μ m Y) =
        crossCov μ (Sum.elim X (condMean μ m Y)) (Sum.elim X (condMean μ m Y)) := by
  have hM (j : κ) : MemLp (condMean μ m Y j) 2 μ := (hY j).condExp one_le_two
  rw [meanCondCov_eq_residual hm hY]
  exact residual_block_eq_cov hX hY hM
    (fun i j => covariance_condExp_error hm (hX i) (hY j) (hXm i))
    (fun i j => covariance_condExp_error hm (hM i) (hY j)
      stronglyMeasurable_condExp.aestronglyMeasurable)

/-- The block inequality requires no invertibility of the input covariance. -/
theorem condCov_block_posSemidef [Finite ι] [Finite κ] (hm : m ≤ m₀)
    (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ j, MemLp (Y j) 2 μ)
    (hXm : ∀ i, AEStronglyMeasurable[m] (X i) μ) :
    (Matrix.fromBlocks (crossCov μ X X) (crossCov μ X Y) (crossCov μ X Y).transpose
      (crossCov μ Y Y - meanCondCov μ m Y)).PosSemidef := by
  rw [condCov_block_eq_cov hm hX hY hXm]
  exact crossCov_sum_elim_posSemidef hX fun j => (hY j).condExp one_le_two

/-- Linear regression on the inputs leaves at least the mean conditional
covariance whenever the conditioning information contains the inputs. -/
theorem schur_cov_ge_meanCondCov [Fintype ι] [DecidableEq ι] [Finite κ] (hm : m ≤ m₀)
    (hX : ∀ i, MemLp (X i) 2 μ) (hY : ∀ j, MemLp (Y j) 2 μ)
    (hXm : ∀ i, AEStronglyMeasurable[m] (X i) μ) (hA : (crossCov μ X X).PosDef) :
    ((crossCov μ Y Y - (crossCov μ X Y).transpose * (crossCov μ X X)⁻¹ * crossCov μ X Y)
      - meanCondCov μ m Y).PosSemidef :=
  schur_cov_ge hA (condCov_block_posSemidef hm hX hY hXm)

end Conditional

/-- Conditioning on the input vector itself. Here `Function.swap` simply
takes the coordinate index before the sample point. -/
theorem schur_cov_ge_given_X [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] [Fintype κ]
    {X : Ω → ι → ℝ} {Y : Ω → κ → ℝ} (hX : Measurable X)
    (hX₂ : MemLp X 2 μ) (hY₂ : MemLp Y 2 μ)
    (hA : (crossCov μ (Function.swap X) (Function.swap X)).PosDef) :
    let A := crossCov μ (Function.swap X) (Function.swap X)
    let B := crossCov μ (Function.swap X) (Function.swap Y)
    let D := crossCov μ (Function.swap Y) (Function.swap Y)
    let E := meanCondCov μ (MeasurableSpace.comap X inferInstance) (Function.swap Y)
    ((D - B.transpose * A⁻¹ * B) - E).PosSemidef :=
  schur_cov_ge_meanCondCov (X := Function.swap X) (Y := Function.swap Y)
    hX.comap_le hX₂.eval hY₂.eval
    (fun i => ((measurable_pi_apply i).comp (comap_measurable X)).aestronglyMeasurable) hA

end LogConcaveEntropy278
