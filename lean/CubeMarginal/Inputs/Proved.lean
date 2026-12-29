-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib.Analysis.Calculus.ContDiff.WithLp
public import Mathlib.Analysis.Calculus.FDeriv.WithLp
public import CubeMarginal.Inputs.Published
public import CubeMarginal.Core.DensityTools
public import LeanPool.KLS.KLSOpenAI.Target

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace CubeMarginal.Inputs

open OAI.LeanBlast.KLS (Space densityMeasure IsLogConcaveDensity IsIsotropic)

/-! # The inequality of Song and Zhang from the library `LeanPool.KLS`

The library states its bound on `EuclideanSpace ℝ (Fin n)`. Here a density and a test function
on `Vec n` are pulled back along the volume preserving map `WithLp.ofLp`. -/

variable {n : ℕ} {f : Vec n → ℝ}

/-- A function on `Vec n` as a function on Euclidean space. -/
def onSpace (g : Vec n → ℝ) (x : Space n) : ℝ := g (WithLp.ofLp x)

theorem Isotropic.fiberDensity (hf : Isotropic f) : FiberDensity f :=
  ⟨hf.nonneg, hf.measurable, hf.logConcave, hf.mass⟩

private theorem measurable_ofLp' : Measurable fun x : Space n => (WithLp.ofLp x : Vec n) :=
  (MeasurableEquiv.toLp 2 (Vec n)).symm.measurable

private theorem ofLp_embedding : MeasurableEmbedding fun x : Space n => (WithLp.ofLp x : Vec n) :=
  (MeasurableEquiv.toLp 2 (Vec n)).symm.measurableEmbedding

theorem integral_onSpace (hf : FiberDensity f) (g : Vec n → ℝ) :
    (∫ x, onSpace g x ∂densityMeasure (onSpace f)) = ∫ y, g y * f y := by
  have hm : Measurable fun x : Space n => ENNReal.ofReal (onSpace f x) :=
    (hf.measurable.comp measurable_ofLp').ennreal_ofReal
  rw [densityMeasure, integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  rw [← (PiLp.volume_preserving_ofLp (Fin n)).integral_comp ofLp_embedding fun y => g y * f y]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change (ENNReal.ofReal (f (WithLp.ofLp x))).toReal • g (WithLp.ofLp x) = _
  rw [ENNReal.toReal_ofReal (hf.nonneg _), smul_eq_mul, mul_comm]

theorem integrable_onSpace (hf : FiberDensity f) {g : Vec n → ℝ}
    (hg : Integrable fun y => g y * f y) :
    Integrable (onSpace g) (densityMeasure (onSpace f)) := by
  have hm : Measurable fun x : Space n => ENNReal.ofReal (onSpace f x) :=
    (hf.measurable.comp measurable_ofLp').ennreal_ofReal
  rw [densityMeasure, integrable_withDensity_iff_integrable_smul' hm
    (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  have h := ((PiLp.volume_preserving_ofLp (Fin n)).integrable_comp_emb ofLp_embedding).mpr hg
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  change g (WithLp.ofLp x) * f (WithLp.ofLp x) =
    (ENNReal.ofReal (f (WithLp.ofLp x))).toReal • g (WithLp.ofLp x)
  rw [ENNReal.toReal_ofReal (hf.nonneg _), smul_eq_mul, mul_comm]

private theorem probability_onSpace (hf : FiberDensity f) :
    IsProbabilityMeasure (densityMeasure (onSpace f)) := by
  constructor
  have hi : Integrable (onSpace f) :=
    ((PiLp.volume_preserving_ofLp (Fin n)).integrable_comp_emb ofLp_embedding).mpr hf.integrable
  have h1 : (∫ x : Space n, onSpace f x) = 1 := by
    rw [← hf.mass]
    exact (PiLp.volume_preserving_ofLp (Fin n)).integral_comp ofLp_embedding f
  rw [densityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Filter.Eventually.of_forall fun x => hf.nonneg _), h1, ENNReal.ofReal_one]

private theorem log_concave_onSpace (hf : FiberDensity f) :
    ConcaveOn ℝ {x | 0 < onSpace f x} fun x => Real.log (onSpace f x) := by
  have key (x y : Space n) (hx : 0 < onSpace f x) (hy : 0 < onSpace f y) (a b : ℝ) (ha : 0 < a)
      (hb : 0 < b) (hab : a + b = 1) :
      0 < onSpace f x ^ a * onSpace f y ^ b ∧
        onSpace f x ^ a * onSpace f y ^ b ≤ onSpace f (a • x + b • y) := by
    refine ⟨mul_pos (Real.rpow_pos_of_pos hx _) (Real.rpow_pos_of_pos hy _), ?_⟩
    have h := hf.logConcave (WithLp.ofLp x) (WithLp.ofLp y) b hb (by linarith)
    rw [show 1 - b = a by linarith] at h
    exact h
  constructor
  · intro x hx y hy a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      subst hab
      simpa using hy
    rcases hb.eq_or_lt with rfl | hb
    · rw [add_zero] at hab
      subst hab
      simpa using hx
    obtain ⟨h0, h1⟩ := key x y hx hy a b ha hb hab
    exact h0.trans_le h1
  · intro x hx y hy a b ha hb hab
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab
      subst hab
      simp
    rcases hb.eq_or_lt with rfl | hb
    · rw [add_zero] at hab
      subst hab
      simp
    obtain ⟨h0, h1⟩ := key x y hx hy a b ha hb hab
    have h2 := Real.log_le_log h0 h1
    rw [Real.log_mul (Real.rpow_pos_of_pos hx _).ne' (Real.rpow_pos_of_pos hy _).ne',
      Real.log_rpow hx, Real.log_rpow hy] at h2
    exact h2

theorem isLogConcaveDensity_onSpace (hf : FiberDensity f) : IsLogConcaveDensity (onSpace f) :=
  ⟨fun _ => hf.nonneg _, hf.measurable.comp measurable_ofLp', probability_onSpace hf,
    log_concave_onSpace hf⟩

theorem isIsotropic_onSpace (hf : Isotropic f) : IsIsotropic (densityMeasure (onSpace f)) := by
  have hd := hf.fiberDensity
  have hm (i : Fin n) : (∫ y, y i * f y) = 0 := congrFun hf.mean_zero i
  refine ⟨fun i => ?_, fun i j => ?_, fun i => ?_, fun i j => ?_⟩
  · exact integrable_onSpace hd ((Tame.coord i).integrable hd)
  · exact integrable_onSpace hd (((Tame.coord i).mul (Tame.coord j)).integrable hd)
  · exact (integral_onSpace hd fun y => y i).trans (hm i)
  · refine (integral_onSpace hd fun y => y i * y j).trans ?_
    have h := congrFun (congrFun hf.cov_one i) j
    rw [Matrix.one_apply] at h
    rw [← h]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    change y i * y j * f y = (y i - mean f i) * (y j - mean f j) * f y
    rw [hf.mean_zero, Pi.zero_apply, Pi.zero_apply, sub_zero, sub_zero]

/-- The squared Euclidean norm of the gradient. -/
theorem norm_gradient_onSpace {b : Vec n → ℝ} (hb : Differentiable ℝ b) (x : Space n) :
    ‖gradient (onSpace b) x‖ ^ 2 = gradSq b (WithLp.ofLp x) := by
  have hd : HasFDerivAt (onSpace b) ((fderiv ℝ b (WithLp.ofLp x)).comp
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).toContinuousLinearMap) x :=
    (hb (WithLp.ofLp x)).hasFDerivAt.comp x (PiLp.hasFDerivAt_ofLp 2 x)
  have hi (i : Fin n) : gradient (onSpace b) x i =
      fderiv ℝ b (WithLp.ofLp x) (Pi.single i 1) := by
    have h1 : inner ℝ (gradient (onSpace b) x) (EuclideanSpace.single i (1 : ℝ)) =
        fderiv ℝ (onSpace b) x (EuclideanSpace.single i (1 : ℝ)) := by
      rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply]
    rw [hd.fderiv, EuclideanSpace.inner_single_right] at h1
    have h2 : (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ) (EuclideanSpace.single i 1) =
        Pi.single i (1 : ℝ) := rfl
    simpa [h2] using h1
  rw [EuclideanSpace.real_norm_sq_eq, gradSq]
  exact Finset.sum_congr rfl fun i _ => by rw [hi]

theorem gradSq_nonneg (b : Vec n → ℝ) (x : Vec n) : 0 ≤ gradSq b x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_gradSq {b : Vec n → ℝ} (hb : ContDiff ℝ ∞ b) : Continuous (gradSq b) :=
  continuous_finsetSum _ fun _ _ =>
    ((hb.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2

/-- In dimension zero both sides vanish. -/
private theorem bound_zero {f : Vec 0 → ℝ} (hf : FiberDensity f) {C : ℝ} (hC : 0 < C)
    (b : Vec 0 → ℝ) :
    (∫ x, (b x - ∫ y, b y * f y) ^ 2 * f x) ≤ C * ∫ x, gradSq b x * f x := by
  have hb (y : Vec 0) : b y = b 0 := congrArg b (Subsingleton.elim _ _)
  have h1 : (∫ y, b y * f y) = b 0 := by
    simp_rw [hb]
    rw [integral_const_mul, hf.mass, mul_one]
  have h2 : (∫ x, (b x - ∫ y, b y * f y) ^ 2 * f x) = 0 := by
    rw [h1]
    simp_rw [hb, sub_self]
    simp
  rw [h2]
  exact mul_nonneg hC.le (integral_nonneg fun x => mul_nonneg (gradSq_nonneg b x) (hf.nonneg x))

private theorem bound_pos (hf : FiberDensity f) {C : ℝ} (hC : 0 < C)
    (h : ∀ g : Space n → ℝ, LocallyLipschitz g → MemLp g 2 (densityMeasure (onSpace f)) →
      ENNReal.ofReal (OAI.LeanBlast.KLS.variance (densityMeasure (onSpace f)) g) ≤
        ENNReal.ofReal C *
          ∫⁻ x, (ENNReal.ofReal ‖gradient g x‖) ^ 2 ∂densityMeasure (onSpace f))
    {b : Vec n → ℝ} (hb : ContDiff ℝ ∞ b) {B : ℝ} (hB : ∀ x, |b x| ≤ B ∧ gradSq b x ≤ B) :
    (∫ x, (b x - ∫ y, b y * f y) ^ 2 * f x) ≤ C * ∫ x, gradSq b x * f x := by
  have hp := probability_onSpace hf
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).1
  have hg : ContDiff ℝ ∞ (onSpace b) := hb.comp PiLp.contDiff_ofLp
  have hL : MemLp (onSpace b) 2 (densityMeasure (onSpace f)) :=
    MemLp.of_bound hg.continuous.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun x => (hB (WithLp.ofLp x)).1)
  have h1 := h (onSpace b) ((hg.of_le (by simp)).locallyLipschitz) hL
  have hv : OAI.LeanBlast.KLS.variance (densityMeasure (onSpace f)) (onSpace b) =
      ∫ x, (b x - ∫ y, b y * f y) ^ 2 * f x := by
    have h2 : OAI.LeanBlast.KLS.expectation (densityMeasure (onSpace f)) (onSpace b) =
        ∫ y, b y * f y := integral_onSpace hf b
    rw [OAI.LeanBlast.KLS.variance, h2]
    exact integral_onSpace hf fun x => (b x - ∫ y, b y * f y) ^ 2
  have hT : Tame (gradSq b) := ⟨continuous_gradSq hb, B, 0, hB0, fun y => by
    rw [abs_of_nonneg (gradSq_nonneg b y), pow_zero, mul_one]
    exact (hB y).2⟩
  have hE : (∫⁻ x, (ENNReal.ofReal ‖gradient (onSpace b) x‖) ^ 2 ∂densityMeasure (onSpace f)) =
      ENNReal.ofReal (∫ x, gradSq b x * f x) := by
    rw [← integral_onSpace hf (gradSq b), ofReal_integral_eq_lintegral_ofReal
      (integrable_onSpace hf (hT.integrable hf))
      (Filter.Eventually.of_forall fun x => gradSq_nonneg b _)]
    refine lintegral_congr fun x => ?_
    rw [← ENNReal.ofReal_pow (norm_nonneg _),
      norm_gradient_onSpace (hb.differentiable (by simp)) x]
    rfl
  have h0 : 0 ≤ ∫ x, gradSq b x * f x :=
    integral_nonneg fun x => mul_nonneg (gradSq_nonneg b x) (hf.nonneg x)
  rw [hv, hE, ← ENNReal.ofReal_mul hC.le] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.le h0)).mp h1

/-- **The inequality of Song and Zhang holds.** The library proves it for locally Lipschitz
functions, in every dimension at least one. -/
theorem songZhang : SongZhang := by
  obtain ⟨C, hC, h⟩ := KLSOpenAI.kls_locallyLipschitz
  refine ⟨C, hC, fun n f hf b hb ⟨B, hB⟩ => ?_⟩
  have hd := hf.fiberDensity
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact bound_zero hd hC b
  · exact bound_pos hd hC
      (h n hn (onSpace f) (isLogConcaveDensity_onSpace hd) (isIsotropic_onSpace hf)) hb hB

end CubeMarginal.Inputs
