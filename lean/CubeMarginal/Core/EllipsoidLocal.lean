-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.MovingRegular
public import CubeMarginal.Core.DensityTools
public import CubeMarginal.Core.TvBasic
public import CubeMarginal.Core.MatrixLogFirst
public import CubeMarginal.Core.MatrixLogContinuous
public import CubeMarginal.Core.MatrixLogSecond

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

/-! ### Mean, covariance and volume of an ellipsoid -/

section Body

variable {n : ℕ}

-- We use the weight n + 2 - sqNorm x, which changes sign at the boundary
-- of the standard ball. Its integral gives a quadratic bound on the
-- volume displaced across the boundary.

private lemma ellipsoidLocal_body (n : ℕ) : ConvexBody (stdBall n) := by
  let L : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] Vec n :=
    WithLp.linearEquiv 2 ℝ (Vec n)
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n))
    (Real.sqrt ((n : ℝ) + 2))
  have hB : ConvexBody B := by
    refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, ⟨0, ?_⟩⟩
    exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by positivity))
  have he : stdBall n = L '' B := by
    ext x
    have hm : x ∈ L '' B ↔ L.symm x ∈ B :=
      Set.mem_image_iff_of_inverse L.symm_apply_apply L.apply_symm_apply
    have hs : ‖L.symm x‖ ^ 2 = sqNorm x :=
      EuclideanSpace.real_norm_sq_eq (L.symm x)
    rw [stdBall, Set.mem_setOf_eq, hm]
    unfold B
    rw [Metric.mem_closedBall, dist_zero_right,
      Real.le_sqrt (norm_nonneg _) (show 0 ≤ (n : ℝ) + 2 by positivity), hs]
  rw [he]
  let H := L.toContinuousLinearEquiv.toHomeomorph
  refine ⟨hB.compact.image L.toContinuousLinearEquiv.continuous,
    hB.convex.linear_image L.toLinearMap, ?_⟩
  change (interior (H '' B)).Nonempty
  rw [← H.image_interior]
  exact hB.interior_nonempty.image H

private lemma ellipsoidLocal_image_body {B : Set (Vec n)} (h : ConvexBody B)
    (T : Vec n ≃ₗ[ℝ] Vec n) (c : Vec n) :
    ConvexBody ((fun y => T y + c) '' B) := by
  let H := T.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight c)
  have e : (fun y => T y + c) = H := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [e]
    exact h.compact.image H.continuous
  · rw [← Set.image_image (fun y : Vec n => y + c) T B]
    simpa [add_comm] using (h.convex.linear_image T.toLinearMap).translate c
  · rw [e, ← H.image_interior]
    exact h.interior_nonempty.image H

private lemma ellipsoidLocal_smul (a : ℝ) (x : Vec n) :
    sqNorm (a • x) = a ^ 2 * sqNorm x := by
  simp only [sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private lemma ellipsoidLocal_represent {E : Set (Vec n)} (h : Ellipsoid E) :
    ∃ (T : Vec n ≃ₗ[ℝ] Vec n) (c : Vec n),
      E = (fun x => T x + c) '' stdBall n := by
  obtain ⟨T, c, rfl⟩ := h
  let a := Real.sqrt ((n : ℝ) + 2)
  have ha : 0 < a := by
    unfold a
    positivity
  let L := LinearEquiv.smulOfNeZero ℝ (Vec n) a ha.ne'
  have hL : L '' ball n = stdBall n := by
    ext x
    obtain ⟨y, rfl⟩ := L.surjective x
    rw [L.injective.mem_set_image]
    change sqNorm y ≤ 1 ↔ sqNorm (a • y) ≤ (n : ℝ) + 2
    rw [ellipsoidLocal_smul, show a ^ 2 = (n : ℝ) + 2 from Real.sq_sqrt (by positivity)]
    constructor
    · exact mul_le_of_le_one_right (by positivity)
    · intro h'
      exact le_of_not_gt fun hy =>
        h'.not_gt (lt_mul_of_one_lt_right (by positivity) hy)
  refine ⟨L.symm.trans T, c, ?_⟩
  rw [← hL, Set.image_image]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

private lemma ellipsoidLocal_volume (T : Vec n ≃ₗ[ℝ] Vec n) (c : Vec n) (B : Set (Vec n)) :
    volume.real ((fun x => T x + c) '' B) =
      |(T : Vec n →ₗ[ℝ] Vec n).det| * volume.real B := by
  have hlin : volume (T '' B) =
      ENNReal.ofReal |(T : Vec n →ₗ[ℝ] Vec n).det| * volume B :=
    Measure.addHaar_image_linearMap (volume : Measure (Vec n))
      (T : Vec n →ₗ[ℝ] Vec n) B
  simp only [Measure.real_def]
  rw [← Set.image_image (fun z : Vec n => z + c) T B,
    Set.image_add_right, measure_preimage_add_right, hlin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma ellipsoidLocal_indicator (B : Set (Vec n)) (f : Vec n → ℝ) :
    (fun x => f x * unif B x) =
      B.indicator (fun x => f x * (volume.real B)⁻¹) := by
  funext x
  exact (Set.indicator_mul_right B f (fun _ => (volume.real B)⁻¹) (i := x)).symm

private lemma ellipsoidLocal_integrable {B : Set (Vec n)} (h : ConvexBody B)
    {f : Vec n → ℝ} (hf : Continuous f) :
    Integrable (fun x => f x * unif B x) := by
  rw [ellipsoidLocal_indicator, integrable_indicator_iff h.compact.measurableSet]
  exact (hf.mul continuous_const).continuousOn.integrableOn_compact h.compact

private lemma ellipsoidLocal_average {B : Set (Vec n)} (h : ConvexBody B) (f : Vec n → ℝ) :
    (∫ x, f x * unif B x) = (∫ x in B, f x) * (volume.real B)⁻¹ := by
  rw [ellipsoidLocal_indicator, integral_indicator h.compact.measurableSet, integral_mul_const]

private lemma ellipsoidLocal_push {B : Set (Vec n)} (h : ConvexBody B)
    (T : Vec n ≃ₗ[ℝ] Vec n) (c : Vec n) (f : Vec n → ℝ) :
    (∫ y, f y * unif ((fun x => T x + c) '' B) y) =
      ∫ x, f (T x + c) * unif B x := by
  let L : Vec n →L[ℝ] Vec n :=
    LinearMap.toContinuousLinearMap (T : Vec n →ₗ[ℝ] Vec n)
  have hd : ∀ y ∈ B, HasFDerivWithinAt (fun z => T z + c) L B y := by
    intro y _
    exact (L.hasFDerivAt.add_const c).hasFDerivWithinAt
  have hi : Function.Injective (fun z => T z + c) :=
    fun _ _ he => T.injective (add_right_cancel he)
  have hj := integral_image_eq_integral_abs_det_fderiv_smul volume
    h.compact.measurableSet hd hi.injOn f
  have hdet : L.det = (T : Vec n →ₗ[ℝ] Vec n).det := rfl
  rw [hdet] at hj
  simp only [smul_eq_mul, integral_const_mul] at hj
  have hn : |(T : Vec n →ₗ[ℝ] Vec n).det| ≠ 0 :=
    abs_ne_zero.mpr T.isUnit_det'.ne_zero
  rw [ellipsoidLocal_average (ellipsoidLocal_image_body h T c),
    ellipsoidLocal_average h (fun x => f (T x + c)), hj, ellipsoidLocal_volume,
    mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ hn, one_mul]

private lemma ellipsoidLocal_scale (n : ℕ) {a : ℝ} (ha : 0 < a) :
    ConvexBody ((fun x : Vec n => a • x) '' stdBall n) ∧
    volume.real ((fun x : Vec n => a • x) '' stdBall n) =
      a ^ n * volume.real (stdBall n) ∧
    (∫ x, sqNorm x * unif ((fun y : Vec n => a • y) '' stdBall n) x) =
      a ^ 2 * ∫ x, sqNorm x * unif (stdBall n) x := by
  let T := LinearEquiv.smulOfNeZero ℝ (Vec n) a ha.ne'
  have hTx (x : Vec n) : T x = a • x := rfl
  have he : (fun x : Vec n => a • x) = fun x => T x + 0 := by
    funext x
    rw [add_zero, hTx]
  rw [he]
  refine ⟨ellipsoidLocal_image_body (ellipsoidLocal_body n) T 0, ?_, ?_⟩
  · have hT : (T : Vec n →ₗ[ℝ] Vec n) = a • LinearMap.id := by
      apply LinearMap.ext
      intro x
      rfl
    have hdim : Module.finrank ℝ (Vec n) = n := by
      simp only [Vec, Module.finrank_pi, Fintype.card_fin]
    rw [ellipsoidLocal_volume, hT, LinearMap.det_smul, LinearMap.det_id, mul_one,
      hdim, abs_of_pos (pow_pos ha n)]
  · rw [ellipsoidLocal_push (ellipsoidLocal_body n) T 0 sqNorm]
    simp only [add_zero, hTx, ellipsoidLocal_smul, mul_assoc, integral_const_mul]

private lemma ellipsoidLocal_nonneg (A : Set (Vec n)) (x : Vec n) : 0 ≤ unif A x := by
  unfold unif
  exact Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr measureReal_nonneg) x

private lemma ellipsoidLocal_level {A : Set (Vec n)} {r : ℝ} (hr : 0 < r)
    (hv : volume.real A = r * volume.real (stdBall n)) (x : Vec n) (hx : x ∈ A) :
    r * unif A x = (volume.real (stdBall n))⁻¹ := by
  rw [unif, Set.indicator_of_mem hx, hv, mul_inv, mul_inv_cancel_left₀ hr.ne']

-- The standard ball maximizes the integral of the weight over all sets.
private lemma ellipsoidLocal_maximal {A : Set (Vec n)} {r : ℝ} (hr : 0 < r)
    (hv : volume.real A = r * volume.real (stdBall n)) (x : Vec n) :
    r * (((n : ℝ) + 2 - sqNorm x) * unif A x) ≤
      ((n : ℝ) + 2 - sqNorm x) * unif (stdBall n) x := by
  rw [mul_left_comm r]
  by_cases h : x ∈ stdBall n
  · have hw : 0 ≤ (n : ℝ) + 2 - sqNorm x :=
      sub_nonneg.mpr h
    refine mul_le_mul_of_nonneg_left ?_ hw
    by_cases hx : x ∈ A
    · apply le_of_eq
      rw [ellipsoidLocal_level hr hv x hx, unif, Set.indicator_of_mem h]
    · rw [show unif A x = 0 from Set.indicator_of_notMem hx _, mul_zero]
      exact ellipsoidLocal_nonneg _ _
  · have h' : ¬sqNorm x ≤ (n : ℝ) + 2 := h
    have hw : (n : ℝ) + 2 - sqNorm x ≤ 0 :=
      sub_nonpos.mpr (not_le.mp h').le
    rw [show unif (stdBall n) x = 0 from Set.indicator_of_notMem h _, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hw (mul_nonneg hr.le (ellipsoidLocal_nonneg _ _))

private lemma ellipsoidLocal_weight_integrable {A : Set (Vec n)} (h : ConvexBody A) :
    Integrable (fun x => ((n : ℝ) + 2 - sqNorm x) * unif A x) := by
  apply ellipsoidLocal_integrable h
  unfold sqNorm
  fun_prop

private lemma ellipsoidLocal_weight {A : Set (Vec n)} (h : ConvexBody A) :
    (∫ x, ((n : ℝ) + 2 - sqNorm x) * unif A x) =
      (n : ℝ) + 2 - ∫ x, sqNorm x * unif A x := by
  have hi : Integrable (fun x => sqNorm x * unif A x) := by
    apply ellipsoidLocal_integrable h
    unfold sqNorm
    fun_prop
  simp only [sub_mul]
  rw [integral_sub ((unif_facts h).2.2.1.const_mul _) hi, integral_const_mul,
    (unif_facts h).2.2.2, mul_one]

-- Differentiating the weighted volume of a dilated ball at its maximum
-- determines the radial second moment, including in dimension zero.
private lemma ellipsoidLocal_radial (n : ℕ) :
    (∫ x, sqNorm x * unif (stdBall n) x) = (n : ℝ) := by
  let s := ∫ x, sqNorm x * unif (stdBall n) x
  have hm : IsLocalMax (fun a : ℝ => a ^ n * ((n : ℝ) + 2 - a ^ 2 * s)) 1 := by
    unfold IsLocalMax IsMaxFilter
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with a ha
    change 0 < a at ha
    obtain ⟨hb, hv, hs⟩ := ellipsoidLocal_scale n ha
    have h := integral_mono ((ellipsoidLocal_weight_integrable hb).const_mul (a ^ n))
      (ellipsoidLocal_weight_integrable (ellipsoidLocal_body n)) (ellipsoidLocal_maximal (pow_pos ha n) hv)
    rw [integral_const_mul, ellipsoidLocal_weight hb, hs, ellipsoidLocal_weight (ellipsoidLocal_body n)] at h
    simpa only [one_pow, one_mul, s] using h
  have hd := (hasDerivAt_pow n (1 : ℝ)).fun_mul
    (((hasDerivAt_pow 2 (1 : ℝ)).mul_const s).const_sub ((n : ℝ) + 2))
  have hz := hm.hasDerivAt_eq_zero hd
  simp only [one_pow, mul_one, one_mul, Nat.cast_ofNat] at hz
  change s = (n : ℝ)
  apply mul_left_cancel₀ (show (n : ℝ) + 2 ≠ 0 by positivity)
  linarith only [hz]

private lemma ellipsoidLocal_invariant (T : Vec n ≃ₗ[ℝ] Vec n)
    (hT : ∀ x, sqNorm (T x) = sqNorm x) (f : Vec n → ℝ) :
    (∫ x, f x * unif (stdBall n) x) = ∫ x, f (T x) * unif (stdBall n) x := by
  have he : T '' stdBall n = stdBall n := by
    ext x
    obtain ⟨y, rfl⟩ := T.surjective x
    rw [T.injective.mem_set_image]
    simp only [stdBall, Set.mem_setOf_eq, hT]
  simpa only [add_zero, he] using ellipsoidLocal_push (ellipsoidLocal_body n) T 0 f

private lemma ellipsoidLocal_reflect (i : Fin n) (f : Vec n → ℝ)
    (hf : ∀ x : Vec n, f (fun j => if j = i then -x j else x j) = -f x) :
    (∫ x, f x * unif (stdBall n) x) = 0 := by
  let T : Vec n ≃ₗ[ℝ] Vec n := LinearEquiv.piCongrRight
    (fun j : Fin n => if j = i then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ)
  have he (x : Vec n) : T x = fun j => if j = i then -x j else x j := by
    funext j
    by_cases h : j = i <;> simp [T, h, LinearEquiv.neg_apply]
  have hs (x : Vec n) : sqNorm (T x) = sqNorm x := by
    rw [he]
    unfold sqNorm
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : j = i <;> simp [h]
  have h := ellipsoidLocal_invariant T hs f
  simp only [he, hf, neg_mul, integral_neg] at h
  linarith only [h]

private lemma ellipsoidLocal_coord (i : Fin n) :
    (∫ x : Vec n, x i ^ 2 * unif (stdBall n) x) = 1 := by
  have he (j : Fin n) : (∫ x : Vec n, x j ^ 2 * unif (stdBall n) x) =
      ∫ x : Vec n, x i ^ 2 * unif (stdBall n) x := by
    let e := Equiv.swap j i
    let T := LinearEquiv.funCongrLeft ℝ ℝ e
    have hs (x : Vec n) : sqNorm (T x) = sqNorm x :=
      Equiv.sum_comp e (fun l => x l ^ 2)
    have h := ellipsoidLocal_invariant T hs (fun x => x j ^ 2)
    have hj (x : Vec n) : T x j = x i := by
      change x (Equiv.swap j i j) = x i
      rw [Equiv.swap_apply_left]
    simpa only [hj] using h
  have hi (j : Fin n) (_ : j ∈ Finset.univ) :
      Integrable (fun x : Vec n => x j ^ 2 * unif (stdBall n) x) :=
    ellipsoidLocal_integrable (ellipsoidLocal_body n) (by fun_prop)
  have h := ellipsoidLocal_radial n
  simp only [sqNorm, Finset.sum_mul] at h
  rw [integral_finsetSum _ hi, Finset.sum_congr rfl (fun j _ => he j),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 by positivity)
  rw [h, mul_one]

private lemma ellipsoidLocal_coords (i j : Fin n) :
    (∫ x : Vec n, x i * x j * unif (stdBall n) x) =
      if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    simpa only [pow_two] using ellipsoidLocal_coord i
  · rw [if_neg h]
    apply ellipsoidLocal_reflect i (fun x => x i * x j)
    intro x
    simp [Ne.symm h]

private lemma ellipsoidLocal_linear (u : Vec n) :
    (∫ x : Vec n, (∑ i, u i * x i) * unif (stdBall n) x) = 0 := by
  have hz (i : Fin n) : (∫ x : Vec n, x i * unif (stdBall n) x) = 0 :=
    ellipsoidLocal_reflect i (fun x => x i) (by intro x; simp)
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun x : Vec n => u i * (x i * unif (stdBall n) x)) :=
    (ellipsoidLocal_integrable (ellipsoidLocal_body n) (continuous_apply i)).const_mul _
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ hi]
  simp only [integral_const_mul, hz, mul_zero, Finset.sum_const_zero]

private lemma ellipsoidLocal_bilinear (u v : Vec n) :
    (∫ x : Vec n, (∑ i, u i * x i) * (∑ j, v j * x j) * unif (stdBall n) x) =
      ∑ i, u i * v i := by
  have he (x : Vec n) :
      (∑ i, u i * x i) * (∑ j, v j * x j) * unif (stdBall n) x =
      ∑ i, ∑ j, (u i * v j) * (x i * x j * unif (stdBall n) x) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hi (i j : Fin n) : Integrable (fun x : Vec n =>
      (u i * v j) * (x i * x j * unif (stdBall n) x)) :=
    (ellipsoidLocal_integrable (ellipsoidLocal_body n)
      (show Continuous (fun x : Vec n => x i * x j) by fun_prop)).const_mul _
  simp_rw [he]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  simp [integral_const_mul, ellipsoidLocal_coords, mul_ite]

private lemma ellipsoidLocal_row (T : Vec n ≃ₗ[ℝ] Vec n) (x : Vec n) (i : Fin n) :
    T x i = ∑ j, LinearMap.toMatrix' (T : Vec n →ₗ[ℝ] Vec n) i j * x j := by
  let M := LinearMap.toMatrix' (T : Vec n →ₗ[ℝ] Vec n)
  have h : M.mulVecLin = (T : Vec n →ₗ[ℝ] Vec n) :=
    LinearMap.mulVecLin_toMatrix' (T : Vec n →ₗ[ℝ] Vec n)
  have he : M.mulVec x = T x := congrArg (fun L : Vec n →ₗ[ℝ] Vec n => L x) h
  exact congrFun he.symm i

private lemma ellipsoidLocal_mean' (T : Vec n ≃ₗ[ℝ] Vec n) (c : Vec n) :
    mean (unif ((fun x => T x + c) '' stdBall n)) = c := by
  funext i
  unfold mean
  rw [ellipsoidLocal_push (ellipsoidLocal_body n) T c (fun y => y i)]
  have hi := ellipsoidLocal_integrable (ellipsoidLocal_body n)
    (show Continuous (fun x => T x i) from
      (continuous_apply i).comp T.toContinuousLinearEquiv.continuous)
  have hm : (∫ x, T x i * unif (stdBall n) x) = 0 := by
    simp_rw [ellipsoidLocal_row]
    exact ellipsoidLocal_linear (LinearMap.toMatrix' (T : Vec n →ₗ[ℝ] Vec n) i)
  simp only [Pi.add_apply, add_mul]
  rw [integral_add hi ((unif_facts (ellipsoidLocal_body n)).2.2.1.const_mul _),
    integral_const_mul, (unif_facts (ellipsoidLocal_body n)).2.2.2, hm, mul_one, zero_add]

private lemma ellipsoidLocal_cov (T : Vec n ≃ₗ[ℝ] Vec n) (c : Vec n) :
    cov (unif ((fun x => T x + c) '' stdBall n)) =
      LinearMap.toMatrix' (T : Vec n →ₗ[ℝ] Vec n) *
        (LinearMap.toMatrix' (T : Vec n →ₗ[ℝ] Vec n)).transpose := by
  ext i j
  rw [cov, Matrix.of_apply, ellipsoidLocal_mean',
    ellipsoidLocal_push (ellipsoidLocal_body n) T c (fun y => (y i - c i) * (y j - c j))]
  simp only [Pi.add_apply, add_sub_cancel_right, ellipsoidLocal_row, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact ellipsoidLocal_bilinear (LinearMap.toMatrix' (T : Vec n →ₗ[ℝ] Vec n) i)
    (LinearMap.toMatrix' (T : Vec n →ₗ[ℝ] Vec n) j)

private lemma ellipsoidLocal_parameters {E : Set (Vec n)} (h : Ellipsoid E) :
    ConvexBody E ∧ (cov (unif E)).PosDef ∧ ∃ r : ℝ, 0 < r ∧
      volume.real E = r * volume.real (stdBall n) ∧
      (cov (unif E)).det = r ^ 2 := by
  obtain ⟨T, c, rfl⟩ := ellipsoidLocal_represent h
  let M := LinearMap.toMatrix' (T : Vec n →ₗ[ℝ] Vec n)
  have hd : 0 < |(T : Vec n →ₗ[ℝ] Vec n).det| :=
    abs_pos.mpr T.isUnit_det'.ne_zero
  have he : (M * M.transpose).det = |(T : Vec n →ₗ[ℝ] Vec n).det| ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq_abs, pow_two]
    unfold M
    rw [LinearMap.det_toMatrix']
  rw [ellipsoidLocal_cov]
  refine ⟨ellipsoidLocal_image_body (ellipsoidLocal_body n) T c, ?_,
    |(T : Vec n →ₗ[ℝ] Vec n).det|, hd, ellipsoidLocal_volume T c _, he⟩
  have hs : (M * M.transpose).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial M]
    exact Matrix.posSemidef_self_mul_conjTranspose M
  apply hs.posDef_iff_det_ne_zero.mpr
  rw [he]
  exact (pow_pos hd 2).ne'

end Body

/-! ### Quadratic forms -/

section Forms

open Matrix

variable {n : ℕ}

private lemma ellipsoidLocal_quad_dot (A : Mat n) (v : Vec n) :
    quad A v = v ⬝ᵥ (A *ᵥ v) := by
  simp only [quad, dotProduct, Matrix.mulVec_apply_eq_sum, Finset.mul_sum, mul_assoc]

private lemma ellipsoidLocal_sq_dot (v : Vec n) : sqNorm v = v ⬝ᵥ v := by
  simp only [sqNorm, dotProduct, pow_two]

private lemma ellipsoidLocal_quad_add (A B : Mat n) (v : Vec n) :
    quad (A + B) v = quad A v + quad B v := by
  simp only [ellipsoidLocal_quad_dot, Matrix.add_mulVec, dotProduct_add]

private lemma ellipsoidLocal_quad_sub (A B : Mat n) (v : Vec n) :
    quad (A - B) v = quad A v - quad B v := by
  simp only [ellipsoidLocal_quad_dot, Matrix.sub_mulVec, dotProduct_sub]

private lemma ellipsoidLocal_quad_smul (r : ℝ) (A : Mat n) (v : Vec n) :
    quad (r • A) v = r * quad A v := by
  simp only [ellipsoidLocal_quad_dot, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

private lemma ellipsoidLocal_quad_one (v : Vec n) : quad (1 : Mat n) v = sqNorm v := by
  rw [ellipsoidLocal_quad_dot, Matrix.one_mulVec, ellipsoidLocal_sq_dot]

private lemma ellipsoidLocal_quad_neg (A : Mat n) (v : Vec n) : quad A (-v) = quad A v := by
  simp only [quad, Pi.neg_apply, neg_mul, mul_neg, neg_neg]

private lemma ellipsoidLocal_dot_move (G : Mat n) (w x : Vec n) :
    (Gᵀ *ᵥ w) ⬝ᵥ x = w ⬝ᵥ (G *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

private lemma ellipsoidLocal_quad_conj (G X : Mat n) (w : Vec n) :
    quad X (Gᵀ *ᵥ w) = quad (G * X * Gᵀ) w := by
  rw [ellipsoidLocal_quad_dot, ellipsoidLocal_quad_dot, ellipsoidLocal_dot_move,
    Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma ellipsoidLocal_cs (v w : Vec n) : (v ⬝ᵥ w) ^ 2 ≤ sqNorm v * sqNorm w :=
  Finset.sum_mul_sq_le_sq_mul_sq Finset.univ v w

private lemma ellipsoidLocal_mulVec_sq (D : Mat n) (w : Vec n) :
    sqNorm (D *ᵥ w) ≤ frobSq D * sqNorm w := by
  unfold frobSq
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => ellipsoidLocal_cs (D i) w

private lemma ellipsoidLocal_quad_sq (D : Mat n) (w : Vec n) :
    quad D w ^ 2 ≤ sqNorm w * sqNorm (D *ᵥ w) := by
  rw [ellipsoidLocal_quad_dot]
  exact ellipsoidLocal_cs _ _

private lemma ellipsoidLocal_quad_frob (D : Mat n) (w : Vec n) :
    quad D w ^ 2 ≤ frobSq D * sqNorm w ^ 2 := by
  refine (ellipsoidLocal_quad_sq D w).trans ?_
  have h := mul_le_mul_of_nonneg_left (ellipsoidLocal_mulVec_sq D w) (sqNorm_nonneg w)
  linarith only [h, show sqNorm w * (frobSq D * sqNorm w) = frobSq D * sqNorm w ^ 2 by ring]

private lemma ellipsoidLocal_sq_mulVec {D : Mat n} (hD : Dᵀ = D) (w : Vec n) :
    sqNorm (D *ᵥ w) = quad (D * D) w := by
  have h := ellipsoidLocal_quad_conj D 1 w
  rw [Matrix.mul_one, hD, ellipsoidLocal_quad_one] at h
  exact h

private lemma ellipsoidLocal_frob_nonneg (D : Mat n) : 0 ≤ frobSq D :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma ellipsoidLocal_frob_trace {A : Mat n} (hA : Aᵀ = A) :
    frobSq A = (A * A).trace := by
  simp only [frobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : A j i = A i j := congrFun (congrFun hA i) j
  rw [hij, pow_two]

private lemma ellipsoidLocal_trace_cfc {A : Mat n} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, f (hA.eigenvalues i) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.trace_diagonal]
  <;> rfl

private lemma ellipsoidLocal_symm {A : Mat n} (hA : A.IsHermitian) : Aᵀ = A := hA.isSymm.eq

private lemma ellipsoidLocal_herm {A : Mat n} (hA : Aᵀ = A) : A.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hA]

private lemma ellipsoidLocal_frob_eigen {A : Mat n} (hA : A.IsHermitian) :
    frobSq A = ∑ i, hA.eigenvalues i ^ 2 := by
  rw [ellipsoidLocal_frob_trace (ellipsoidLocal_symm hA), ← pow_two,
    ← cfc_pow_id (R := ℝ) A 2 hA.isSelfAdjoint, ellipsoidLocal_trace_cfc hA]

private lemma ellipsoidLocal_frob_psd {A : Mat n} (hA : A.PosSemidef) :
    0 ≤ A.trace ∧ frobSq A ≤ A.trace ^ 2 := by
  refine ⟨hA.trace_nonneg, ?_⟩
  rw [ellipsoidLocal_frob_eigen hA.isHermitian, hA.isHermitian.trace_eq_sum_eigenvalues]
  change (∑ i, hA.isHermitian.eigenvalues i ^ 2) ≤ (∑ i, hA.isHermitian.eigenvalues i) ^ 2
  exact Finset.sum_sq_le_sq_sum_of_nonneg
    (f := hA.isHermitian.eigenvalues) fun i _ => hA.eigenvalues_nonneg i

private lemma ellipsoidLocal_psd {A : Mat n} (hA : Aᵀ = A) (h : ∀ v, 0 ≤ quad A v) :
    A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (ellipsoidLocal_herm hA) fun v => ?_
  rw [star_trivial, ← ellipsoidLocal_quad_dot]
  exact h v

/-! ### The logarithm of the determinant near the identity -/

private lemma ellipsoidLocal_log {x : ℝ} (h1 : 9 / 10 ≤ x) (h2 : x ≤ 11 / 10) :
    Real.log x ≤ x - 1 - 1 / 3 * (x - 1) ^ 2 := by
  obtain ⟨t, ht⟩ : ∃ t, t = |1 - x| := ⟨_, rfl⟩
  have ht0 : 0 ≤ t := ht ▸ abs_nonneg _
  have ht1 : t ≤ 1 / 10 := by
    rw [ht, abs_le]
    constructor <;> linarith
  have ht2 : t ^ 2 = (x - 1) ^ 2 := by
    rw [ht, sq_abs]
    ring
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 - x) (by rw [← ht]; linarith) 2
  rw [← ht, show 1 - (1 - x) = x by ring] at h
  have h3 := (abs_le.mp h).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h3
  norm_num at h3
  have h4 : t ^ 3 / (1 - t) ≤ 1 / 6 * t ^ 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [mul_nonneg (sq_nonneg t) (show 0 ≤ 1 / 10 - t by linarith), sq_nonneg t]
  have h5 : (1 - x) ^ 2 = (x - 1) ^ 2 := by ring
  rw [h5] at h3
  rw [ht2] at h4
  linarith only [h3, h4]

private lemma ellipsoidLocal_eigen_range {A : Mat n} (hA : A.IsHermitian) {p q : ℝ}
    (h : ∀ w, p * sqNorm w ≤ quad A w ∧ quad A w ≤ q * sqNorm w) (i : Fin n) :
    p ≤ hA.eigenvalues i ∧ hA.eigenvalues i ≤ q := by
  obtain ⟨v, hv⟩ : ∃ v : Vec n, v = ⇑(hA.eigenvectorBasis i) := ⟨_, rfl⟩
  have hn : sqNorm v = 1 := by
    have h1 := EuclideanSpace.real_norm_sq_eq (hA.eigenvectorBasis i)
    rw [hA.eigenvectorBasis.orthonormal.1 i, one_pow] at h1
    rw [hv]
    exact h1.symm
  have he : quad A v = hA.eigenvalues i := by
    have h1 := hA.mulVec_eigenvectorBasis i
    rw [← hv] at h1
    rw [ellipsoidLocal_quad_dot, h1, dotProduct_smul, ← ellipsoidLocal_sq_dot, hn, smul_eq_mul,
      mul_one]
  have h2 := h v
  rw [he, hn, mul_one, mul_one] at h2
  exact h2

private lemma ellipsoidLocal_logdet {A : Mat n} (hA : A.PosDef)
    (h : ∀ w, 9 / 10 * sqNorm w ≤ quad A w ∧ quad A w ≤ 11 / 10 * sqNorm w) :
    Real.log A.det ≤ A.trace - n - 1 / 3 * frobSq (A - 1) := by
  have hs := ellipsoidLocal_symm hA.isHermitian
  have hf : frobSq (A - 1) = frobSq A - 2 * A.trace + n := by
    have h1 : (A - 1)ᵀ = A - 1 := by rw [Matrix.transpose_sub, hs, Matrix.transpose_one]
    have h2 : (A - 1) * (A - 1) = A * A - A - A + 1 := by noncomm_ring
    rw [ellipsoidLocal_frob_trace h1, h2, ellipsoidLocal_frob_trace hs]
    simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin]
    ring
  have ht : A.trace = ∑ i, hA.isHermitian.eigenvalues i :=
    hA.isHermitian.trace_eq_sum_eigenvalues
  have hd : A.det = ∏ i, hA.isHermitian.eigenvalues i :=
    hA.isHermitian.det_eq_prod_eigenvalues
  rw [hf, ht, hd, ellipsoidLocal_frob_eigen hA.isHermitian,
    Real.log_prod (fun i _ => (hA.eigenvalues_pos i).ne')]
  have h3 : (∑ i, Real.log (hA.isHermitian.eigenvalues i)) ≤
      ∑ i, (hA.isHermitian.eigenvalues i - 1 - 1 / 3 * (hA.isHermitian.eigenvalues i - 1) ^ 2) :=
    Finset.sum_le_sum fun i _ => by
      have hr := ellipsoidLocal_eigen_range hA.isHermitian h i
      exact ellipsoidLocal_log hr.1 hr.2
  have h4 : (∑ i, (hA.isHermitian.eigenvalues i - 1 -
      1 / 3 * (hA.isHermitian.eigenvalues i - 1) ^ 2)) =
      ∑ i, (5 / 3 * hA.isHermitian.eigenvalues i -
        1 / 3 * hA.isHermitian.eigenvalues i ^ 2 - 4 / 3) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [h4, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  linarith only [h3]

/-! ### White coordinates -/

private lemma ellipsoidLocal_householder {x y : Vec n} (h : x ⬝ᵥ x = y ⬝ᵥ y) :
    ∃ Q : Mat n, Qᵀ * Q = 1 ∧ Q *ᵥ x = y := by
  by_cases hxy : x = y
  · exact ⟨1, by simp, by rw [Matrix.one_mulVec, hxy]⟩
  obtain ⟨u, hu⟩ : ∃ u, u = x - y := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = u ⬝ᵥ u := ⟨_, rfl⟩
  have hs0 : s ≠ 0 := by
    rw [hs, Ne, dotProduct_self_eq_zero, hu, sub_eq_zero]
    exact hxy
  have hux : 2 * (u ⬝ᵥ x) = s := by
    rw [hs, hu]
    simp only [sub_dotProduct, dotProduct_sub]
    rw [dotProduct_comm x y, ← h]
    ring
  have hV : vecMulVec u u * vecMulVec u u = s • vecMulVec u u := by
    ext i j
    simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, hs, dotProduct,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  refine ⟨1 - (2 / s) • vecMulVec u u, ?_, ?_⟩
  · have ht : (1 - (2 / s) • vecMulVec u u)ᵀ = 1 - (2 / s) • vecMulVec u u := by
      rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_vecMulVec,
        Matrix.transpose_one]
    obtain ⟨W, hW⟩ : ∃ W, W = (2 / s) • vecMulVec u u := ⟨_, rfl⟩
    have hWW : W * W = W + W := by
      rw [hW, Matrix.smul_mul, Matrix.mul_smul, hV, smul_smul, smul_smul, ← add_smul]
      congr 1
      rw [mul_assoc, div_mul_cancel₀ _ hs0]
      ring
    rw [ht, ← hW]
    calc (1 - W) * (1 - W) = 1 - W - W + W * W := by noncomm_ring
      _ = 1 := by
        rw [hWW]
        abel
  · have hm : vecMulVec u u *ᵥ x = (u ⬝ᵥ x) • u := by
      ext i
      simp only [Matrix.mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, hm, smul_smul,
      show 2 / s * (u ⬝ᵥ x) = 1 by rw [div_mul_eq_mul_div, hux, div_self hs0], one_smul, hu]
    abel

private lemma ellipsoidLocal_flat_vec (x : Vec n) :
    ∃ (Q : Mat n) (t : ℝ), Qᵀ * Q = 1 ∧ ∀ i, (Q *ᵥ x) i = t := by
  obtain ⟨t, ht⟩ : ∃ t, t = Real.sqrt (sqNorm x / n) := ⟨_, rfl⟩
  have h : x ⬝ᵥ x = (fun _ : Fin n => t) ⬝ᵥ (fun _ => t) := by
    simp only [dotProduct, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      simp
    · have h1 : (0 : ℝ) < n := Nat.cast_pos.mpr h0
      rw [ht, Real.mul_self_sqrt (div_nonneg (sqNorm_nonneg x) h1.le), mul_div_cancel₀ _ h1.ne']
      simp only [sqNorm, pow_two]
  obtain ⟨Q, hQ, hx⟩ := ellipsoidLocal_householder h
  exact ⟨Q, t, hQ, fun i => congrFun hx i⟩

/-- White coordinates in which a given vector has equal entries. -/
private lemma ellipsoidLocal_white {O : Mat n} (hO : O.PosDef) (x : Vec n) :
    ∃ (G : Mat n) (t : ℝ), G * O * Gᵀ = 1 ∧ O⁻¹ = Gᵀ * G ∧ Gᵀ * (G * O) = 1 ∧
      ∀ i, (G *ᵥ x) i = t := by
  obtain ⟨L, h1, h2⟩ := exists_whitening hO
  obtain ⟨M, hM⟩ : ∃ M : Mat n, M = LogConcaveEntropy278.Affine.mat L := ⟨_, rfl⟩
  rw [← hM] at h1 h2
  obtain ⟨Q, t, hQ, ht⟩ := ellipsoidLocal_flat_vec (M *ᵥ x)
  have hQ' : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have h3 : O⁻¹ = (Q * M)ᵀ * (Q * M) := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Qᵀ, hQ, Matrix.one_mul, h2]
  refine ⟨Q * M, t, ?_, h3, ?_, fun i => ?_⟩
  · calc Q * M * O * (Q * M)ᵀ = Q * (M * O * Mᵀ) * Qᵀ := by
          rw [Matrix.transpose_mul]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.mul_one, hQ']
  · rw [← Matrix.mul_assoc, ← h3]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hO.det_pos.ne')
  · rw [← Matrix.mulVec_mulVec]
    exact ht i

/-! ### The estimate in white coordinates -/

private lemma ellipsoidLocal_scalar {p q u s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hs : 0 ≤ s) (h : s + (p + q) / 2 ≤ u) (h1 : 9 / 10 * u ^ 2 ≤ p ^ 2)
    (h2 : 9 / 10 * u ^ 2 ≤ q ^ 2) :
    u ^ 2 * ((p ^ 2 + q ^ 2) / 2) ≤ u ^ 2 * (u ^ 2 - s * u) + 5 / 72 * (p ^ 2 - q ^ 2) ^ 2 := by
  have h3 : ((p + q) / 2) ^ 2 ≤ u ^ 2 - s * u := by
    have h4 : (p + q) / 2 ≤ u - s := by linarith
    have h5 : 0 ≤ (p + q) / 2 := by positivity
    nlinarith only [h4, h5, hs]
  have h6 : 9 / 10 * u ^ 2 ≤ p * q := by
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hp hq) |>.2
    calc (9 / 10 * u ^ 2) ^ 2 = (9 / 10 * u ^ 2) * (9 / 10 * u ^ 2) := by ring
      _ ≤ p ^ 2 * q ^ 2 := mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = (p * q) ^ 2 := by ring
  have h7 : 18 / 5 * u ^ 2 ≤ (p + q) ^ 2 := by nlinarith only [h1, h2, h6]
  have h8 := mul_le_mul_of_nonneg_left h7 (sq_nonneg (p - q))
  have h9 := mul_le_mul_of_nonneg_left h3 (sq_nonneg u)
  nlinarith only [h8, h9]

private lemma ellipsoidLocal_single (A : Mat n) (j : Fin n) :
    quad A (Pi.single j 1) = A j j := by
  rw [ellipsoidLocal_quad_dot, single_one_dotProduct, Matrix.mulVec_single_one]
  rfl

private lemma ellipsoidLocal_number {γ d f p x t s : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s)
    (h1 : 2 * s + 1 / 36 * d ≤ 4 * γ) (h2 : t ≤ 2 * γ + 5 / 72 * d) (ht : 0 ≤ t)
    (hx : x ≤ d ^ 2) (hp : p ≤ t ^ 2) (hf : f ≤ 2 * (5 / 36) ^ 2 * x + 8 * p) :
    0 ≤ γ ∧ s ≤ 2 * γ ∧ d ≤ 144 * γ ∧ f ≤ (45 * γ) ^ 2 := by
  have hγ : 0 ≤ γ := by linarith
  have h3 : d ≤ 144 * γ := by linarith
  have h4 : t ≤ 12 * γ := by linarith
  have h5 : d ^ 2 ≤ (144 * γ) ^ 2 := pow_le_pow_left₀ hd h3 2
  have h6 : t ^ 2 ≤ (12 * γ) ^ 2 := pow_le_pow_left₀ ht h4 2
  exact ⟨hγ, by linarith, h3, by nlinarith only [h5, h6, hx, hp, hf, sq_nonneg γ]⟩

/-- The bounds of a chord in coordinates in which the middle covariance is the identity. -/
private lemma ellipsoidLocal_core {A B : Mat n} {ε : Vec n} {e γ : ℝ} (hA : A.PosDef)
    (hB : B.PosDef) (he : ∀ j, |ε j| = e)
    (H : ∀ w, |w ⬝ᵥ ε| + (Real.sqrt (quad A w) + Real.sqrt (quad B w)) / 2 ≤
      Real.sqrt (sqNorm w))
    (nA : ∀ w, 9 / 10 * sqNorm w ≤ quad A w ∧ quad A w ≤ 11 / 10 * sqNorm w)
    (nB : ∀ w, 9 / 10 * sqNorm w ≤ quad B w ∧ quad B w ≤ 11 / 10 * sqNorm w)
    (hγ : 4 * γ = -(Real.log A.det + Real.log B.det)) :
    0 ≤ γ ∧ n * e ≤ 2 * γ ∧ frobSq (A - B) ≤ 144 * γ ∧
      frobSq (A + B - (2 : ℝ) • (1 : Mat n)) ≤ (45 * γ) ^ 2 := by
  have sA := ellipsoidLocal_symm hA.isHermitian
  have sB := ellipsoidLocal_symm hB.isHermitian
  obtain ⟨D, hD⟩ : ∃ D, D = A - B := ⟨_, rfl⟩
  have sD : Dᵀ = D := by rw [hD, Matrix.transpose_sub, sA, sB]
  have point (w : Vec n) : sqNorm w * ((quad A w + quad B w) / 2) ≤
      sqNorm w * (sqNorm w - |w ⬝ᵥ ε| * Real.sqrt (sqNorm w)) + 5 / 72 * quad D w ^ 2 := by
    have hw := sqNorm_nonneg w
    have ha : 0 ≤ quad A w := le_trans (by positivity) (nA w).1
    have hb : 0 ≤ quad B w := le_trans (by positivity) (nB w).1
    have h := ellipsoidLocal_scalar (Real.sqrt_nonneg (quad A w)) (Real.sqrt_nonneg (quad B w))
      (abs_nonneg (w ⬝ᵥ ε)) (H w)
      (by rw [Real.sq_sqrt hw, Real.sq_sqrt ha]; exact (nA w).1)
      (by rw [Real.sq_sqrt hw, Real.sq_sqrt hb]; exact (nB w).1)
    rw [Real.sq_sqrt hw, Real.sq_sqrt ha, Real.sq_sqrt hb] at h
    rw [hD, ellipsoidLocal_quad_sub]
    exact h
  -- the trace, in the standard basis
  have hdiag (j : Fin n) : (A j j + B j j) / 2 ≤ 1 - e + 5 / 72 * D j j ^ 2 := by
    have h := point (Pi.single j 1)
    have h1 : sqNorm (Pi.single j 1 : Vec n) = 1 := by
      rw [← ellipsoidLocal_quad_one, ellipsoidLocal_single, Matrix.one_apply_eq]
    rw [h1, single_one_dotProduct, he, Real.sqrt_one, ellipsoidLocal_single,
      ellipsoidLocal_single, ellipsoidLocal_single] at h
    linarith only [h]
  have hdd : (∑ j, D j j ^ 2) ≤ frobSq D :=
    Finset.sum_le_sum fun j _ =>
      Finset.single_le_sum (f := fun l => D j l ^ 2) (fun l _ => sq_nonneg _) (Finset.mem_univ j)
  have htr : (A.trace + B.trace) / 2 ≤ n - n * e + 5 / 72 * frobSq D := by
    have h : (∑ j, (A j j + B j j) / 2) ≤ ∑ j, (1 - e + 5 / 72 * D j j ^ 2) :=
      Finset.sum_le_sum fun j _ => hdiag j
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    change (A.trace + B.trace) / 2 ≤ _ at h
    linarith only [h, hdd]
  have hpar : frobSq D ≤ 2 * (frobSq (A - 1) + frobSq (B - 1)) := by
    rw [hD]
    simp only [frobSq, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [Matrix.sub_apply]
    nlinarith only [sq_nonneg (A i j - (1 : Mat n) i j + (B i j - (1 : Mat n) i j))]
  have la := ellipsoidLocal_logdet hA nA
  have lb := ellipsoidLocal_logdet hB nB
  have hne : 0 ≤ n * e := by
    have h : (∑ j, |ε j|) = n * e := by
      simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← h]
    exact Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- the positive matrix
  obtain ⟨P, hP⟩ : ∃ P : Mat n, P = 1 + (5 / 72 : ℝ) • (D * D) - (1 / 2 : ℝ) • (A + B) :=
    ⟨_, rfl⟩
  have sX : (D * D)ᵀ = D * D := by rw [Matrix.transpose_mul, sD]
  have pX : (D * D).PosSemidef := ellipsoidLocal_psd sX fun v => by
    rw [← ellipsoidLocal_sq_mulVec sD]
    exact sqNorm_nonneg _
  have pP : P.PosSemidef := by
    refine ellipsoidLocal_psd ?_ fun v => ?_
    · rw [hP, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul,
        Matrix.transpose_smul, Matrix.transpose_add, sA, sB, sX, Matrix.transpose_one]
    · rw [hP, ellipsoidLocal_quad_sub, ellipsoidLocal_quad_add, ellipsoidLocal_quad_smul,
        ellipsoidLocal_quad_smul, ellipsoidLocal_quad_add, ellipsoidLocal_quad_one,
        ← ellipsoidLocal_sq_mulVec sD]
      have hv := sqNorm_nonneg v
      have hDv := sqNorm_nonneg (D *ᵥ v)
      rcases hv.eq_or_lt with h0 | h0
      · have ha := (nA v).2
        have hb := (nB v).2
        rw [← h0] at ha hb
        rw [← h0]
        linarith only [ha, hb, hDv]
      · have h := point v
        have h1 := ellipsoidLocal_quad_sq D v
        have h2 : 0 ≤ sqNorm v * (|v ⬝ᵥ ε| * Real.sqrt (sqNorm v)) := by positivity
        have h3 : sqNorm v * ((quad A v + quad B v) / 2) ≤
            sqNorm v * (sqNorm v + 5 / 72 * sqNorm (D *ᵥ v)) := by
          linarith only [h, h1, h2,
            show sqNorm v * (sqNorm v - |v ⬝ᵥ ε| * Real.sqrt (sqNorm v)) =
              sqNorm v * sqNorm v - sqNorm v * (|v ⬝ᵥ ε| * Real.sqrt (sqNorm v)) by ring,
            show sqNorm v * (sqNorm v + 5 / 72 * sqNorm (D *ᵥ v)) =
              sqNorm v * sqNorm v + 5 / 72 * (sqNorm v * sqNorm (D *ᵥ v)) by ring]
        have h4 := le_of_mul_le_mul_left h3 h0
        linarith only [h4]
  have tP : P.trace = n + 5 / 72 * frobSq D - (A.trace + B.trace) / 2 := by
    rw [hP, ellipsoidLocal_frob_trace sD]
    simp only [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul]
    ring
  have tX : (D * D).trace = frobSq D := (ellipsoidLocal_frob_trace sD).symm
  have hfin : frobSq (A + B - (2 : ℝ) • (1 : Mat n)) ≤
      2 * (5 / 36) ^ 2 * frobSq (D * D) + 8 * frobSq P := by
    have h : A + B - (2 : ℝ) • (1 : Mat n) = (5 / 36 : ℝ) • (D * D) - (2 : ℝ) • P := by
      rw [hP]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [h]
    simp only [frobSq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    nlinarith only [sq_nonneg (5 / 36 * (D * D) i j + 2 * P i j)]
  have fX := (ellipsoidLocal_frob_psd pX).2
  rw [tX] at fX
  have fP := ellipsoidLocal_frob_psd pP
  rw [← hD]
  refine ellipsoidLocal_number (ellipsoidLocal_frob_nonneg D) hne ?_ ?_ fP.1 fX fP.2 hfin
  · linarith only [hγ, la, lb, htr, hpar]
  · have h0 := ellipsoidLocal_frob_nonneg D
    linarith only [tP, hγ, la, lb, hpar, h0]

/-! ### The estimate for three covariances -/

private lemma ellipsoidLocal_white_frob {G O X : Mat n} (h : O⁻¹ = Gᵀ * G) (hX : Xᵀ = X) :
    (O⁻¹ * X * O⁻¹ * X).trace = frobSq (G * X * Gᵀ) := by
  have hs : (G * X * Gᵀ)ᵀ = G * X * Gᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hX,
      Matrix.mul_assoc]
  rw [ellipsoidLocal_frob_trace hs, h]
  calc (Gᵀ * G * X * (Gᵀ * G) * X).trace = (Gᵀ * (G * X * Gᵀ * (G * X))).trace := by
        simp only [Matrix.mul_assoc]
    _ = (G * X * Gᵀ * (G * X) * Gᵀ).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

private lemma ellipsoidLocal_white_posDef {G O C : Mat n} (h : Gᵀ * (G * O) = 1)
    (hC : C.PosDef) : (G * C * Gᵀ).PosDef := by
  have hu : IsUnit Gᵀ := IsUnit.of_mul_eq_one _ h
  have h1 := hC.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hu)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] at h1

private lemma ellipsoidLocal_white_det {G O C : Mat n} (h : G * O * Gᵀ = 1)
    (hO : O.PosDef) (hC : C.PosDef) :
    Real.log (G * C * Gᵀ).det = Real.log C.det - Real.log O.det := by
  have h1 := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
  have h2 : (G * C * Gᵀ).det = C.det / O.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, eq_div_iff hO.det_pos.ne']
    calc G.det * C.det * G.det * O.det = C.det * (G.det * O.det * G.det) := by ring
      _ = C.det := by rw [h1, mul_one]
  rw [h2, Real.log_div hC.det_pos.ne' hO.det_pos.ne']

private lemma ellipsoidLocal_half {A B : Mat n} {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1 / 2000)
    (hd : frobSq (A - B) ≤ 144 * γ)
    (hm : frobSq (A + B - (2 : ℝ) • (1 : Mat n)) ≤ (45 * γ) ^ 2) :
    frobSq (A - 1) ≤ 73 * γ ∧ frobSq (B - 1) ≤ 73 * γ := by
  have h2 : (45 * γ) ^ 2 ≤ 2 * γ := by nlinarith only [h0, h1]
  have h3 : frobSq (A - 1) ≤ 1 / 2 * frobSq (A - B) +
      1 / 2 * frobSq (A + B - (2 : ℝ) • (1 : Mat n)) := by
    simp only [frobSq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    nlinarith only [sq_nonneg (A i j - B i j - (A i j + B i j - 2 * (1 : Mat n) i j))]
  have h4 : frobSq (B - 1) ≤ 1 / 2 * frobSq (A - B) +
      1 / 2 * frobSq (A + B - (2 : ℝ) • (1 : Mat n)) := by
    simp only [frobSq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    nlinarith only [sq_nonneg (A i j - B i j + (A i j + B i j - 2 * (1 : Mat n) i j))]
  constructor <;> linarith

private lemma ellipsoidLocal_mean {G O : Mat n} (hO : O.PosDef) (h : Gᵀ * (G * O) = 1)
    {R : ℝ} (hR : ∀ v, quad O v ≤ R * sqNorm v) (x : Vec n) :
    sqNorm x ≤ R * sqNorm (G *ᵥ x) := by
  have sO := ellipsoidLocal_symm hO.isHermitian
  have h1 : x ⬝ᵥ x = (G *ᵥ (O *ᵥ x)) ⬝ᵥ (G *ᵥ x) := by
    rw [← ellipsoidLocal_dot_move, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, h, Matrix.one_mulVec]
  have h2 : sqNorm (G *ᵥ (O *ᵥ x)) = quad O x := by
    rw [ellipsoidLocal_sq_dot, ← ellipsoidLocal_dot_move, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, h, Matrix.one_mulVec, ellipsoidLocal_quad_dot]
  have h3 := ellipsoidLocal_cs (G *ᵥ (O *ᵥ x)) (G *ᵥ x)
  rw [← h1, h2, ← ellipsoidLocal_sq_dot] at h3
  have h4 := mul_le_mul_of_nonneg_right (hR x) (sqNorm_nonneg (G *ᵥ x))
  rcases (sqNorm_nonneg x).eq_or_lt with h0 | h0
  · have hz : x = 0 := by
      rw [ellipsoidLocal_sq_dot] at h0
      exact dotProduct_self_eq_zero.mp h0.symm
    rw [hz, Matrix.mulVec_zero]
    simp [sqNorm]
  · refine le_of_mul_le_mul_left (?_ : sqNorm x * sqNorm x ≤ sqNorm x * _) h0
    linarith only [h3, h4, show sqNorm x * (R * sqNorm (G *ᵥ x)) =
      R * sqNorm x * sqNorm (G *ᵥ x) by ring]

private lemma ellipsoidLocal_dim (n : ℕ) {e γ : ℝ} (h0 : 0 ≤ n * e) (h : n * e ≤ 2 * γ) :
    (n : ℝ) * ((n + 2) * e ^ 2) ≤ 12 * γ ^ 2 := by
  have h1 : (n : ℝ) * ((n + 2) * e ^ 2) ≤ 3 * (n * e) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with h2 | h2
    · subst h2
      simp
    · have h3 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr h2
      have h4 : 0 ≤ (n : ℝ) * e ^ 2 * (n - 1) := by
        have : (0 : ℝ) ≤ n - 1 := by linarith
        positivity
      nlinarith only [h4]
  have h5 : (n * e) ^ 2 ≤ (2 * γ) ^ 2 := pow_le_pow_left₀ h0 h 2
  linarith only [h1, h5, show (2 * γ) ^ 2 = 4 * γ ^ 2 by ring]

private lemma ellipsoidLocal_three {Ca Cb O : Mat n} (ha : Ca.PosDef) (hb : Cb.PosDef)
    (hO : O.PosDef) {x : Vec n} {γ : ℝ}
    (hγ : 4 * γ = 2 * Real.log O.det - Real.log Ca.det - Real.log Cb.det)
    (hγ1 : γ ≤ 1 / 2000)
    (H : ∀ v, |v ⬝ᵥ x| + Real.sqrt ((n : ℝ) + 2) *
      ((Real.sqrt (quad Ca v) + Real.sqrt (quad Cb v)) / 2) ≤
        Real.sqrt ((n : ℝ) + 2) * Real.sqrt (quad O v))
    (na : ∀ v, 9 / 10 * quad O v ≤ quad Ca v ∧ quad Ca v ≤ 11 / 10 * quad O v)
    (nb : ∀ v, 9 / 10 * quad O v ≤ quad Cb v ∧ quad Cb v ≤ 11 / 10 * quad O v) :
    0 ≤ γ ∧ (O⁻¹ * (Ca + Cb - (2 : ℝ) • O) * O⁻¹ * (Ca + Cb - (2 : ℝ) • O)).trace ≤
        (45 * γ) ^ 2 ∧
      (O⁻¹ * (Ca - O) * O⁻¹ * (Ca - O)).trace ≤ 73 * γ ∧
      (O⁻¹ * (Cb - O) * O⁻¹ * (Cb - O)).trace ≤ 73 * γ ∧
      ∀ R : ℝ, (∀ v, quad O v ≤ R * sqNorm v) → 0 ≤ R → sqNorm x ≤ R * (12 * γ ^ 2) := by
  obtain ⟨G, t, h1, h2, h3, h4⟩ := ellipsoidLocal_white hO x
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Real.sqrt ((n : ℝ) + 2) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ2 : ρ ^ 2 = (n : ℝ) + 2 := by rw [hρ]; exact Real.sq_sqrt (by positivity)
  rw [← hρ] at H
  have qO (w : Vec n) : quad O (Gᵀ *ᵥ w) = sqNorm w := by
    rw [ellipsoidLocal_quad_conj, h1, ellipsoidLocal_quad_one]
  have sa := ellipsoidLocal_symm ha.isHermitian
  have sb := ellipsoidLocal_symm hb.isHermitian
  have sO := ellipsoidLocal_symm hO.isHermitian
  obtain ⟨k0, k1, k2, k3⟩ := ellipsoidLocal_core (A := G * Ca * Gᵀ) (B := G * Cb * Gᵀ)
    (ε := ρ⁻¹ • (G *ᵥ x)) (e := ρ⁻¹ * |t|) (γ := γ)
    (ellipsoidLocal_white_posDef h3 ha) (ellipsoidLocal_white_posDef h3 hb)
    (fun j => by
      rw [Pi.smul_apply, h4, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hρ0)])
    (fun w => by
      have h := H (Gᵀ *ᵥ w)
      rw [qO, ellipsoidLocal_quad_conj, ellipsoidLocal_quad_conj, ellipsoidLocal_dot_move,
        ← mul_le_mul_iff_right₀ (inv_pos.mpr hρ0), mul_add, inv_mul_cancel_left₀ hρ0.ne',
        inv_mul_cancel_left₀ hρ0.ne'] at h
      rw [dotProduct_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hρ0)]
      exact h)
    (fun w => by
      have h := na (Gᵀ *ᵥ w)
      rwa [qO, ellipsoidLocal_quad_conj] at h)
    (fun w => by
      have h := nb (Gᵀ *ᵥ w)
      rwa [qO, ellipsoidLocal_quad_conj] at h)
    (by
      rw [ellipsoidLocal_white_det h1 hO ha, ellipsoidLocal_white_det h1 hO hb, hγ]
      ring)
  obtain ⟨k4, k5⟩ := ellipsoidLocal_half k0 hγ1 k2 k3
  have ea : G * (Ca - O) * Gᵀ = G * Ca * Gᵀ - 1 := by rw [Matrix.mul_sub, Matrix.sub_mul, h1]
  have eb : G * (Cb - O) * Gᵀ = G * Cb * Gᵀ - 1 := by rw [Matrix.mul_sub, Matrix.sub_mul, h1]
  have em : G * (Ca + Cb - (2 : ℝ) • O) * Gᵀ =
      G * Ca * Gᵀ + G * Cb * Gᵀ - (2 : ℝ) • (1 : Mat n) := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
      Matrix.smul_mul, h1]
  refine ⟨k0, ?_, ?_, ?_, fun R hR hR0 => ?_⟩
  · rw [ellipsoidLocal_white_frob h2 (by
      rw [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_smul, sa, sb, sO]), em]
    exact k3
  · rw [ellipsoidLocal_white_frob h2 (by rw [Matrix.transpose_sub, sa, sO]), ea]
    exact k4
  · rw [ellipsoidLocal_white_frob h2 (by rw [Matrix.transpose_sub, sb, sO]), eb]
    exact k5
  · refine (ellipsoidLocal_mean hO h3 hR x).trans (mul_le_mul_of_nonneg_left ?_ hR0)
    have h5 : sqNorm (G *ᵥ x) = n * ((n + 2) * (ρ⁻¹ * |t|) ^ 2) := by
      simp only [sqNorm, h4, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [mul_pow, sq_abs, ← hρ2, ← mul_assoc (ρ ^ 2), ← mul_pow, mul_inv_cancel₀ hρ0.ne',
        one_pow, one_mul]
    rw [h5]
    exact ellipsoidLocal_dim n (by positivity) k1

end Forms

/-! ### Support functions -/

section Support

open Matrix

variable {n : ℕ}

private lemma ellipsoidLocal_apply (T : Vec n ≃ₗ[ℝ] Vec n) (x : Vec n) :
    T x = LinearMap.toMatrix' (T : Vec n →ₗ[ℝ] Vec n) *ᵥ x := by
  funext i
  exact ellipsoidLocal_row T x i

private lemma ellipsoidLocal_support {E : Set (Vec n)} (h : Ellipsoid E) (v : Vec n) :
    (∃ y ∈ E, v ⬝ᵥ y = v ⬝ᵥ mean (unif E) +
      Real.sqrt ((n : ℝ) + 2) * Real.sqrt (quad (cov (unif E)) v)) ∧
    ∀ y ∈ E, v ⬝ᵥ y ≤ v ⬝ᵥ mean (unif E) +
      Real.sqrt ((n : ℝ) + 2) * Real.sqrt (quad (cov (unif E)) v) := by
  obtain ⟨T, c, rfl⟩ := ellipsoidLocal_represent h
  rw [ellipsoidLocal_mean', ellipsoidLocal_cov]
  obtain ⟨M, hM⟩ : ∃ M : Mat n, M = LinearMap.toMatrix' (T : Vec n →ₗ[ℝ] Vec n) := ⟨_, rfl⟩
  have hT (x : Vec n) : T x = M *ᵥ x := by rw [hM]; exact ellipsoidLocal_apply T x
  rw [← hM]
  have hq : quad (M * Mᵀ) v = sqNorm (Mᵀ *ᵥ v) := by
    rw [← ellipsoidLocal_quad_one (Mᵀ *ᵥ v), ellipsoidLocal_quad_conj, Matrix.mul_one]
  have hd (x : Vec n) : v ⬝ᵥ (T x + c) = v ⬝ᵥ c + (Mᵀ *ᵥ v) ⬝ᵥ x := by
    rw [dotProduct_add, hT, ellipsoidLocal_dot_move, add_comm]
  rw [hq]
  obtain ⟨u, hu⟩ : ∃ u, u = Mᵀ *ᵥ v := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = Real.sqrt ((n : ℝ) + 2) := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hρ2 : ρ ^ 2 = (n : ℝ) + 2 := by rw [hρ]; exact Real.sq_sqrt (by positivity)
  obtain ⟨q, hq'⟩ : ∃ q, q = Real.sqrt (sqNorm u) := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq']; exact Real.sqrt_nonneg _
  have hq2 : q ^ 2 = sqNorm u := by rw [hq']; exact Real.sq_sqrt (sqNorm_nonneg u)
  rw [← hu, ← hρ, ← hq']
  constructor
  · refine ⟨T ((ρ / q) • u) + c, ⟨(ρ / q) • u, ?_, rfl⟩, ?_⟩
    · change sqNorm ((ρ / q) • u) ≤ (n : ℝ) + 2
      rw [ellipsoidLocal_smul, ← hq2, ← hρ2, div_pow]
      rcases (sq_nonneg q).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]
        exact sq_nonneg ρ
      · rw [div_mul_cancel₀ _ h0.ne']
    · rw [hd, ← hu, dotProduct_smul, ← ellipsoidLocal_sq_dot, ← hq2, smul_eq_mul]
      congr 1
      rcases hq0.eq_or_lt with h0 | h0
      · rw [← h0]
        simp
      · field_simp
  · rintro _ ⟨x, hx, rfl⟩
    change v ⬝ᵥ (T x + c) ≤ _
    change sqNorm x ≤ (n : ℝ) + 2 at hx
    rw [hd, ← hu]
    refine add_le_add le_rfl (abs_le_of_sq_le_sq ?_ (mul_nonneg hρ0 hq0) |> (le_abs_self _).trans)
    refine (ellipsoidLocal_cs u x).trans ?_
    rw [mul_pow, hρ2, hq2, mul_comm]
    exact mul_le_mul_of_nonneg_right hx (sqNorm_nonneg u)

private lemma ellipsoidLocal_logdet_volume {E : Set (Vec n)} (h : Ellipsoid E) :
    Real.log (volume.real E) =
      1 / 2 * Real.log (cov (unif E)).det + Real.log (volume.real (stdBall n)) := by
  obtain ⟨-, -, r, hr, hv, hd⟩ := ellipsoidLocal_parameters h
  rw [hv, hd, Real.log_mul hr.ne' (unif_facts (ellipsoidLocal_body n)).1.ne', Real.log_pow]
  push_cast
  ring

end Support

/-! ### Moving ellipsoids -/

section Moving

open Matrix

variable {d m : ℕ} {r : ℝ} {F : Vec d → Set (Vec m)}

private lemma ellipsoidLocal_mid {a b : Vec d} (ha : a ∈ box d r) (hb : b ∈ box d r) :
    mid (a, b) ∈ box d r := by
  intro i
  have h1 := abs_lt.mp (ha i)
  have h2 := abs_lt.mp (hb i)
  change |(1 / 2 : ℝ) * (a i + b i)| < r
  rw [abs_lt]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

private lemma ellipsoidLocal_mid_near {a b x : Vec d} {δ : ℝ} (ha : ‖a - x‖ < δ)
    (hb : ‖b - x‖ < δ) : ‖mid (a, b) - x‖ < δ := by
  have h : mid (a, b) - x = (1 / 2 : ℝ) • (a - x) + (1 / 2 : ℝ) • (b - x) := by
    funext i
    simp only [mid, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [h]
  refine (norm_add_le _ _).trans_lt ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  linarith

private lemma ellipsoidLocal_chord (h : MovingBody r F) (hE : ∀ x ∈ box d r, Ellipsoid (F x))
    {a b : Vec d} (ha : a ∈ box d r) (hb : b ∈ box d r) (v : Vec m) :
    |v ⬝ᵥ ((1 / 2 : ℝ) • (secMean F a + secMean F b) - secMean F (mid (a, b)))| +
      Real.sqrt ((m : ℝ) + 2) * ((Real.sqrt (quad (cov (unif (F a))) v) +
        Real.sqrt (quad (cov (unif (F b))) v)) / 2) ≤
      Real.sqrt ((m : ℝ) + 2) * Real.sqrt (quad (cov (unif (F (mid (a, b))))) v) := by
  have key (w : Vec m) :
      w ⬝ᵥ ((1 / 2 : ℝ) • (secMean F a + secMean F b) - secMean F (mid (a, b))) +
      Real.sqrt ((m : ℝ) + 2) * ((Real.sqrt (quad (cov (unif (F a))) w) +
        Real.sqrt (quad (cov (unif (F b))) w)) / 2) ≤
      Real.sqrt ((m : ℝ) + 2) * Real.sqrt (quad (cov (unif (F (mid (a, b))))) w) := by
    obtain ⟨y, hy, hy'⟩ := (ellipsoidLocal_support (hE a ha) w).1
    obtain ⟨z, hz, hz'⟩ := (ellipsoidLocal_support (hE b hb) w).1
    have h1 := h.moving a ha b hb (1 / 2) ⟨by norm_num, by norm_num⟩ y hy z hz
    have h2 : (1 - 1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = mid (a, b) := by
      funext i
      simp only [mid, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h2] at h1
    have h3 := (ellipsoidLocal_support (hE _ (ellipsoidLocal_mid ha hb)) w).2 _ h1
    simp only [dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul, secMean] at h3 ⊢
    rw [hy', hz'] at h3
    linarith only [h3]
  have h1 := key v
  have h2 := key (-v)
  rw [ellipsoidLocal_quad_neg, ellipsoidLocal_quad_neg, ellipsoidLocal_quad_neg,
    neg_dotProduct] at h2
  rcases abs_cases (v ⬝ᵥ ((1 / 2 : ℝ) • (secMean F a + secMean F b) -
    secMean F (mid (a, b)))) with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3]
  · exact h1
  · exact h2

private lemma ellipsoidLocal_frob_continuous (n : ℕ) :
    Continuous (fun A : Mat n => frobSq A) := by
  unfold frobSq
  exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    ((continuous_id : Continuous (fun A : Mat n => A)).matrix_elem i j).pow 2

private lemma ellipsoidLocal_cov_continuous (hr : 1 < r) (h : MovingBody r F) :
    ContinuousOn (fun x => cov (unif (F x))) (box d r) := by
  obtain ⟨hp, hs⟩ := moving_regular hr h
  refine hp.cov_continuous.congr fun x hx => ?_
  exact congrArg cov (hs x hx).2.2.symm

private lemma ellipsoidLocal_near (hr : 1 < r) (h : MovingBody r F) {x : Vec d}
    (hx : x ∈ box d r) : ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ box d r, ‖a - x‖ < δ →
      (∀ v, 20 / 21 * quad (cov (unif (F x))) v ≤ quad (cov (unif (F a))) v ∧
        quad (cov (unif (F a))) v ≤ 22 / 21 * quad (cov (unif (F x))) v) ∧
      |volLog F a - volLog F x| < 1 / 4000 := by
  have hfacts := moving_facts hr h
  have hO := (hfacts.2.2.2.2.2 x hx).1
  obtain ⟨G, -, h1, -, h3, -⟩ := ellipsoidLocal_white hO (0 : Vec m)
  have hc : ContinuousOn (fun a => frobSq (G * (cov (unif (F a)) - cov (unif (F x))) * Gᵀ))
      (box d r) := by
    have hg : Continuous (fun A : Mat m => frobSq (G * (A - cov (unif (F x))) * Gᵀ)) :=
      (ellipsoidLocal_frob_continuous m).comp
        ((continuous_const.matrix_mul (continuous_id.sub continuous_const)).matrix_mul
          continuous_const)
    exact hg.comp_continuousOn (ellipsoidLocal_cov_continuous hr h)
  obtain ⟨δ₁, hδ₁, hd₁⟩ := Metric.continuousWithinAt_iff.mp (hc x hx) ((1 / 21) ^ 2)
    (by norm_num)
  obtain ⟨δ₂, hδ₂, hd₂⟩ := Metric.continuousWithinAt_iff.mp (hfacts.2.1 x hx) (1 / 4000)
    (by norm_num)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun a ha hax => ⟨fun v => ?_, ?_⟩⟩
  · have hD := hd₁ ha (by rw [dist_eq_norm]; exact hax.trans_le (min_le_left _ _))
    have hz : frobSq (G * (cov (unif (F x)) - cov (unif (F x))) * Gᵀ) = 0 := by
      rw [sub_self, Matrix.mul_zero, Matrix.zero_mul]
      simp [frobSq]
    rw [hz, Real.dist_eq, sub_zero, abs_of_nonneg (ellipsoidLocal_frob_nonneg _)] at hD
    obtain ⟨w, hw⟩ : ∃ w, w = (G * cov (unif (F x))) *ᵥ v := ⟨_, rfl⟩
    have hv : Gᵀ *ᵥ w = v := by rw [hw, Matrix.mulVec_mulVec, h3, Matrix.one_mulVec]
    have hq := ellipsoidLocal_quad_frob (G * (cov (unif (F a)) - cov (unif (F x))) * Gᵀ) w
    rw [← ellipsoidLocal_quad_conj, hv, ellipsoidLocal_quad_sub] at hq
    have hs : sqNorm w = quad (cov (unif (F x))) v := by
      rw [← hv, ellipsoidLocal_quad_conj, h1, ellipsoidLocal_quad_one]
    have hs0 := sqNorm_nonneg w
    have hq2 : (quad (cov (unif (F a))) v - quad (cov (unif (F x))) v) ^ 2 ≤
        (1 / 21 * sqNorm w) ^ 2 := by
      rw [mul_pow]
      exact hq.trans (mul_le_mul_of_nonneg_right hD.le (sq_nonneg _))
    have hab := abs_le.mp (abs_le_of_sq_le_sq hq2 (by positivity))
    rw [hs] at hab
    constructor <;> linarith [hab.1, hab.2]
  · have hD := hd₂ ha (by rw [dist_eq_norm]; exact hax.trans_le (min_le_right _ _))
    rwa [Real.dist_eq] at hD

/-! ### From traces to logarithms -/

private lemma ellipsoidLocal_flat_sq (A : Mat m) : sqNorm (flat A) = frobSq A := by
  unfold sqNorm flat frobSq
  calc (∑ p : Fin (m * m), A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 ^ 2) =
        ∑ p : Fin m × Fin m, A p.1 p.2 ^ 2 :=
      Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin m × Fin m => A p.1 p.2 ^ 2)
    _ = _ := Fintype.sum_prod_type (fun p : Fin m × Fin m => A p.1 p.2 ^ 2)

private lemma ellipsoidLocal_first {K : ℝ}
    (hlog : ∀ (k : ℕ) (A B O : Mat k) (c α β : ℝ),
      A.PosDef → B.PosDef → O.PosDef → 0 < c → c ≤ 1 → 0 ≤ α → 0 ≤ β →
      (∀ v, c * quad O v ≤ quad A v ∧ quad A v ≤ c⁻¹ * quad O v) →
      (∀ v, c * quad O v ≤ quad B v ∧ quad B v ≤ c⁻¹ * quad O v) →
      (O⁻¹ * (A + B - (2 : ℝ) • O) * O⁻¹ * (A + B - (2 : ℝ) • O)).trace ≤ α ^ 2 →
      (O⁻¹ * (A - O) * O⁻¹ * (A - O)).trace ≤ β →
      (O⁻¹ * (B - O) * O⁻¹ * (B - O)).trace ≤ β →
      frobSq (matLog A + matLog B - (2 : ℝ) • matLog O) ≤ (K * c⁻¹ ^ 4 * (α + β)) ^ 2)
    {C O : Mat m} (hC : C.PosDef) (hO : O.PosDef) {γ : ℝ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1 / 2000)
    (hn : ∀ v, 9 / 10 * quad O v ≤ quad C v ∧ quad C v ≤ (9 / 10)⁻¹ * quad O v)
    (ht : (O⁻¹ * (C - O) * O⁻¹ * (C - O)).trace ≤ 73 * γ) :
    frobSq (matLog C - matLog O) ≤ (K * (9 / 10)⁻¹ ^ 4) ^ 2 * (150 * γ) := by
  have h2 : (0 : ℝ) ≤ 292 * γ := by linarith
  have h3 := hlog m C C O (9 / 10) (Real.sqrt (292 * γ)) (73 * γ) hC hC hO (by norm_num)
    (by norm_num) (Real.sqrt_nonneg _) (by linarith) hn hn (by
      rw [Real.sq_sqrt h2]
      have he : C + C - (2 : ℝ) • O = (2 : ℝ) • (C - O) := by
        rw [smul_sub, two_smul ℝ C]
      rw [he]
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
      linarith only [ht]) ht ht
  have h4 : frobSq (matLog C + matLog C - (2 : ℝ) • matLog O) =
      4 * frobSq (matLog C - matLog O) := by
    simp only [frobSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have h5 : (Real.sqrt (292 * γ) + 73 * γ) ^ 2 ≤ 600 * γ := by
    have h6 := Real.sq_sqrt h2
    nlinarith only [sq_nonneg (Real.sqrt (292 * γ) - 73 * γ), h6, h0, h1]
  rw [h4, mul_pow] at h3
  have h7 := mul_le_mul_of_nonneg_left h5 (sq_nonneg (K * (9 / 10 : ℝ)⁻¹ ^ 4))
  linarith only [h3, h7]

private lemma ellipsoidLocal_split (A B O : Mat m) :
    frobSq (A - B) ≤ 2 * (frobSq (A - O) + frobSq (B - O)) := by
  simp only [frobSq, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [Matrix.sub_apply]
  nlinarith only [sq_nonneg (A i j - O i j + (B i j - O i j))]

private lemma ellipsoidLocal_ratio {p q s : ℝ}
    (h1 : 20 / 21 * s ≤ p ∧ p ≤ 22 / 21 * s) (h2 : 20 / 21 * s ≤ q ∧ q ≤ 22 / 21 * s) :
    9 / 10 * q ≤ p ∧ p ≤ 11 / 10 * q := by
  obtain ⟨h3, h4⟩ := h1
  obtain ⟨h5, h6⟩ := h2
  constructor <;> linarith

private lemma ellipsoidLocal_len_le {k : ℕ} {v : Vec k} {b : ℝ} (hb : 0 ≤ b)
    (h : sqNorm v ≤ b ^ 2) : eLen v ≤ b :=
  (Real.sqrt_le_left hb).mpr h

end Moving

/-- Moving ellipsoids of any dimension: the bounds of Section 8 for short chords. -/
theorem ellipsoid_local : ∃ c : ℝ, 0 < c ∧ ∀ (d m : ℕ) (r : ℝ) (F : Vec d → Set (Vec m)),
    1 < r → MovingBody r F → (∀ x ∈ box d r, Ellipsoid (F x)) →
      ∀ x ∈ box d r, ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ box d r, ∀ b ∈ box d r,
        ‖a - x‖ < δ → ‖b - x‖ < δ →
          sqNorm (secLog F a - secLog F b) ≤ c * midGap (volLog F) a b ∧
          eLen (secLog F a + secLog F b - (2 : ℝ) • secLog F (mid (a, b))) ≤
            c * midGap (volLog F) a b ∧
          eLen (secMean F a + secMean F b - (2 : ℝ) • secMean F (mid (a, b))) ≤
            c * Real.exp (c * eLen (secLog F (mid (a, b)))) * midGap (volLog F) a b := by
  obtain ⟨K, hK, hlog⟩ := frobSq_log_second_le
  obtain ⟨J, hJ⟩ : ∃ J : ℝ, J = K * (9 / 10)⁻¹ ^ 4 := ⟨_, rfl⟩
  have hJ0 : 0 < J := by rw [hJ]; positivity
  refine ⟨7 + 118 * J + 600 * J ^ 2, by positivity, ?_⟩
  intro d m r F hr h hE x hx
  obtain ⟨δ, hδ, hnear⟩ := ellipsoidLocal_near hr h hx
  refine ⟨δ, hδ, fun a ha b hb hax hbx => ?_⟩
  have ho := ellipsoidLocal_mid ha hb
  obtain ⟨na, va⟩ := hnear a ha hax
  obtain ⟨nb, vb⟩ := hnear b hb hbx
  obtain ⟨no, vo⟩ := hnear _ ho (ellipsoidLocal_mid_near hax hbx)
  have hpos := (moving_facts hr h).2.2.2.2.2
  have pa := (hpos a ha).1
  have pb := (hpos b hb).1
  have po := (hpos _ ho).1
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = midGap (volLog F) a b := ⟨_, rfl⟩
  have hγ4 : 4 * γ = 2 * Real.log (cov (unif (F (mid (a, b))))).det -
      Real.log (cov (unif (F a))).det - Real.log (cov (unif (F b))).det := by
    rw [hγ, midGap, volLog, volLog, volLog, ellipsoidLocal_logdet_volume (hE a ha),
      ellipsoidLocal_logdet_volume (hE b hb), ellipsoidLocal_logdet_volume (hE _ ho)]
    ring
  have hγ1 : γ ≤ 1 / 2000 := by
    rw [hγ, midGap]
    have h1 := abs_lt.mp va
    have h2 := abs_lt.mp vb
    have h3 := abs_lt.mp vo
    linarith [h1.1, h2.1, h3.2]
  have ra := fun v => ellipsoidLocal_ratio (na v) (no v)
  have rb := fun v => ellipsoidLocal_ratio (nb v) (no v)
  obtain ⟨h0, hm, ta, tb, hmean⟩ := ellipsoidLocal_three pa pb po hγ4 hγ1
    (ellipsoidLocal_chord h hE ha hb) ra rb
  have weak {p q : ℝ} (hh : 9 / 10 * q ≤ p ∧ p ≤ 11 / 10 * q) (hq : 0 ≤ q) :
      9 / 10 * q ≤ p ∧ p ≤ (9 / 10)⁻¹ * q := by
    refine ⟨hh.1, hh.2.trans (mul_le_mul_of_nonneg_right (by norm_num) hq)⟩
  have qo (v : Vec m) : 0 ≤ quad (cov (unif (F (mid (a, b))))) v := by
    have h1 := no v
    linarith [h1.1, h1.2]
  have la := ellipsoidLocal_first hlog pa po h0 hγ1 (fun v => weak (ra v) (qo v)) ta
  have lb := ellipsoidLocal_first hlog pb po h0 hγ1 (fun v => weak (rb v) (qo v)) tb
  rw [← hJ] at la lb
  have hJ2 : 0 ≤ J * γ := mul_nonneg hJ0.le h0
  have hJ3 : 0 ≤ J ^ 2 * γ := mul_nonneg (sq_nonneg J) h0
  rw [← hγ]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : sqNorm (secLog F a - secLog F b) =
        frobSq (matLog (cov (unif (F a))) - matLog (cov (unif (F b)))) := by
      rw [← ellipsoidLocal_flat_sq]
      rfl
    rw [h1]
    refine (ellipsoidLocal_split _ _ (matLog (cov (unif (F (mid (a, b))))))).trans ?_
    linarith only [la, lb, h0, hJ2, hJ3]
  · have h1 : sqNorm (secLog F a + secLog F b - (2 : ℝ) • secLog F (mid (a, b))) =
        frobSq (matLog (cov (unif (F a))) + matLog (cov (unif (F b))) -
          (2 : ℝ) • matLog (cov (unif (F (mid (a, b)))))) := by
      rw [← ellipsoidLocal_flat_sq]
      rfl
    have h2 := hlog m _ _ _ (9 / 10) (45 * γ) (73 * γ) pa pb po (by norm_num) (by norm_num)
      (by linarith) (by linarith) (fun v => weak (ra v) (qo v)) (fun v => weak (rb v) (qo v))
      hm ta tb
    rw [← h1, ← hJ] at h2
    have h3 : 0 ≤ J * (45 * γ + 73 * γ) := mul_nonneg hJ0.le (by linarith)
    refine (ellipsoidLocal_len_le h3 h2).trans ?_
    linarith only [h0, hJ2, hJ3]
  · obtain ⟨t, ht⟩ : ∃ t, t = eLen (secLog F (mid (a, b))) := ⟨_, rfl⟩
    have ht0 : 0 ≤ t := by rw [ht]; exact Real.sqrt_nonneg _
    have ht2 : frobSq (matLog (cov (unif (F (mid (a, b)))))) ≤ t ^ 2 := by
      rw [ht, eLen, Real.sq_sqrt (sqNorm_nonneg _), secLog, ellipsoidLocal_flat_sq]
    have h1 := hmean (Real.exp t) (quad_le_exp po ht0 ht2) (Real.exp_pos t).le
    have h2 : secMean F a + secMean F b - (2 : ℝ) • secMean F (mid (a, b)) =
        (2 : ℝ) • ((1 / 2 : ℝ) • (secMean F a + secMean F b) - secMean F (mid (a, b))) := by
      funext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have h3 : Real.exp t ≤ Real.exp t ^ 2 :=
      le_self_pow₀ (Real.one_le_exp ht0) (by norm_num)
    have h4 : eLen (secMean F a + secMean F b - (2 : ℝ) • secMean F (mid (a, b))) ≤
        7 * Real.exp t * γ := by
      refine ellipsoidLocal_len_le (by positivity) ?_
      rw [h2, ellipsoidLocal_smul]
      have h5 := mul_le_mul_of_nonneg_right h3 (sq_nonneg γ)
      have h6 : 0 ≤ Real.exp t ^ 2 * γ ^ 2 := by positivity
      calc (2 : ℝ) ^ 2 * _ ≤ 2 ^ 2 * (Real.exp t * (12 * γ ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (by norm_num)
        _ ≤ (7 * Real.exp t * γ) ^ 2 := by linarith only [h5, h6,
            show (7 * Real.exp t * γ) ^ 2 = 49 * (Real.exp t ^ 2 * γ ^ 2) by ring]
    rw [← ht]
    refine h4.trans (mul_le_mul_of_nonneg_right ?_ h0)
    have h7 : (7 : ℝ) ≤ 7 + 118 * J + 600 * J ^ 2 := by
      have : 0 ≤ J ^ 2 := sq_nonneg J
      linarith
    refine mul_le_mul h7 (Real.exp_le_exp.mpr ?_) (Real.exp_pos t).le (by linarith)
    exact le_mul_of_one_le_left ht0 (by linarith)

end CubeMarginal
