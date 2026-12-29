-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.TvBasic
public import CubeMarginal.Core.MatrixLogFirst
public import CubeMarginal.Core.MatrixLogContinuous
public import CubeMarginal.Core.MatrixLogSecond

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

variable {n : ℕ}

-- We use the weight n + 2 - sqNorm x, which changes sign at the boundary
-- of the standard ball. Its integral gives a quadratic bound on the
-- volume displaced across the boundary.

private lemma tvBall_body (n : ℕ) : ConvexBody (stdBall n) := by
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

private lemma tvBall_image_body {B : Set (Vec n)} (h : ConvexBody B)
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

private lemma tvBall_smul (a : ℝ) (x : Vec n) :
    sqNorm (a • x) = a ^ 2 * sqNorm x := by
  simp only [sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private lemma tvBall_represent {E : Set (Vec n)} (h : Ellipsoid E) :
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
    rw [tvBall_smul, show a ^ 2 = (n : ℝ) + 2 from Real.sq_sqrt (by positivity)]
    constructor
    · exact mul_le_of_le_one_right (by positivity)
    · intro h'
      exact le_of_not_gt fun hy =>
        h'.not_gt (lt_mul_of_one_lt_right (by positivity) hy)
  refine ⟨L.symm.trans T, c, ?_⟩
  rw [← hL, Set.image_image]
  simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]

private lemma tvBall_volume (T : Vec n ≃ₗ[ℝ] Vec n) (c : Vec n) (B : Set (Vec n)) :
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

private lemma tvBall_indicator (B : Set (Vec n)) (f : Vec n → ℝ) :
    (fun x => f x * unif B x) =
      B.indicator (fun x => f x * (volume.real B)⁻¹) := by
  funext x
  exact (Set.indicator_mul_right B f (fun _ => (volume.real B)⁻¹) (i := x)).symm

private lemma tvBall_integrable {B : Set (Vec n)} (h : ConvexBody B)
    {f : Vec n → ℝ} (hf : Continuous f) :
    Integrable (fun x => f x * unif B x) := by
  rw [tvBall_indicator, integrable_indicator_iff h.compact.measurableSet]
  exact (hf.mul continuous_const).continuousOn.integrableOn_compact h.compact

private lemma tvBall_average {B : Set (Vec n)} (h : ConvexBody B) (f : Vec n → ℝ) :
    (∫ x, f x * unif B x) = (∫ x in B, f x) * (volume.real B)⁻¹ := by
  rw [tvBall_indicator, integral_indicator h.compact.measurableSet, integral_mul_const]

private lemma tvBall_push {B : Set (Vec n)} (h : ConvexBody B)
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
  rw [tvBall_average (tvBall_image_body h T c),
    tvBall_average h (fun x => f (T x + c)), hj, tvBall_volume,
    mul_inv, mul_mul_mul_comm, mul_inv_cancel₀ hn, one_mul]

private lemma tvBall_scale (n : ℕ) {a : ℝ} (ha : 0 < a) :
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
  refine ⟨tvBall_image_body (tvBall_body n) T 0, ?_, ?_⟩
  · have hT : (T : Vec n →ₗ[ℝ] Vec n) = a • LinearMap.id := by
      apply LinearMap.ext
      intro x
      rfl
    have hdim : Module.finrank ℝ (Vec n) = n := by
      simp only [Vec, Module.finrank_pi, Fintype.card_fin]
    rw [tvBall_volume, hT, LinearMap.det_smul, LinearMap.det_id, mul_one,
      hdim, abs_of_pos (pow_pos ha n)]
  · rw [tvBall_push (tvBall_body n) T 0 sqNorm]
    simp only [add_zero, hTx, tvBall_smul, mul_assoc, integral_const_mul]

private lemma tvBall_nonneg (A : Set (Vec n)) (x : Vec n) : 0 ≤ unif A x := by
  unfold unif
  exact Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr measureReal_nonneg) x

private lemma tvBall_level {A : Set (Vec n)} {r : ℝ} (hr : 0 < r)
    (hv : volume.real A = r * volume.real (stdBall n)) (x : Vec n) (hx : x ∈ A) :
    r * unif A x = (volume.real (stdBall n))⁻¹ := by
  rw [unif, Set.indicator_of_mem hx, hv, mul_inv, mul_inv_cancel_left₀ hr.ne']

-- The standard ball maximizes the integral of the weight over all sets.
private lemma tvBall_maximal {A : Set (Vec n)} {r : ℝ} (hr : 0 < r)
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
      rw [tvBall_level hr hv x hx, unif, Set.indicator_of_mem h]
    · rw [show unif A x = 0 from Set.indicator_of_notMem hx _, mul_zero]
      exact tvBall_nonneg _ _
  · have h' : ¬sqNorm x ≤ (n : ℝ) + 2 := h
    have hw : (n : ℝ) + 2 - sqNorm x ≤ 0 :=
      sub_nonpos.mpr (not_le.mp h').le
    rw [show unif (stdBall n) x = 0 from Set.indicator_of_notMem h _, mul_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hw (mul_nonneg hr.le (tvBall_nonneg _ _))

private lemma tvBall_weight_integrable {A : Set (Vec n)} (h : ConvexBody A) :
    Integrable (fun x => ((n : ℝ) + 2 - sqNorm x) * unif A x) := by
  apply tvBall_integrable h
  unfold sqNorm
  fun_prop

private lemma tvBall_weight {A : Set (Vec n)} (h : ConvexBody A) :
    (∫ x, ((n : ℝ) + 2 - sqNorm x) * unif A x) =
      (n : ℝ) + 2 - ∫ x, sqNorm x * unif A x := by
  have hi : Integrable (fun x => sqNorm x * unif A x) := by
    apply tvBall_integrable h
    unfold sqNorm
    fun_prop
  simp only [sub_mul]
  rw [integral_sub ((unif_facts h).2.2.1.const_mul _) hi, integral_const_mul,
    (unif_facts h).2.2.2, mul_one]

-- Differentiating the weighted volume of a dilated ball at its maximum
-- determines the radial second moment, including in dimension zero.
private lemma tvBall_radial (n : ℕ) :
    (∫ x, sqNorm x * unif (stdBall n) x) = (n : ℝ) := by
  let s := ∫ x, sqNorm x * unif (stdBall n) x
  have hm : IsLocalMax (fun a : ℝ => a ^ n * ((n : ℝ) + 2 - a ^ 2 * s)) 1 := by
    unfold IsLocalMax IsMaxFilter
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with a ha
    change 0 < a at ha
    obtain ⟨hb, hv, hs⟩ := tvBall_scale n ha
    have h := integral_mono ((tvBall_weight_integrable hb).const_mul (a ^ n))
      (tvBall_weight_integrable (tvBall_body n)) (tvBall_maximal (pow_pos ha n) hv)
    rw [integral_const_mul, tvBall_weight hb, hs, tvBall_weight (tvBall_body n)] at h
    simpa only [one_pow, one_mul, s] using h
  have hd := (hasDerivAt_pow n (1 : ℝ)).fun_mul
    (((hasDerivAt_pow 2 (1 : ℝ)).mul_const s).const_sub ((n : ℝ) + 2))
  have hz := hm.hasDerivAt_eq_zero hd
  simp only [one_pow, mul_one, one_mul, Nat.cast_ofNat] at hz
  change s = (n : ℝ)
  apply mul_left_cancel₀ (show (n : ℝ) + 2 ≠ 0 by positivity)
  linarith only [hz]

private lemma tvBall_invariant (T : Vec n ≃ₗ[ℝ] Vec n)
    (hT : ∀ x, sqNorm (T x) = sqNorm x) (f : Vec n → ℝ) :
    (∫ x, f x * unif (stdBall n) x) = ∫ x, f (T x) * unif (stdBall n) x := by
  have he : T '' stdBall n = stdBall n := by
    ext x
    obtain ⟨y, rfl⟩ := T.surjective x
    rw [T.injective.mem_set_image]
    simp only [stdBall, Set.mem_setOf_eq, hT]
  simpa only [add_zero, he] using tvBall_push (tvBall_body n) T 0 f

private lemma tvBall_reflect (i : Fin n) (f : Vec n → ℝ)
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
  have h := tvBall_invariant T hs f
  simp only [he, hf, neg_mul, integral_neg] at h
  linarith only [h]

private lemma tvBall_coord (i : Fin n) :
    (∫ x : Vec n, x i ^ 2 * unif (stdBall n) x) = 1 := by
  have he (j : Fin n) : (∫ x : Vec n, x j ^ 2 * unif (stdBall n) x) =
      ∫ x : Vec n, x i ^ 2 * unif (stdBall n) x := by
    let e := Equiv.swap j i
    let T := LinearEquiv.funCongrLeft ℝ ℝ e
    have hs (x : Vec n) : sqNorm (T x) = sqNorm x :=
      Equiv.sum_comp e (fun l => x l ^ 2)
    have h := tvBall_invariant T hs (fun x => x j ^ 2)
    have hj (x : Vec n) : T x j = x i := by
      change x (Equiv.swap j i j) = x i
      rw [Equiv.swap_apply_left]
    simpa only [hj] using h
  have hi (j : Fin n) (_ : j ∈ Finset.univ) :
      Integrable (fun x : Vec n => x j ^ 2 * unif (stdBall n) x) :=
    tvBall_integrable (tvBall_body n) (by fun_prop)
  have h := tvBall_radial n
  simp only [sqNorm, Finset.sum_mul] at h
  rw [integral_finsetSum _ hi, Finset.sum_congr rfl (fun j _ => he j),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  apply mul_left_cancel₀ (show (n : ℝ) ≠ 0 by positivity)
  rw [h, mul_one]

private lemma tvBall_coords (i j : Fin n) :
    (∫ x : Vec n, x i * x j * unif (stdBall n) x) =
      if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    simpa only [pow_two] using tvBall_coord i
  · rw [if_neg h]
    apply tvBall_reflect i (fun x => x i * x j)
    intro x
    simp [Ne.symm h]

private lemma tvBall_linear (u : Vec n) :
    (∫ x : Vec n, (∑ i, u i * x i) * unif (stdBall n) x) = 0 := by
  have hz (i : Fin n) : (∫ x : Vec n, x i * unif (stdBall n) x) = 0 :=
    tvBall_reflect i (fun x => x i) (by intro x; simp)
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun x : Vec n => u i * (x i * unif (stdBall n) x)) :=
    (tvBall_integrable (tvBall_body n) (continuous_apply i)).const_mul _
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ hi]
  simp only [integral_const_mul, hz, mul_zero, Finset.sum_const_zero]

private lemma tvBall_bilinear (u v : Vec n) :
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
    (tvBall_integrable (tvBall_body n)
      (show Continuous (fun x : Vec n => x i * x j) by fun_prop)).const_mul _
  simp_rw [he]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  simp [integral_const_mul, tvBall_coords, mul_ite]

private lemma tvBall_row (T : Vec n ≃ₗ[ℝ] Vec n) (x : Vec n) (i : Fin n) :
    T x i = ∑ j, LinearMap.toMatrix' (T : Vec n →ₗ[ℝ] Vec n) i j * x j := by
  let M := LinearMap.toMatrix' (T : Vec n →ₗ[ℝ] Vec n)
  have h : M.mulVecLin = (T : Vec n →ₗ[ℝ] Vec n) :=
    LinearMap.mulVecLin_toMatrix' (T : Vec n →ₗ[ℝ] Vec n)
  have he : M.mulVec x = T x := congrArg (fun L : Vec n →ₗ[ℝ] Vec n => L x) h
  exact congrFun he.symm i

private lemma tvBall_mean (T : Vec n ≃ₗ[ℝ] Vec n) (c : Vec n) :
    mean (unif ((fun x => T x + c) '' stdBall n)) = c := by
  funext i
  unfold mean
  rw [tvBall_push (tvBall_body n) T c (fun y => y i)]
  have hi := tvBall_integrable (tvBall_body n)
    (show Continuous (fun x => T x i) from
      (continuous_apply i).comp T.toContinuousLinearEquiv.continuous)
  have hm : (∫ x, T x i * unif (stdBall n) x) = 0 := by
    simp_rw [tvBall_row]
    exact tvBall_linear (LinearMap.toMatrix' (T : Vec n →ₗ[ℝ] Vec n) i)
  simp only [Pi.add_apply, add_mul]
  rw [integral_add hi ((unif_facts (tvBall_body n)).2.2.1.const_mul _),
    integral_const_mul, (unif_facts (tvBall_body n)).2.2.2, hm, mul_one, zero_add]

private lemma tvBall_cov (T : Vec n ≃ₗ[ℝ] Vec n) (c : Vec n) :
    cov (unif ((fun x => T x + c) '' stdBall n)) =
      LinearMap.toMatrix' (T : Vec n →ₗ[ℝ] Vec n) *
        (LinearMap.toMatrix' (T : Vec n →ₗ[ℝ] Vec n)).transpose := by
  ext i j
  rw [cov, Matrix.of_apply, tvBall_mean,
    tvBall_push (tvBall_body n) T c (fun y => (y i - c i) * (y j - c j))]
  simp only [Pi.add_apply, add_sub_cancel_right, tvBall_row, Matrix.mul_apply,
    Matrix.transpose_apply]
  exact tvBall_bilinear (LinearMap.toMatrix' (T : Vec n →ₗ[ℝ] Vec n) i)
    (LinearMap.toMatrix' (T : Vec n →ₗ[ℝ] Vec n) j)

private lemma tvBall_parameters {E : Set (Vec n)} (h : Ellipsoid E) :
    ConvexBody E ∧ (cov (unif E)).PosDef ∧ ∃ r : ℝ, 0 < r ∧
      volume.real E = r * volume.real (stdBall n) ∧
      (cov (unif E)).det = r ^ 2 := by
  obtain ⟨T, c, rfl⟩ := tvBall_represent h
  let M := LinearMap.toMatrix' (T : Vec n →ₗ[ℝ] Vec n)
  have hd : 0 < |(T : Vec n →ₗ[ℝ] Vec n).det| :=
    abs_pos.mpr T.isUnit_det'.ne_zero
  have he : (M * M.transpose).det = |(T : Vec n →ₗ[ℝ] Vec n).det| ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose, sq_abs, pow_two]
    unfold M
    rw [LinearMap.det_toMatrix']
  rw [tvBall_cov]
  refine ⟨tvBall_image_body (tvBall_body n) T c, ?_,
    |(T : Vec n →ₗ[ℝ] Vec n).det|, hd, tvBall_volume T c _, he⟩
  have hs : (M * M.transpose).PosSemidef := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial M]
    exact Matrix.posSemidef_self_mul_conjTranspose M
  apply hs.posDef_iff_det_ne_zero.mpr
  rw [he]
  exact (pow_pos hd 2).ne'

private lemma tvBall_diag {A : Set (Vec n)} (h : ConvexBody A) (i : Fin n) :
    (∫ x : Vec n, x i ^ 2 * unif A x) =
      cov (unif A) i i + mean (unif A) i ^ 2 := by
  let b := mean (unif A) i
  have he : (fun x : Vec n => (x i - b) * (x i - b) * unif A x) =
      fun x => (x i ^ 2 * unif A x - (2 * b) * (x i * unif A x)) +
        b ^ 2 * unif A x := by
    funext x
    ring
  have hi := tvBall_integrable h
    (show Continuous (fun x : Vec n => x i ^ 2) by fun_prop)
  have hj := (tvBall_integrable h (continuous_apply i)).const_mul (2 * b)
  rw [cov, Matrix.of_apply, he,
    integral_add (hi.sub' hj) ((unif_facts h).2.2.1.const_mul _),
    integral_sub hi hj, integral_const_mul, integral_const_mul,
    (unif_facts h).2.2.2]
  change (∫ x : Vec n, x i ^ 2 * unif A x) =
    ((∫ x : Vec n, x i ^ 2 * unif A x) - 2 * b * b + b ^ 2 * 1) + b ^ 2
  ring

private lemma tvBall_moment {A : Set (Vec n)} (h : ConvexBody A) :
    (∫ x, sqNorm x * unif A x) =
      (cov (unif A)).trace + sqNorm (mean (unif A)) := by
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun x : Vec n => x i ^ 2 * unif A x) :=
    tvBall_integrable h (by fun_prop)
  simp only [sqNorm, Finset.sum_mul, integral_finsetSum _ hi, tvBall_diag h,
    Finset.sum_add_distrib, Matrix.trace, Matrix.diag_apply]

-- Shrinking the radius by the factor 1 - t/(n+2) loses at most t
-- of the mass. On the smaller ball the weight is at least t.
private lemma tvBall_inner (n : ℕ) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    ∃ p : Vec n → ℝ, Integrable p ∧ 1 - (∫ x, p x) ≤ t ∧
      ∀ x, p x ≤ unif (stdBall n) x ∧
        (p x ≠ 0 → t ≤ (n : ℝ) + 2 - sqNorm x) := by
  let a := 1 - t / ((n : ℝ) + 2)
  have hR : 0 < (n : ℝ) + 2 := by positivity
  have ha : 0 < a := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ hR]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have ha' : a ≤ 1 := sub_le_self _ (div_nonneg ht hR.le)
  have he : a * ((n : ℝ) + 2) = (n : ℝ) + 2 - t := by
    dsimp only [a]
    rw [sub_mul, one_mul, div_mul_cancel₀ _ hR.ne']
  let A := (fun x : Vec n => a • x) '' stdBall n
  obtain ⟨hb, hv, _⟩ := tvBall_scale n ha
  change volume.real A = a ^ n * volume.real (stdBall n) at hv
  refine ⟨fun x => a ^ n * unif A x, (unif_facts hb).2.2.1.const_mul _, ?_, ?_⟩
  · rw [integral_const_mul, (unif_facts hb).2.2.2, mul_one]
    have hp := one_add_mul_sub_le_pow (show -1 ≤ a by linarith) n
    linarith only [hp, he, ha']
  · intro x
    change a ^ n * unif A x ≤ unif (stdBall n) x ∧
      (a ^ n * unif A x ≠ 0 → t ≤ (n : ℝ) + 2 - sqNorm x)
    by_cases hx : x ∈ A
    · have hw : t ≤ (n : ℝ) + 2 - sqNorm x := by
        obtain ⟨y, hy, rfl⟩ := hx
        change sqNorm y ≤ (n : ℝ) + 2 at hy
        rw [tvBall_smul]
        have haa : a ^ 2 ≤ a := by
          rw [pow_two]
          exact mul_le_of_le_one_right ha.le ha'
        have hl : a ^ 2 * sqNorm y ≤ a * ((n : ℝ) + 2) :=
          (mul_le_mul_of_nonneg_left hy (sq_nonneg a)).trans
            (mul_le_mul_of_nonneg_right haa hR.le)
        linarith only [hl, he]
      have hB : x ∈ stdBall n := by
        change sqNorm x ≤ (n : ℝ) + 2
        linarith only [ht, hw]
      refine ⟨?_, fun _ => hw⟩
      apply le_of_eq
      rw [tvBall_level (A := A) (pow_pos ha n) hv x hx, unif,
        Set.indicator_of_mem hB]
    · rw [show unif A x = 0 from Set.indicator_of_notMem hx _, mul_zero]
      exact ⟨tvBall_nonneg _ _, fun h => (h rfl).elim⟩

private lemma tvBall_point {t w r f g p : ℝ} (ht : 0 ≤ t) (hf : 0 ≤ f) (hg : 0 ≤ g)
    (hp : p ≤ g) (hin : p ≠ 0 → t ≤ w) (hw : r * (w * f) ≤ w * g)
    (hfg : f ≠ 0 → g ≤ r * f) :
    t / 2 * (|g - f| + (g - f)) ≤
      (w * g - r * (w * f)) + t * (g - p) + t * |r - 1| * f := by
  have h₁ := mul_nonneg ht (sub_nonneg.mpr hp)
  have h₂ := mul_nonneg (mul_nonneg ht (abs_nonneg (r - 1))) hf
  rcases le_total g f with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    linarith only [h₁, h₂, hw]
  rw [abs_of_nonneg (sub_nonneg.mpr h)]
  by_cases h0 : f = 0
  · subst f
    by_cases h' : p = 0
    · subst p
      linarith only [hw]
    · linarith only [h₁, mul_le_mul_of_nonneg_right (hin h') hg]
  · have hu : g - f ≤ |r - 1| * f := by
      linarith only [hfg h0, mul_le_mul_of_nonneg_right (le_abs_self (r - 1)) hf]
    linarith only [h₁, hw, mul_le_mul_of_nonneg_left hu ht]

private lemma tvBall_integrate {f g p w : Vec n → ℝ} {r t : ℝ}
    (hf : Integrable f) (hg : Integrable g) (mf : (∫ x, f x) = 1) (mg : (∫ x, g x) = 1)
    (hf' : Integrable (fun x => w x * f x)) (hg' : Integrable (fun x => w x * g x))
    (ip : Integrable p) (hp : 1 - (∫ x, p x) ≤ t) (ht : 0 ≤ t)
    (h : ∀ x, t / 2 * (|g x - f x| + (g x - f x)) ≤
      (w x * g x - r * (w x * f x)) + t * (g x - p x) + t * |r - 1| * f x) :
    t * tv g f ≤ ((∫ x, w x * g x) - r * (∫ x, w x * f x)) +
      t ^ 2 + t * |r - 1| := by
  have il : Integrable (fun x => |g x - f x| + (g x - f x)) :=
    (hg.sub' hf).abs.add (hg.sub' hf)
  have iw := hg'.sub' (hf'.const_mul r)
  have it := (hg.sub' ip).const_mul t
  have ir : Integrable (fun x => (w x * g x - r * (w x * f x)) + t * (g x - p x)) :=
    iw.add it
  have ir' : Integrable (fun x => (w x * g x - r * (w x * f x)) +
      t * (g x - p x) + t * |r - 1| * f x) :=
    ir.add (hf.const_mul _)
  have hj := integral_mono (il.const_mul (t / 2)) ir' h
  rw [integral_const_mul, integral_add (hg.sub' hf).abs (hg.sub' hf),
    integral_sub hg hf, integral_add ir (hf.const_mul _),
    integral_add iw it, integral_sub hg' (hf'.const_mul r)] at hj
  simp only [integral_const_mul, integral_sub hg ip, mg, mf] at hj
  unfold tv
  linarith only [hj, mul_le_mul_of_nonneg_left hp ht]

private lemma tvBall_bound {A : Set (Vec n)} (h : ConvexBody A) {r : ℝ} (hr : 0 < r)
    (hv : volume.real A = r * volume.real (stdBall n))
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    t * tv (unif (stdBall n)) (unif A) ≤
      (2 - r * ((n : ℝ) + 2 - ((cov (unif A)).trace + sqNorm (mean (unif A))))) +
        t ^ 2 + t * |r - 1| := by
  obtain ⟨p, ip, hp, hin⟩ := tvBall_inner n ht ht'
  have ib := tvBall_body n
  obtain ⟨_, _, ig, mg⟩ := unif_facts ib
  obtain ⟨_, _, ia, ma⟩ := unif_facts h
  refine le_trans (tvBall_integrate (w := fun x : Vec n => (n : ℝ) + 2 - sqNorm x)
    (r := r) ia ig ma mg (tvBall_weight_integrable h)
    (tvBall_weight_integrable ib) ip hp ht ?_) ?_
  · intro x
    refine tvBall_point ht (tvBall_nonneg A x) (tvBall_nonneg (stdBall n) x)
      (hin x).1 (hin x).2 (tvBall_maximal hr hv x) ?_
    intro hx
    have ha : x ∈ A := by
      by_contra hh
      exact hx (Set.indicator_of_notMem hh _)
    rw [tvBall_level hr hv x ha]
    by_cases hb : x ∈ stdBall n
    · apply le_of_eq
      rw [unif, Set.indicator_of_mem hb]
    · rw [unif, Set.indicator_of_notMem hb]
      exact inv_nonneg.mpr measureReal_nonneg
  · apply le_of_eq
    rw [tvBall_weight ib, tvBall_weight h, tvBall_moment h, tvBall_radial n]
    ring

private lemma tvBall_trace_cfc {A : Mat n} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, f (hA.eigenvalues i) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.trace_diagonal]
  <;> rfl

private lemma tvBall_trace_log {A : Mat n} (hA : A.PosDef) :
    (matLog A).trace = Real.log A.det := by
  rw [matLog, tvBall_trace_cfc hA.isHermitian,
    hA.isHermitian.det_eq_prod_eigenvalues]
  change (∑ i, Real.log (hA.isHermitian.eigenvalues i)) =
    Real.log (∏ i, hA.isHermitian.eigenvalues i)
  rw [Real.log_prod (fun i _ => (hA.eigenvalues_pos i).ne')]

private lemma tvBall_small {A : Mat n} (hA : A.PosDef) (v : Vec n) {r s : ℝ}
    (hr : 0 < r) (hd : A.det = r ^ 2)
    (hs : s = eLen v + Real.sqrt (frobSq (matLog A)) + |(matLog A).trace|)
    (hs' : s ≤ 1) :
    |r - 1| ≤ s ∧ A.trace - (n : ℝ) - 2 * Real.log r + sqNorm v ≤ 4 * s ^ 2 := by
  have hf : 0 ≤ frobSq (matLog A) := by
    unfold frobSq
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ sqNorm v := by
    unfold sqNorm
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [eLen, tvBall_trace_log hA, hd, Real.log_pow, Nat.cast_ofNat, abs_mul,
    abs_of_pos (show (0 : ℝ) < 2 by norm_num)] at hs
  have hf' := Real.sqrt_nonneg (frobSq (matLog A))
  have hv' := Real.sqrt_nonneg (sqNorm v)
  have hlog : 2 * |Real.log r| ≤ s := by
    linarith only [hs, hf', hv']
  have hlog' : |Real.log r| ≤ 1 := by
    linarith only [hlog, hs']
  have hF : frobSq (matLog A) ≤ s ^ 2 := by
    rw [← Real.sq_sqrt hf]
    exact pow_le_pow_left₀ hf' (by linarith [abs_nonneg (Real.log r)]) 2
  have hV : sqNorm v ≤ s ^ 2 := by
    rw [← Real.sq_sqrt hv]
    exact pow_le_pow_left₀ hv' (by linarith [abs_nonneg (Real.log r)]) 2
  constructor
  · have h := Real.abs_exp_sub_one_le hlog'
    rw [Real.exp_log hr] at h
    exact h.trans hlog
  · have h1 : frobSq (matLog A) ≤ (1 : ℝ) ^ 2 := by
      have hs0 : 0 ≤ s := by linarith [abs_nonneg (Real.log r)]
      exact hF.trans (pow_le_pow_left₀ hs0 hs' _)
    have h := trace_sub_logdet_le hA (Real.one_le_exp zero_le_one)
      (quad_le_exp hA zero_le_one h1)
    rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, hd,
      Real.log_pow, Nat.cast_ofNat] at h
    linarith only [h, hF, hV, mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hf]

-- The first-order terms from the covariance and the volume cancel.
private lemma tvBall_cancel {r s z : ℝ} (hr : 0 < r) (hs : s ≤ 1)
    (h : |r - 1| ≤ s) (hz : z - 2 * Real.log r ≤ 4 * s ^ 2) :
    2 - r * (2 - z) ≤ 10 * s ^ 2 := by
  have hr2 : r ≤ 2 := by
    linarith only [le_abs_self (r - 1), h, hs]
  have hsq := pow_le_pow_left₀ (abs_nonneg (r - 1)) h 2
  rw [sq_abs] at hsq
  have ha := mul_le_mul_of_nonneg_left hz hr.le
  have hb := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr) hr.le
  have hc := mul_le_mul_of_nonneg_right hr2 (sq_nonneg s)
  linarith only [ha, hb, hc, hsq]

private lemma tvBall_finish {d s r z : ℝ} (hd : 0 ≤ d) (hs : 0 ≤ s)
    (h : |r - 1| ≤ s) (hz : 2 - r * (2 - z) ≤ 10 * s ^ 2)
    (hb : d / 2 * d ≤ 2 - r * (2 - z) + (d / 2) ^ 2 + d / 2 * |r - 1|) :
    d ≤ 10 * s := by
  refine le_of_sq_le_sq ?_ (by positivity)
  linarith only [hb, hz, mul_le_mul_of_nonneg_left h hd,
    sq_nonneg (d / 2 - s), sq_nonneg s]

/-- An ellipsoid near normal position is close to the ball of covariance one, with a constant
that does not depend on the dimension. -/
theorem tv_ellipsoid_ball : ∃ C : ℝ, 0 < C ∧ ∀ (m : ℕ) (E : Set (Vec m)), Ellipsoid E →
    tv (unif E) (unif (stdBall m)) ≤ C * (eLen (mean (unif E)) +
      Real.sqrt (frobSq (matLog (cov (unif E)))) + |(matLog (cov (unif E))).trace|) := by
  refine ⟨10, by norm_num, ?_⟩
  intro n E hE
  obtain ⟨hb, hc, r, hr, hv, hd⟩ := tvBall_parameters hE
  let A := cov (unif E)
  let v := mean (unif E)
  let s := eLen v + Real.sqrt (frobSq (matLog A)) + |(matLog A).trace|
  let d := tv (unif (stdBall n)) (unif E)
  rw [tv_comm]
  change d ≤ 10 * s
  have hd0 : 0 ≤ d := tv_nonneg _ _
  have hd1 : d ≤ 1 := tv_unif_le_one (tvBall_body n) hb
  by_cases hs : s ≤ 1
  · obtain ⟨hr', hz⟩ := tvBall_small hc v hr hd (s := s) rfl hs
    have hs0 : 0 ≤ s := (abs_nonneg (r - 1)).trans hr'
    let z := A.trace - (n : ℝ) + sqNorm v
    have hz' : z - 2 * Real.log r ≤ 4 * s ^ 2 := by
      change A.trace - (n : ℝ) - 2 * Real.log r + sqNorm v ≤ 4 * s ^ 2 at hz
      dsimp only [z]
      linarith only [hz]
    apply tvBall_finish hd0 hs0 hr' (tvBall_cancel hr hs hr' hz')
    have h := tvBall_bound hb hr hv (t := d / 2) (by positivity) (by linarith)
    have he : (n : ℝ) + 2 - ((cov (unif E)).trace + sqNorm (mean (unif E))) =
        2 - z := by
      dsimp only [z, A, v]
      ring
    rw [he] at h
    exact h
  · linarith only [lt_of_not_ge hs, hd1]

end CubeMarginal
