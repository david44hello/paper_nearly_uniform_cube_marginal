-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.TvBasic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

section

variable {m : ℕ}

local notation "J₀" => Icc (-Real.sqrt 3) (Real.sqrt 3)
local notation "Q₀" => (Set.pi Set.univ (fun _ : Fin m => J₀) : Set (Vec m))

private lemma cubeAxes_ends : -Real.sqrt 3 ≤ Real.sqrt 3 :=
  neg_le_self (Real.sqrt_nonneg _)

private lemma cubeAxes_width : 0 < volume.real J₀ := by
  rw [Real.volume_real_Icc_of_le cubeAxes_ends]
  have h : 0 < Real.sqrt 3 := by positivity
  linarith

private lemma cubeAxes_pi :
    {x : Vec m | ∀ i, |x i| ≤ Real.sqrt 3} = Q₀ := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]

private lemma cubeAxes_compactQ : IsCompact Q₀ := by
  exact isCompact_univ_pi fun _ => isCompact_Icc

private lemma cubeAxes_volumeQ :
    volume.real Q₀ = ∏ _ : Fin m, volume.real J₀ := by
  simp only [Measure.real_def, volume_pi_pi, ENNReal.toReal_prod]

private lemma cubeAxes_posQ : 0 < volume.real Q₀ := by
  rw [cubeAxes_volumeQ]
  exact Finset.prod_pos fun _ _ => cubeAxes_width

private lemma cubeAxes_unif {B : Set (Vec m)} (hB : IsCompact B)
    (f : Vec m → ℝ) :
    (∫ x, f x * unif B x) = (∫ x in B, f x) * (volume.real B)⁻¹ := by
  have he : (fun x => f x * unif B x) =
      B.indicator (fun x => f x * (volume.real B)⁻¹) := by
    funext x
    by_cases hx : x ∈ B
    · rw [unif, Set.indicator_of_mem hx, Set.indicator_of_mem hx]
    · rw [unif, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
  rw [he, integral_indicator hB.measurableSet, integral_mul_const]

private lemma cubeAxes_sum {B : Set (Vec m)} (hB : IsCompact B)
    {ι : Type} [Fintype ι] (f : ι → Vec m → ℝ) (hf : ∀ i, Continuous (f i)) :
    (∫ x, (∑ i, f i x) * unif B x) =
      ∑ i, ∫ x, f i x * unif B x := by
  simp_rw [cubeAxes_unif hB]
  rw [integral_finsetSum Finset.univ (f := f)
    (fun i _ => (hf i).continuousOn.integrableOn_compact hB), Finset.sum_mul]

private lemma cubeAxes_scalar (B : Set (Vec m)) (c : ℝ) (f : Vec m → ℝ) :
    (∫ x, c * f x * unif B x) = c * ∫ x, f x * unif B x := by
  simp only [mul_assoc c, integral_const_mul]

private lemma cubeAxes_product (f : Fin m → ℝ → ℝ) :
    (∫ x : Vec m, (∏ i, f i (x i)) * unif Q₀ x) =
      ∏ i, (∫ t in J₀, f i t) * (volume.real J₀)⁻¹ := by
  rw [cubeAxes_unif cubeAxes_compactQ, cubeAxes_volumeQ,
    volume_pi, Measure.restrict_pi_pi]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib]
  exact congrArg (fun z : ℝ => z * (∏ _ : Fin m, volume.real J₀)⁻¹)
    (integral_fintype_prod_eq_prod (𝕜 := ℝ) (E := fun _ : Fin m => ℝ)
      (μ := fun _ : Fin m => (volume : Measure ℝ).restrict J₀) f)

private lemma cubeAxes_intZero :
    (∫ _t in J₀, (1 : ℝ)) * (volume.real J₀)⁻¹ = 1 := by
  rw [setIntegral_const, smul_eq_mul, mul_one, mul_inv_cancel₀ cubeAxes_width.ne']

private lemma cubeAxes_intOne :
    (∫ t in J₀, t) * (volume.real J₀)⁻¹ = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le cubeAxes_ends,
    integral_id]
  ring

private lemma cubeAxes_intTwo :
    (∫ t in J₀, t * t) * (volume.real J₀)⁻¹ = 1 := by
  simp_rw [← sq]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le cubeAxes_ends,
    integral_pow, mul_inv_eq_iff_eq_mul₀ cubeAxes_width.ne',
    Real.volume_real_Icc_of_le cubeAxes_ends]
  linear_combination (2 / 3 * Real.sqrt 3) *
    Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

private lemma cubeAxes_intFour :
    (∫ t in J₀, t * t * t * t) * (volume.real J₀)⁻¹ = 9 / 5 := by
  have he (t : ℝ) : t * t * t * t = t ^ 4 := by ring
  simp_rw [he]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le cubeAxes_ends,
    integral_pow, mul_inv_eq_iff_eq_mul₀ cubeAxes_width.ne',
    Real.volume_real_Icc_of_le cubeAxes_ends]
  linear_combination (2 / 5 * Real.sqrt 3 * ((Real.sqrt 3) ^ 2 + 3)) *
    Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)

private lemma cubeAxes_coordZero (i : Fin m) :
    (∫ x : Vec m, x i * unif Q₀ x) = 0 := by
  have h := cubeAxes_product (m := m) (fun s t => if s = i then t else 1)
  simp only [Fintype.prod_ite_eq'] at h
  rw [h]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp only [eq_self, ite_true, cubeAxes_intOne]

private lemma cubeAxes_factor (i j k l : Fin m) :
    (∫ x : Vec m, x i * x j * x k * x l * unif Q₀ x) =
      ∏ s : Fin m, (∫ t in J₀,
        (if s = i then t else 1) * (if s = j then t else 1) *
        (if s = k then t else 1) * (if s = l then t else 1)) *
          (volume.real J₀)⁻¹ := by
  refine Eq.trans ?_ (cubeAxes_product (m := m) (fun s t =>
    (if s = i then t else 1) * (if s = j then t else 1) *
    (if s = k then t else 1) * (if s = l then t else 1)))
  simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq']

private lemma cubeAxes_pair (i j : Fin m) :
    (∫ x : Vec m, x i * x i * x j * x j * unif Q₀ x) =
      if i = j then 9 / 5 else 1 := by
  rw [cubeAxes_factor]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
    · simp only [eq_self, ite_true, cubeAxes_intFour]
    · intro s _ hs
      simp only [if_neg hs, one_mul, cubeAxes_intZero]
  · rw [if_neg hij]
    refine Finset.prod_eq_one fun s _ => ?_
    by_cases hsi : s = i
    · subst s
      simp only [eq_self, ite_true, if_neg hij, mul_one, cubeAxes_intTwo]
    · by_cases hsj : s = j
      · subst s
        simp only [if_neg hsi, eq_self, ite_true, one_mul, cubeAxes_intTwo]
      · simp only [if_neg hsi, if_neg hsj, one_mul, cubeAxes_intZero]

private lemma cubeAxes_double (i j k : Fin m) :
    (∫ x : Vec m, x i * x i * x j * x k * unif Q₀ x) =
      if k = j then (if i = j then 9 / 5 else 1) else 0 := by
  by_cases hkj : k = j
  · subst k
    rw [if_pos rfl, cubeAxes_pair]
  · rw [if_neg hkj, cubeAxes_factor]
    by_cases hji : j = i
    · subst j
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp only [if_neg hkj, eq_self, ite_true, one_mul, cubeAxes_intOne]
    · refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp only [if_neg hji, eq_self, ite_true, if_neg (Ne.symm hkj),
        one_mul, mul_one, cubeAxes_intOne]

set_option maxHeartbeats 800000 in
private lemma cubeAxes_coords (i j k l : Fin m) :
    (∫ x : Vec m, x i * x j * x k * x l * unif Q₀ x) =
      (if k = l then (if j = i then 1 else 0) else 0) +
      (if k = i then (if j = l then 1 else 0) else 0) +
      (if k = j then (if i = l then 1 else 0) else 0) -
      (if k = l then (if j = l then (if i = l then 6 / 5 else 0)
        else 0) else 0) := by
  by_cases hki : k = i
  · subst k
    have he : (∫ x : Vec m, x i * x j * x i * x l * unif Q₀ x) =
        ∫ x : Vec m, x i * x i * x j * x l * unif Q₀ x := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      ring
    rw [he, cubeAxes_double]
    by_cases hij : i = j
    · subst j
      by_cases hil : i = l
      · subst l
        norm_num
      · simp [hil, Ne.symm hil]
    · by_cases hjl : j = l
      · subst l
        simp [hij, Ne.symm hij]
      · simp [hij, Ne.symm hij, hjl, Ne.symm hjl]
  by_cases hkj : k = j
  · subst k
    have he : (∫ x : Vec m, x i * x j * x j * x l * unif Q₀ x) =
        ∫ x : Vec m, x j * x j * x i * x l * unif Q₀ x := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      ring
    rw [he, cubeAxes_double]
    by_cases hil : i = l
    · subst l
      simp [hki]
    · simp [hki, hil, Ne.symm hil]
  by_cases hkl : k = l
  · subst k
    have he : (∫ x : Vec m, x i * x j * x l * x l * unif Q₀ x) =
        ∫ x : Vec m, x l * x l * x i * x j * unif Q₀ x := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      ring
    rw [he, cubeAxes_double]
    simp [hki, hkj, Ne.symm hkj]
  · simp only [if_neg hki, if_neg hkj, if_neg hkl, add_zero, sub_zero]
    rw [cubeAxes_factor]
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp only [if_neg hki, if_neg hkj, eq_self, ite_true, if_neg hkl,
      one_mul, mul_one, cubeAxes_intOne]

private lemma cubeAxes_coordCube (a : Vec m) (i : Fin m) :
    (∫ x : Vec m, x i ^ 3 * (∑ j, a j * x j) * unif Q₀ x) =
      9 / 5 * a i := by
  have he (x : Vec m) :
      x i ^ 3 * (∑ j, a j * x j) =
        ∑ j, a j * (x i * x i * x i * x j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [he]
  rw [cubeAxes_sum cubeAxes_compactQ
    (fun j x => a j * (x i * x i * x i * x j)) (by intro j; fun_prop)]
  simp only [cubeAxes_scalar, cubeAxes_double, eq_self, ite_true,
    mul_ite, mul_zero, Fintype.sum_ite_eq']
  ring

private lemma cubeAxes_expand (a : Vec m) (l : Fin m) (x : Vec m) :
    (∑ i, a i * x i) ^ 3 * x l =
      ∑ i, ∑ j, ∑ k, (a i * a j * a k) * (x i * x j * x k * x l) := by
  have hc (z : ℝ) : z ^ 3 = z * z * z := by ring
  rw [hc]
  simp only [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma cubeAxes_tripleSum (f : Fin m → Fin m → Fin m → Vec m → ℝ)
    (hf : ∀ i j k, Continuous (f i j k)) :
    (∫ x : Vec m, (∑ i, ∑ j, ∑ k, f i j k x) * unif Q₀ x) =
      ∑ i, ∑ j, ∑ k, ∫ x : Vec m, f i j k x * unif Q₀ x := by
  rw [cubeAxes_sum cubeAxes_compactQ (fun i x => ∑ j, ∑ k, f i j k x)
    (fun i => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => hf i j k)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [cubeAxes_sum cubeAxes_compactQ (fun j x => ∑ k, f i j k x)
    (fun j => continuous_finsetSum _ fun k _ => hf i j k)]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact cubeAxes_sum cubeAxes_compactQ (f i j) (hf i j)

set_option maxHeartbeats 800000 in
private lemma cubeAxes_collapse (a : Vec m) (ha : ∑ i, a i ^ 2 = 1)
    (l : Fin m) :
    (∑ i, ∑ j, ∑ k, (a i * a j * a k) *
      (∫ x : Vec m, x i * x j * x k * x l * unif Q₀ x)) =
        3 * a l - 6 / 5 * a l ^ 3 := by
  have h₁ : (∑ i, a i * a i * a l) = a l := by
    rw [← Finset.sum_mul]
    simp only [← sq, ha, one_mul]
  have h₂ : (∑ i, a i * a l * a i) = a l := by
    refine Eq.trans ?_ h₁
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have h₃ : (∑ i, a l * a i * a i) = a l := by
    refine Eq.trans ?_ h₁
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp only [cubeAxes_coords, mul_add, mul_sub, mul_ite, mul_zero, mul_one,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Fintype.sum_ite_eq',
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  rw [h₁, h₂, h₃]
  ring

private lemma cubeAxes_linearCube (a : Vec m) (ha : ∑ i, a i ^ 2 = 1)
    (l : Fin m) :
    (∫ x : Vec m, (∑ i, a i * x i) ^ 3 * x l * unif Q₀ x) =
      3 * a l - 6 / 5 * a l ^ 3 := by
  simp_rw [cubeAxes_expand a l]
  rw [cubeAxes_tripleSum
    (fun i j k x => (a i * a j * a k) * (x i * x j * x k * x l))
    (by intro i j k; fun_prop)]
  simp_rw [cubeAxes_scalar]
  exact cubeAxes_collapse a ha l

private lemma cubeAxes_left {A : Mat m}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    A.transpose * A = 1 := by
  simpa only [Matrix.mem_orthogonalGroup_iff'] using hA

private lemma cubeAxes_right {A : Mat m}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    A * A.transpose = 1 := by
  simpa only [Matrix.mem_orthogonalGroup_iff] using hA

private lemma cubeAxes_det {A : Mat m}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    |A.det| = 1 := by
  have h := congrArg Matrix.det (cubeAxes_left hA)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, one_pow, sq]
  exact h

private lemma cubeAxes_compact (A : Mat m) : IsCompact (stdCube A) := by
  rw [stdCube, cubeAxes_pi]
  change IsCompact ((Matrix.toLin' A) '' Q₀)
  exact cubeAxes_compactQ.image (Matrix.toLin' A).continuous_of_finiteDimensional

private lemma cubeAxes_change {A : Mat m}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ) (f : Vec m → ℝ) :
    (∫ y in stdCube A, f y) = ∫ x in Q₀, f (A.mulVec x) := by
  let L : Vec m →L[ℝ] Vec m :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' A)
  have hd : ∀ x ∈ Q₀,
      HasFDerivWithinAt (fun z => A.mulVec z) L Q₀ x := by
    intro x _
    exact L.hasFDerivAt.hasFDerivWithinAt
  have hi : Function.Injective (fun x => A.mulVec x) := by
    intro x y h
    have e := congrArg A.transpose.mulVec h
    simpa only [Matrix.mulVec_mulVec, cubeAxes_left hA, Matrix.one_mulVec] using e
  have hdet : |L.det| = 1 := by
    change |LinearMap.det (Matrix.toLin' A)| = 1
    rw [LinearMap.det_toLin', cubeAxes_det hA]
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume
    (cubeAxes_compactQ (m := m)).measurableSet hd hi.injOn f
  simpa only [stdCube, cubeAxes_pi, hdet, one_smul] using h

private lemma cubeAxes_volume {A : Mat m}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    volume.real (stdCube A) = volume.real Q₀ := by
  simpa only [setIntegral_const, smul_eq_mul, mul_one] using
    cubeAxes_change hA (fun _ => 1)

private lemma cubeAxes_rotate {A : Mat m}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ) (f : Vec m → ℝ) :
    (∫ y, f y * unif (stdCube A) y) =
      ∫ x : Vec m, f (A.mulVec x) * unif Q₀ x := by
  rw [cubeAxes_unif (cubeAxes_compact A), cubeAxes_unif cubeAxes_compactQ,
    cubeAxes_change hA, cubeAxes_volume hA]

private lemma cubeAxes_mean {A : Mat m}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    mean (unif (stdCube A)) = 0 := by
  funext i
  change (∫ y : Vec m, y i * unif (stdCube A) y) = 0
  rw [cubeAxes_rotate hA (fun y => y i)]
  simp only [Matrix.mulVec_apply_eq_sum]
  rw [cubeAxes_sum cubeAxes_compactQ (fun j x => A i j * x j)
    (by intro j; fun_prop)]
  simp only [cubeAxes_scalar, cubeAxes_coordZero, mul_zero, Finset.sum_const_zero]

private lemma cubeAxes_rowSq {A : Mat m} (h : A * A.transpose = 1)
    (i : Fin m) : ∑ j, A i j ^ 2 = 1 := by
  have e := congrArg (fun M : Mat m => M i i) h
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using e

private lemma cubeAxes_cross {A B : Mat m}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin m) ℝ) (i : Fin m) :
    ∑ j, (A.transpose * B) i j ^ 2 = 1 := by
  apply cubeAxes_rowSq
  rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc B, cubeAxes_right hB, Matrix.one_mul, cubeAxes_left hA]

private lemma cubeAxes_entryBound (a : Vec m) (ha : ∑ i, a i ^ 2 = 1)
    (i : Fin m) : |a i| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, ← ha]
  exact Finset.single_le_sum (f := fun j => a j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private lemma cubeAxes_column {A : Mat m}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ) (i j : Fin m) :
    |A.transpose i j| ≤ 1 := by
  apply cubeAxes_entryBound (A.transpose i) _ j
  apply cubeAxes_rowSq
  rw [Matrix.transpose_transpose, cubeAxes_left hA]

private lemma cubeAxes_coordLen {n : ℕ} (v : Vec n) (i : Fin n) :
    |v i| ≤ eLen v := by
  unfold eLen sqNorm
  rw [← sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _), sq_abs,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact Finset.single_le_sum (f := fun j => v j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private lemma cubeAxes_contract {B : Set (Vec m)} (hB : IsCompact B)
    (hm : mean (unif B) = 0) (w : Fin 4 → Vec m) :
    (∫ x : Vec m, (∏ k, ∑ j, w k j * x j) * unif B x) =
      ∑ p : Fin 4 → Fin m, (∏ k, w k (p k)) * fourth B (finFunctionFinEquiv p) := by
  have he (x : Vec m) :
      (∏ k, ∑ j, w k j * x j) =
        ∑ p : Fin 4 → Fin m, (∏ k, w k (p k)) * (∏ k, x (p k)) := by
    rw [Fintype.prod_sum (fun (k : Fin 4) (j : Fin m) => w k j * x j)]
    simp only [Finset.prod_mul_distrib]
  simp_rw [he]
  rw [cubeAxes_sum hB
    (fun (p : Fin 4 → Fin m) x => (∏ k, w k (p k)) * (∏ k, x (p k)))
    (by intro p; fun_prop)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [cubeAxes_scalar]
  simp only [fourth, hm, Equiv.symm_apply_apply, Pi.zero_apply, sub_zero]

private lemma cubeAxes_contractBound {A B : Set (Vec m)}
    (hA : IsCompact A) (hB : IsCompact B)
    (hmA : mean (unif A) = 0) (hmB : mean (unif B) = 0)
    (w : Fin 4 → Vec m) (hw : ∀ k j, |w k j| ≤ 1) :
    |(∫ x : Vec m, (∏ k, ∑ j, w k j * x j) * unif A x) -
      (∫ x : Vec m, (∏ k, ∑ j, w k j * x j) * unif B x)| ≤
        (m : ℝ) ^ 4 * eLen (fourth A - fourth B) := by
  rw [cubeAxes_contract hA hmA w, cubeAxes_contract hB hmB w,
    ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _p : Fin 4 → Fin m, eLen (fourth A - fourth B) := by
      refine Finset.sum_le_sum fun p _ => ?_
      rw [← mul_sub, abs_mul, Finset.abs_prod]
      have hp : (∏ k, |w k (p k)|) ≤ 1 :=
        Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun k _ => hw k (p k))
      exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans
        (cubeAxes_coordLen (fourth A - fourth B) (finFunctionFinEquiv p))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

private lemma cubeAxes_mixedA {A B : Mat m}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ) (i j : Fin m) :
    (∫ y : Vec m, (A.transpose.mulVec y i) ^ 3 * B.transpose.mulVec y j *
      unif (stdCube A) y) = 9 / 5 * (A.transpose * B) i j := by
  rw [cubeAxes_rotate hA
    (fun y => (A.transpose.mulVec y i) ^ 3 * B.transpose.mulVec y j)]
  simp only [Matrix.mulVec_mulVec, cubeAxes_left hA, Matrix.one_mulVec]
  have hc : (B.transpose * A) j i = (A.transpose * B) i j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [← hc]
  exact cubeAxes_coordCube ((B.transpose * A) j) i

private lemma cubeAxes_mixedB {A B : Mat m}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin m) ℝ) (i j : Fin m) :
    (∫ y : Vec m, (A.transpose.mulVec y i) ^ 3 * B.transpose.mulVec y j *
      unif (stdCube B) y) =
        3 * (A.transpose * B) i j - 6 / 5 * (A.transpose * B) i j ^ 3 := by
  rw [cubeAxes_rotate hB
    (fun y => (A.transpose.mulVec y i) ^ 3 * B.transpose.mulVec y j)]
  simp only [Matrix.mulVec_mulVec, cubeAxes_left hB, Matrix.one_mulVec]
  exact cubeAxes_linearCube ((A.transpose * B) i) (cubeAxes_cross hA hB i) j

-- Testing against three copies of one axis and one copy of the other
-- gives a bound on the excess of each absolute entry over its square.
private lemma cubeAxes_scalarBound (c D : ℝ) (hc : |c| ≤ 1)
    (h : |9 / 5 * c - (3 * c - 6 / 5 * c ^ 3)| ≤ D) :
    |c| ≤ c ^ 2 + D := by
  have hD : 0 ≤ D := (abs_nonneg _).trans h
  obtain ⟨hl, hu⟩ := abs_le.mp h
  rcases le_total c 0 with hn | hp
  · rw [abs_of_nonpos hn] at hc ⊢
    have he : -c * c ^ 2 ≤ c ^ 2 := mul_le_of_le_one_left (sq_nonneg c) hc
    linarith only [hu, he, hD]
  · rw [abs_of_nonneg hp] at hc ⊢
    have he : c * c ^ 2 ≤ c ^ 2 := mul_le_of_le_one_left (sq_nonneg c) hc
    linarith only [hl, he, hD]

private lemma cubeAxes_entry {A B : Mat m}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin m) ℝ) (i j : Fin m) :
    |(A.transpose * B) i j| ≤ (A.transpose * B) i j ^ 2 +
      (m : ℝ) ^ 4 * eLen (fourth (stdCube A) - fourth (stdCube B)) := by
  let w : Fin 4 → Vec m :=
    ![A.transpose i, A.transpose i, A.transpose i, B.transpose j]
  have hw : ∀ k s, |w k s| ≤ 1 := by
    intro k s
    fin_cases k
    · exact cubeAxes_column hA i s
    · exact cubeAxes_column hA i s
    · exact cubeAxes_column hA i s
    · exact cubeAxes_column hB j s
  have h := cubeAxes_contractBound (cubeAxes_compact A) (cubeAxes_compact B)
    (cubeAxes_mean hA) (cubeAxes_mean hB) w hw
  have he (y : Vec m) :
      (∏ k, ∑ s, w k s * y s) =
        (A.transpose.mulVec y i) ^ 3 * B.transpose.mulVec y j := by
    rw [Fin.prod_univ_four]
    change A.transpose.mulVec y i * A.transpose.mulVec y i *
      A.transpose.mulVec y i * B.transpose.mulVec y j = _
    ring
  simp_rw [he] at h
  rw [cubeAxes_mixedA hA i j, cubeAxes_mixedB hA hB i j] at h
  exact cubeAxes_scalarBound _ _
    (cubeAxes_entryBound ((A.transpose * B) i) (cubeAxes_cross hA hB i) j) h

private lemma cubeAxes_rowBound {A B : Mat m}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hB : B ∈ Matrix.orthogonalGroup (Fin m) ℝ) (i : Fin m) :
    ∑ j, |(A.transpose * B) i j| ≤
      1 + (m : ℝ) * ((m : ℝ) ^ 4 *
        eLen (fourth (stdCube A) - fourth (stdCube B))) := by
  calc
    _ ≤ ∑ j, ((A.transpose * B) i j ^ 2 +
        (m : ℝ) ^ 4 * eLen (fourth (stdCube A) - fourth (stdCube B))) :=
      Finset.sum_le_sum fun j _ => cubeAxes_entry hA hB i j
    _ = _ := by
      rw [Finset.sum_add_distrib, cubeAxes_cross hA hB i,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

private lemma cubeAxes_inclusion {A B : Mat m}
    (hA : A ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ i, ∑ j, |(A.transpose * B) i j| ≤ 1 + d) :
    (1 + d)⁻¹ • stdCube B ⊆ stdCube A := by
  rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  refine ⟨(1 + d)⁻¹ • (A.transpose * B).mulVec x, ?_, ?_⟩
  · intro i
    rw [Pi.smul_apply, smul_eq_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (1 + d)⁻¹),
      inv_mul_le_iff₀ (by positivity : 0 < 1 + d), Matrix.mulVec_apply_eq_sum]
    calc
      _ ≤ ∑ j, |(A.transpose * B) i j * x j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |(A.transpose * B) i j| * Real.sqrt 3 := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hx j) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (h i) (Real.sqrt_nonneg _)
  · change A.mulVec ((1 + d)⁻¹ • (A.transpose * B).mulVec x) =
        (1 + d)⁻¹ • B.mulVec x
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      cubeAxes_right hA, Matrix.one_mul]

private lemma cubeAxes_selfInclusion {B : Mat m}
    (hB : B ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    {d : ℝ} (hd : 0 ≤ d) :
    (1 + d)⁻¹ • stdCube B ⊆ stdCube B := by
  apply cubeAxes_inclusion hB hd
  intro i
  rw [cubeAxes_left hB, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [Matrix.one_apply_eq, abs_one]
    linarith
  · intro j _ hj
    rw [Matrix.one_apply_ne hj.symm, abs_zero]

private lemma cubeAxes_mass {B : Set (Vec m)} (hB : IsCompact B)
    (hp : 0 < volume.real B) :
    (∫ x, unif B x) = 1 := by
  rw [unif, integral_indicator_const _ hB.measurableSet, smul_eq_mul,
    mul_inv_cancel₀ hp.ne']

private lemma cubeAxes_nonneg (B : Set (Vec m)) (x : Vec m) :
    0 ≤ unif B x := by
  unfold unif
  exact Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr measureReal_nonneg) x

private lemma cubeAxes_overlap {f g p : Vec m → ℝ}
    (hf : (∫ x, f x) = 1) (hg : (∫ x, g x) = 1)
    (hp : ∀ x, 0 ≤ p x) (hle : ∀ x, p x ≤ min (f x) (g x)) :
    tv f g ≤ 1 - ∫ x, p x := by
  have fi := integrable_of_integral_eq_one hf
  have gi := integrable_of_integral_eq_one hg
  have mi : Integrable (fun x => min (f x) (g x)) := fi.inf gi
  have hi : (∫ x, p x) ≤ ∫ x, min (f x) (g x) :=
    integral_mono_of_nonneg (ae_of_all _ hp) mi (ae_of_all _ hle)
  have he : (fun x => |f x - g x|) =
      fun x => f x + g x - 2 * min (f x) (g x) := by
    funext x
    rcases le_total (f x) (g x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have si : Integrable (fun x => f x + g x) := fi.add gi
  rw [tv, he, integral_sub si (mi.const_mul _), integral_add fi gi,
    integral_const_mul, hf, hg]
  linarith

private lemma cubeAxes_smulVolume (B : Set (Vec m)) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (r • B) = r ^ m * volume.real B := by
  have hd : Module.finrank ℝ (Vec m) = m := by
    simp [Vec, Module.finrank_pi]
  simp only [Measure.real_def, Measure.addHaar_smul_of_nonneg volume hr B, hd,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr m)]

private lemma cubeAxes_tv {A B : Set (Vec m)}
    (hA : IsCompact A) (hB : IsCompact B)
    (hv : volume.real A = volume.real B) (hpos : 0 < volume.real B)
    {r : ℝ} (hr : 0 ≤ r) (ha : r • B ⊆ A) (hb : r • B ⊆ B) :
    tv (unif A) (unif B) ≤ 1 - r ^ m := by
  let p : Vec m → ℝ := (r • B).indicator (fun _ => (volume.real B)⁻¹)
  have hp : ∀ x, 0 ≤ p x := by
    intro x
    exact Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr hpos.le) x
  have hle : ∀ x, p x ≤ min (unif A x) (unif B x) := by
    intro x
    by_cases hx : x ∈ r • B
    · simp only [p, unif, Set.indicator_of_mem hx, Set.indicator_of_mem (ha hx),
        Set.indicator_of_mem (hb hx), hv, min_self, le_refl]
    · have he : p x = 0 := Set.indicator_of_notMem hx _
      rw [he]
      exact le_min (cubeAxes_nonneg A x) (cubeAxes_nonneg B x)
  have hi : (∫ x, p x) = r ^ m := by
    unfold p
    rw [integral_indicator_const _ (hB.smul r).measurableSet, smul_eq_mul,
      cubeAxes_smulVolume B hr, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
  have hpa : 0 < volume.real A := hv.symm ▸ hpos
  have h := cubeAxes_overlap (cubeAxes_mass hA hpa) (cubeAxes_mass hB hpos) hp hle
  rw [hi] at h
  exact h

private lemma cubeAxes_power (m : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    1 - ((1 + d)⁻¹) ^ m ≤ (m : ℝ) * d := by
  have hr : 0 ≤ (1 + d)⁻¹ := by positivity
  have hs : 1 - d ≤ (1 + d)⁻¹ := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1 + d)
    rw [mul_inv_cancel₀ (by positivity : 1 + d ≠ 0)]
    nlinarith [sq_nonneg d]
  have hp := one_add_mul_sub_le_pow
    (show -1 ≤ (1 + d)⁻¹ by linarith) m
  have hm : 0 ≤ (m : ℝ) := by positivity
  linarith only [hp, mul_le_mul_of_nonneg_left hs hm]

end

/-- The fourth moments determine the axes of a cube, with a linear bound. -/
theorem cube_axes (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ O₁ O₂ : Mat m,
    O₁ ∈ Matrix.orthogonalGroup (Fin m) ℝ → O₂ ∈ Matrix.orthogonalGroup (Fin m) ℝ →
      tv (unif (stdCube O₁)) (unif (stdCube O₂)) ≤
        C * eLen (fourth (stdCube O₁) - fourth (stdCube O₂)) := by
  refine ⟨(m : ℝ) ^ 6 + 1, by positivity, ?_⟩
  intro A B hA hB
  let e := eLen (fourth (stdCube A) - fourth (stdCube B))
  let d := (m : ℝ) * ((m : ℝ) ^ 4 * e)
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have hd : 0 ≤ d := by
    unfold d
    positivity
  have hv : volume.real (stdCube A) = volume.real (stdCube B) :=
    (cubeAxes_volume hA).trans (cubeAxes_volume hB).symm
  have hp : 0 < volume.real (stdCube B) := by
    rw [cubeAxes_volume hB]
    exact cubeAxes_posQ
  have ha : (1 + d)⁻¹ • stdCube B ⊆ stdCube A :=
    cubeAxes_inclusion hA hd (cubeAxes_rowBound hA hB)
  have hb : (1 + d)⁻¹ • stdCube B ⊆ stdCube B :=
    cubeAxes_selfInclusion hB hd
  calc
    tv (unif (stdCube A)) (unif (stdCube B)) ≤ 1 - ((1 + d)⁻¹) ^ m :=
      cubeAxes_tv (cubeAxes_compact A) (cubeAxes_compact B) hv hp
        (by positivity) ha hb
    _ ≤ (m : ℝ) * d := cubeAxes_power m hd
    _ = (m : ℝ) ^ 6 * e := by
      unfold d
      ring
    _ ≤ ((m : ℝ) ^ 6 + 1) * e :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he

end CubeMarginal
