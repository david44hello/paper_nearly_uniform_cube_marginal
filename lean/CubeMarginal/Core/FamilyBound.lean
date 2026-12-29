-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.BlockLocal
public import CubeMarginal.Core.EllipsoidLocal
public import CubeMarginal.Core.BodyLocal
public import CubeMarginal.Core.Normalize

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

set_option maxHeartbeats 1200000

private lemma familyBound_cube_compact (d : ℕ) : IsCompact (cube d) := by
  have he : cube d = Icc (fun _ : Fin d => (-1 : ℝ)) (fun _ => (1 : ℝ)) := by
    ext x
    change (∀ i, |x i| ≤ 1) ↔ (∀ i, -1 ≤ x i) ∧ (∀ i, x i ≤ 1)
    simp only [abs_le, forall_and]
  rw [he]
  exact isCompact_Icc

private lemma familyBound_cube_volume (d : ℕ) :
    volume (cube d) = (2 : ℝ≥0∞) ^ d := by
  have he : cube d = Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1) := by
    ext x
    constructor
    · intro hx
      exact fun i _ => abs_le.mp (hx i)
    · intro hx i
      exact abs_le.mpr (hx i (Set.mem_univ i))
  rw [he]
  change (Measure.pi (fun _ : Fin d => (volume : Measure ℝ)))
    (Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1)) = _
  rw [Measure.pi_pi]
  norm_num [Real.volume_Icc]

private lemma familyBound_prob (d : ℕ) : IsProbabilityMeasure (cubeProb d) := by
  constructor
  rw [cubeProb, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, familyBound_cube_volume]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

private lemma familyBound_subset {d : ℕ} {r : ℝ} (hr : 1 < r) :
    cube d ⊆ box d r := by
  intro x hx i
  exact lt_of_le_of_lt (hx i) hr

private lemma familyBound_ae {d : ℕ} {r : ℝ} (hr : 1 < r) :
    ∀ᵐ x ∂cubeProb d, x ∈ box d r := by
  have h : ∀ᵐ x ∂volume.restrict (cube d), x ∈ box d r :=
    (ae_restrict_mem (familyBound_cube_compact d).measurableSet).mono
      (fun _ hx => familyBound_subset hr hx)
  rw [ae_iff] at h
  rw [ae_iff, cubeProb, Measure.smul_apply, h, smul_zero]

private lemma familyBound_integrable {d : ℕ} {r : ℝ} {f : Vec d → ℝ}
    (hr : 1 < r) (hf : ContinuousOn f (box d r)) :
    Integrable f (cubeProb d) := by
  have hi : Integrable f (volume.restrict (cube d)) :=
    (hf.mono (familyBound_subset hr)).integrableOn_compact (familyBound_cube_compact d)
  unfold cubeProb
  exact hi.smul_measure (by finiteness)

private lemma familyBound_center {d : ℕ} {r : ℝ} {f : Vec d → ℝ}
    (hr : 1 < r) (hf : ContinuousOn f (box d r)) :
    (∫ x, f x - (∫ y, f y ∂cubeProb d) ∂cubeProb d) = 0 := by
  letI := familyBound_prob d
  rw [integral_sub (familyBound_integrable hr hf) (integrable_const _)]
  simp

private lemma familyBound_odd {d : ℕ} {r : ℝ} (hr : 1 < r) (f : Vec d → ℝ)
    (hf : ∀ x ∈ box d r, f (-x) = -f x) :
    (∫ x, f x ∂cubeProb d) = 0 := by
  let g := (cube d).indicator f
  have hg : (fun x => g (-x)) = fun x => -g x := by
    funext x
    have hn : -x ∈ cube d ↔ x ∈ cube d := by
      simp [cube]
    by_cases hx : x ∈ cube d
    · simp only [g, indicator_of_mem hx, indicator_of_mem (hn.mpr hx)]
      exact hf x (familyBound_subset hr hx)
    · simp only [g, indicator_of_notMem hx, indicator_of_notMem (mt hn.mp hx), neg_zero]
  have hi : (∫ x, g (-x)) = ∫ x, g x := by
    rw [integral_neg_eq_self]
  rw [hg, integral_neg] at hi
  have hz : (∫ x, g x) = 0 := by linarith
  rw [cubeProb, integral_smul_measure,
    ← integral_indicator (familyBound_cube_compact d).measurableSet]
  change _ • (∫ x, g x) = 0
  rw [hz, smul_zero]

private lemma familyBound_slope_even {d : ℕ} {r : ℝ} (hr : 1 < r)
    (f : Vec d → ℝ) (hf : ∀ x ∈ box d r, f (-x) = f x) (i : Fin d) :
    slope f i = 0 := by
  have hz := familyBound_odd hr (fun x => x i * (1 - x i ^ 2) * f x) (by
    intro x hx
    simp only [Pi.neg_apply, hf x hx]
    ring)
  unfold slope
  rw [hz, mul_zero]

private lemma familyBound_concave_shift {d : ℕ} {D : Set (Vec d)}
    {f g : Vec d → ℝ} (hf : ConcaveOn ℝ D f) (k : ℝ)
    (he : ∀ x ∈ D, g x = f x + k) : ConcaveOn ℝ D g := by
  refine ⟨hf.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hm := hf.1 hx hy ha hb hab
  rw [he x hx, he y hy, he _ hm]
  calc
    a • (f x + k) + b • (f y + k) =
        a • f x + b • f y + (a + b) * k := by
          simp only [smul_eq_mul]
          ring
    _ ≤ f (a • x + b • y) + k := by
      rw [hab, one_mul]
      exact add_le_add_left (hf.2 hx hy ha hb hab) _

private lemma familyBound_sq_nonneg {m : ℕ} (v : Vec m) : 0 ≤ sqNorm v := by
  unfold sqNorm
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma familyBound_split {m n : ℕ} (v : Vec (m + n)) :
    sqNorm v = sqNorm (fun i : Fin m => v (Fin.castAdd n i)) +
      sqNorm (fun j : Fin n => v (Fin.natAdd m j)) := by
  unfold sqNorm
  rw [Fin.sum_univ_add]

private lemma familyBound_left {m n : ℕ} (v : Vec (m + n)) :
    eLen (fun i : Fin m => v (Fin.castAdd n i)) ≤ eLen v := by
  unfold eLen
  apply Real.sqrt_le_sqrt
  rw [familyBound_split v]
  exact le_add_of_nonneg_right (familyBound_sq_nonneg _)

private lemma familyBound_right {m n : ℕ} (v : Vec (m + n)) :
    eLen (fun j : Fin n => v (Fin.natAdd m j)) ≤ eLen v := by
  unfold eLen
  apply Real.sqrt_le_sqrt
  rw [familyBound_split v]
  exact le_add_of_nonneg_left (familyBound_sq_nonneg _)

private lemma familyBound_elen_cont {d m : ℕ} {D : Set (Vec d)}
    {f : Vec d → Vec m} (hf : ContinuousOn f D) :
    ContinuousOn (fun x => eLen (f x)) D := by
  have hc : Continuous (eLen (m := m)) := by
    unfold eLen sqNorm
    fun_prop
  exact hc.comp_continuousOn hf

private lemma familyBound_vec_cont {d m : ℕ} {r : ℝ}
    {F : Vec d → Set (Vec m)} (hr : 1 < r) (hF : MovingBody r F) (b : Prop) :
    ContinuousOn (secVec b F) (box d r) := by
  classical
  obtain ⟨_, _, hm, _, hf, _⟩ := moving_facts hr hF
  have ht : ContinuousOn
      (fun x => if b then fourth (F x) else (0 : Vec (m ^ 4))) (box d r) := by
    by_cases hb : b
    · simpa only [if_pos hb] using hf
    · simp only [if_neg hb]
      exact continuousOn_const
  apply continuousOn_pi.mpr
  intro j
  refine Fin.addCases ?_ ?_ j
  · intro i
    simp only [secVec, Fin.append_left]
    exact continuousOn_pi.mp hm i
  · intro i
    simp only [secVec, Fin.append_right]
    exact continuousOn_pi.mp ht i

private lemma familyBound_zero_tail {d m : ℕ} {b : Prop} (hb : ¬b)
    (F : Vec d → Set (Vec m)) (x y z : Vec d) :
    eLen (secVec b F x + secVec b F y - (2 : ℝ) • secVec b F z) =
      eLen (secMean F x + secMean F y - (2 : ℝ) • secMean F z) := by
  unfold eLen
  rw [familyBound_split]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, secVec, Fin.append_left,
    Fin.append_right, if_neg hb, Pi.zero_apply, smul_zero, add_zero, sub_zero]
  simp [sqNorm]

private lemma familyBound_raise {a b e t g k c : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hk : 0 < k) (hkc : k ≤ c)
    (h : a ≤ k * g ∧ b ≤ k * g ∧ e ≤ k * Real.exp (k * t) * g) :
    a ≤ c * g ∧ b ≤ c * g ∧ e ≤ c * Real.exp (c * t) * g := by
  have hg : 0 ≤ g := by
    by_contra! hn
    exact (not_lt_of_ge (ha.trans h.1)) (mul_neg_of_pos_of_neg hk hn)
  have hkg := mul_le_mul_of_nonneg_right hkc hg
  have hke : k * Real.exp (k * t) ≤ c * Real.exp (c * t) :=
    mul_le_mul hkc (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hkc ht))
      (Real.exp_pos _).le (hk.le.trans hkc)
  exact ⟨h.1.trans hkg, h.2.1.trans hkg,
    h.2.2.trans (mul_le_mul_of_nonneg_right hke hg)⟩

private lemma familyBound_near (r₀ : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ (d m : ℕ) (r : ℝ) (F : Vec d → Set (Vec m)),
      1 < r → MovingBody r F →
      ((∀ x ∈ box d r, Ellipsoid (F x)) ∨ m ≤ r₀) →
      ∀ x ∈ box d r, ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ box d r, ∀ b ∈ box d r,
        ‖a - x‖ < δ → ‖b - x‖ < δ →
          sqNorm (secLog F a - secLog F b) ≤ c * midGap (volLog F) a b ∧
          eLen (secLog F a + secLog F b - (2 : ℝ) • secLog F (mid (a, b))) ≤
            c * midGap (volLog F) a b ∧
          eLen (secVec (m ≤ r₀) F a + secVec (m ≤ r₀) F b -
            (2 : ℝ) • secVec (m ≤ r₀) F (mid (a, b))) ≤
            c * Real.exp (c * eLen (secLog F (mid (a, b)))) *
              midGap (volLog F) a b := by
  obtain ⟨c₁, hc₁, h₁⟩ := body_local r₀
  obtain ⟨c₂, hc₂, h₂⟩ := ellipsoid_local
  refine ⟨max c₁ c₂, lt_of_lt_of_le hc₁ (le_max_left _ _), ?_⟩
  intro d m r F hr hF hkind x hx
  by_cases hm : m ≤ r₀
  · obtain ⟨δ, hδ, hd⟩ := h₁ d m r F hm hr hF x hx
    refine ⟨δ, hδ, ?_⟩
    intro a ha b hb hax hbx
    apply familyBound_raise (familyBound_sq_nonneg _) (Real.sqrt_nonneg _)
      hc₁ (le_max_left _ _)
    simpa only [hm, eLen] using hd a ha b hb hax hbx
  · obtain ⟨δ, hδ, hd⟩ := h₂ d m r F hr hF (hkind.resolve_right hm) x hx
    refine ⟨δ, hδ, ?_⟩
    intro a ha b hb hax hbx
    rw [familyBound_zero_tail hm]
    exact familyBound_raise (familyBound_sq_nonneg _) (Real.sqrt_nonneg _)
      hc₂ (le_max_right _ _) (hd a ha b hb hax hbx)

private lemma familyBound_volume_pos {m : ℕ} {B : Set (Vec m)}
    (hB : ConvexBody B) : 0 < volume.real B := by
  have hv : 0 < volume B :=
    (hB.convex.addHaar_pos_iff_interior_nonempty (μ := volume)).mpr
      hB.interior_nonempty
  exact ENNReal.toReal_pos hv.ne' hB.compact.measure_lt_top.ne

private lemma familyBound_law {m : ℕ} {B : Set (Vec m)} (hB : ConvexBody B) :
    LogConcaveEntropy278.Law volume (unif B) ∧
      LogConcaveEntropy278.Affine.FiniteSecondMoments (unif B) := by
  have hv := familyBound_volume_pos hB
  have hm : (∫ x, unif B x) = 1 := by
    unfold unif
    rw [integral_indicator hB.compact.measurableSet, setIntegral_const, smul_eq_mul,
      mul_inv_cancel₀ hv.ne']
  have hn : ∀ x, 0 ≤ unif B x := by
    intro x
    by_cases hx : x ∈ B
    · simp only [unif, indicator_of_mem hx]
      exact inv_nonneg.mpr hv.le
    · simp [unif, hx]
  have hb : ∀ x, unif B x ≤ (volume.real B)⁻¹ := by
    intro x
    by_cases hx : x ∈ B
    · simp [unif, hx]
    · simp only [unif, indicator_of_notMem hx]
      exact inv_nonneg.mpr hv.le
  have h₂ : LogConcaveEntropy278.Affine.FiniteSecondMoments (unif B) := by
    intro i
    have he : (fun x => x i ^ 2 * unif B x) =
        B.indicator (fun x => x i ^ 2 * (volume.real B)⁻¹) := by
      funext x
      by_cases hx : x ∈ B <;> simp [unif, hx]
    rw [he, integrable_indicator_iff hB.compact.measurableSet]
    have hc : Continuous (fun x : Vec m => x i ^ 2 * (volume.real B)⁻¹) := by
      fun_prop
    exact hc.continuousOn.integrableOn_compact hB.compact
  exact ⟨LogConcaveEntropy278.Affine.law_of_bounded_finiteSecondMoments hn hm hb h₂, h₂⟩

private lemma familyBound_affine_image {m : ℕ} (A : Vec m ≃ₗ[ℝ] Vec m)
    (b : Vec m) {B : Set (Vec m)} (hB : IsCompact B) :
    volume.real ((fun x => A x + b) '' B) =
        volume.real B * |(A : Vec m →ₗ[ℝ] Vec m).det| ∧
    unif ((fun x => A x + b) '' B) =
        LogConcaveEntropy278.Affine.transform A b (unif B) := by
  let D := (fun x => A x + b) '' B
  let J := |(A : Vec m →ₗ[ℝ] Vec m).det|
  have hJ : J ≠ 0 := LogConcaveEntropy278.Affine.abs_det_ne_zero A
  have hD : IsCompact D := by
    exact hB.image (A.toContinuousLinearEquiv.continuous.add continuous_const)
  have hmem (y : Vec m) : A.symm (y - b) ∈ B ↔ y ∈ D := by
    constructor
    · intro hy
      exact ⟨A.symm (y - b), hy, by simp⟩
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
  have hi : LogConcaveEntropy278.Affine.transform A b
      (B.indicator fun _ => (1 : ℝ)) = D.indicator (fun _ => 1 / J) := by
    funext y
    by_cases hy : y ∈ D
    · simp only [LogConcaveEntropy278.Affine.transform, indicator_of_mem hy,
        indicator_of_mem ((hmem y).mpr hy), J]
    · simp only [LogConcaveEntropy278.Affine.transform, indicator_of_notMem hy,
        indicator_of_notMem (mt (hmem y).mp hy), zero_div]
  have he := LogConcaveEntropy278.Affine.integral_transform A b
    (B.indicator fun _ => (1 : ℝ))
  rw [hi, integral_indicator hD.measurableSet, integral_indicator hB.measurableSet,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one] at he
  have hv : volume.real D = volume.real B * J := by
    apply (div_eq_iff hJ).mp
    simpa only [one_div, div_eq_mul_inv, one_mul] using he
  refine ⟨hv, ?_⟩
  change unif D = _
  funext y
  by_cases hy : y ∈ D
  · simp only [unif, LogConcaveEntropy278.Affine.transform, indicator_of_mem hy,
      indicator_of_mem ((hmem y).mpr hy), hv, mul_inv, div_eq_mul_inv, J]
  · simp only [unif, LogConcaveEntropy278.Affine.transform, indicator_of_notMem hy,
      indicator_of_notMem (mt (hmem y).mp hy), zero_div]

private lemma familyBound_linear_image {m : ℕ} (A : Vec m ≃ₗ[ℝ] Vec m)
    {B : Set (Vec m)} (hB : ConvexBody B) :
    Real.log (volume.real (A '' B)) = Real.log (volume.real B) +
        Real.log |(A : Vec m →ₗ[ℝ] Vec m).det| ∧
    cov (unif (A '' B)) =
      LogConcaveEntropy278.Affine.mat A * cov (unif B) *
        (LogConcaveEntropy278.Affine.mat A).transpose := by
  obtain ⟨hv, hu⟩ := familyBound_affine_image A 0 hB.compact
  simp only [add_zero] at hv hu
  obtain ⟨hl, h₂⟩ := familyBound_law hB
  constructor
  · rw [hv, Real.log_mul (familyBound_volume_pos hB).ne'
      (LogConcaveEntropy278.Affine.abs_det_ne_zero A)]
  · rw [hu]
    exact LogConcaveEntropy278.Affine.cov_transform A 0 hl h₂

private lemma familyBound_translate {m : ℕ} {B : Set (Vec m)}
    (hB : ConvexBody B) (b : Vec m) :
    mean (unif ((fun y => y + b) '' B)) = mean (unif B) + b ∧
    cov (unif ((fun y => y + b) '' B)) = cov (unif B) ∧
    fourth ((fun y => y + b) '' B) = fourth B := by
  let I := LinearEquiv.refl ℝ (Vec m)
  obtain ⟨hl, h₂⟩ := familyBound_law hB
  have hu : unif ((fun y => y + b) '' B) =
      LogConcaveEntropy278.Affine.transform I b (unif B) :=
    (familyBound_affine_image I b hB.compact).2
  have hm : mean (unif ((fun y => y + b) '' B)) = mean (unif B) + b := by
    rw [hu]
    exact LogConcaveEntropy278.Affine.mean_transform I b hl h₂
  refine ⟨hm, ?_, ?_⟩
  · rw [hu]
    have hc := LogConcaveEntropy278.Affine.cov_transform I b hl h₂
    simp only [I, LogConcaveEntropy278.Affine.mat_refl, Matrix.transpose_one,
      one_mul, mul_one] at hc
    exact hc
  · funext p
    unfold fourth
    rw [hm, hu]
    let g : Vec m → ℝ := fun y => ∏ j : Fin 4,
      (y (finFunctionFinEquiv.symm p j) -
        (mean (unif B) + b) (finFunctionFinEquiv.symm p j))
    change (∫ y, g y * LogConcaveEntropy278.Affine.transform I b (unif B) y) = _
    rw [LogConcaveEntropy278.Affine.integral_mul_transform]
    simp only [g, I, LinearEquiv.refl_apply, Pi.add_apply, add_sub_add_right_eq_sub]

private lemma familyBound_moving {d m : ℕ} {r : ℝ}
    {F : Vec d → Set (Vec m)} (A : Vec m ≃ₗ[ℝ] Vec m) (hF : MovingBody r F) :
    MovingBody r (fun x => A '' F x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hB := hF.body x hx
    refine ⟨hB.compact.image A.toContinuousLinearEquiv.continuous, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ a b ha hb hab
      exact ⟨a • y + b • z, hB.convex hy hz ha hb hab, by simp⟩
    · obtain ⟨y, hy⟩ := hB.interior_nonempty
      have ho : IsOpen (A '' interior (F x)) :=
        A.toContinuousLinearEquiv.toHomeomorph.isOpenMap _ isOpen_interior
      exact ⟨A y, interior_maximal (image_mono interior_subset) ho
        (mem_image_of_mem A hy)⟩
  · rintro a ha b hb t ht _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    exact ⟨(1 - t) • y + t • z, hF.moving a ha b hb t ht y hy z hz, by simp⟩
  · intro x hx y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨-z, (hF.symm x hx z).mp hz, by simp⟩
    · rintro ⟨z, hz, he⟩
      refine ⟨-z, (hF.symm x hx (-z)).mpr (by simpa using hz), ?_⟩
      rw [map_neg, he, neg_neg]

private lemma familyBound_ellipsoid_image {m : ℕ} (A : Vec m ≃ₗ[ℝ] Vec m)
    {B : Set (Vec m)} (hB : Ellipsoid B) : Ellipsoid (A '' B) := by
  obtain ⟨T, b, rfl⟩ := hB
  refine ⟨T.trans A, A b, ?_⟩
  rw [image_image]
  simp only [Function.comp_def, LinearEquiv.trans_apply, map_add]

private lemma familyBound_matrix_equiv {m : ℕ} (G : Mat m) (hg : G.det ≠ 0) :
    ∃ A : Vec m ≃ₗ[ℝ] Vec m, LogConcaveEntropy278.Affine.mat A = G := by
  have hu : IsUnit G.det := isUnit_iff_ne_zero.mpr hg
  let A : Vec m ≃ₗ[ℝ] Vec m :=
    { G.toLin' with
      invFun := fun y => G⁻¹.mulVec y
      left_inv := by
        intro x
        change G⁻¹.mulVec (G.mulVec x) = x
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul G hu, Matrix.one_mulVec]
      right_inv := by
        intro y
        change G.mulVec (G⁻¹.mulVec y) = y
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv G hu, Matrix.one_mulVec] }
  refine ⟨A, ?_⟩
  change LinearMap.toMatrix' (Matrix.toLin' G) = G
  simp

private lemma familyBound_normalize {d m : ℕ} {r : ℝ}
    {F : Vec d → Set (Vec m)} (hr : 1 < r) (hF : MovingBody r F) :
    ∃ (A : Vec m ≃ₗ[ℝ] Vec m) (k : ℝ),
      (∀ x ∈ box d r, volLog (fun y => A '' F y) x = volLog F x + k) ∧
      ∀ j, (∫ x, secLog (fun y => A '' F y) x j ∂cubeProb d) = 0 := by
  let S : Vec d → Mat m := fun x => cov (unif (F x))
  obtain ⟨hw, he⟩ := moving_regular hr hF
  have hc : ContinuousOn S (box d r) := by
    apply hw.cov_continuous.congr
    intro x hx
    exact congrArg cov (he x hx).2.2.symm
  obtain ⟨_, _, _, _, _, hf⟩ := moving_facts hr hF
  have hp : ∀ x ∈ cube d, (S x).PosDef :=
    fun x hx => (hf x (familyBound_subset hr hx)).1
  obtain ⟨G, hg, hmean⟩ :=
    exists_normalization (S := S) (hc.mono (familyBound_subset hr)) hp
  obtain ⟨A, hA⟩ := familyBound_matrix_equiv G hg
  refine ⟨A, Real.log |(A : Vec m →ₗ[ℝ] Vec m).det|, ?_, ?_⟩
  · intro x hx
    exact (familyBound_linear_image A (hF.body x hx)).1
  · intro j
    let p : Fin m × Fin m := finProdFinEquiv.symm j
    refine Eq.trans (integral_congr_ae ?_) (hmean p.1 p.2)
    filter_upwards [familyBound_ae (d := d) hr] with x hx
    have hcov := (familyBound_linear_image A (hF.body x hx)).2
    rw [hA] at hcov
    change matLog (cov (unif (A '' F x))) p.1 p.2 =
      matLog (G * S x * G.transpose) p.1 p.2
    rw [hcov]

private lemma familyBound_trace_log {m : ℕ} {M : Mat m} (hM : M.PosDef) :
    (matLog M).trace = Real.log M.det := by
  have h : M.IsHermitian := hM.1
  let U : Mat m := h.eigenvectorUnitary.val
  let D : Mat m := Matrix.diagonal fun i => Real.log (h.eigenvalues i)
  have hu : star U * U = 1 := h.eigenvectorUnitary.property.1
  have hp : Real.log (∏ i, h.eigenvalues i) =
      ∑ i, Real.log (h.eigenvalues i) :=
    Real.log_prod fun i _ => (hM.eigenvalues_pos i).ne'
  rw [matLog, h.cfc_eq, h.det_eq_prod_eigenvalues]
  change (U * D * star U).trace = Real.log (∏ i, h.eigenvalues i)
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu, one_mul, hp]
  simp [D, Matrix.trace]

private lemma familyBound_ellipsoid_det {m : ℕ} {B D : Set (Vec m)}
    (hB : ConvexBody B) (hp : (cov (unif B)).PosDef)
    (heB : Ellipsoid B) (heD : Ellipsoid D) :
    Real.log (cov (unif D)).det = Real.log (cov (unif B)).det +
      2 * (Real.log (volume.real D) - Real.log (volume.real B)) := by
  obtain ⟨T, b, hT⟩ := heB
  obtain ⟨U, c, hU⟩ := heD
  let A := T.symm.trans U
  let q := c - A b
  have he : D = (fun y => A y + q) '' B := by
    rw [hT, hU, image_image]
    apply congrArg (fun f : Vec m → Vec m => f '' ball m)
    funext x
    change U x + c = A (T x + b) + (c - A b)
    rw [map_add]
    have hat : A (T x) = U x := by simp [A]
    rw [hat]
    abel
  obtain ⟨hv, hu⟩ := familyBound_affine_image A q hB.compact
  obtain ⟨hl, h₂⟩ := familyBound_law hB
  have hd : (cov (LogConcaveEntropy278.Affine.transform A q (unif B))).det =
      (A : Vec m →ₗ[ℝ] Vec m).det ^ 2 * (cov (unif B)).det :=
    LogConcaveEntropy278.Affine.det_cov_transform A q hl h₂
  have ha := LogConcaveEntropy278.Affine.det_ne_zero A
  rw [he, hv, hu, hd, Real.log_mul (pow_ne_zero 2 ha) hp.det_pos.ne',
    Real.log_mul (familyBound_volume_pos hB).ne'
      (LogConcaveEntropy278.Affine.abs_det_ne_zero A),
    Real.log_pow, Real.log_abs]
  push_cast
  ring

private lemma familyBound_trace_small {m r₀ : ℕ} (hm : m ≤ r₀) (M : Mat m) :
    |M.trace| ≤ (r₀ : ℝ) * eLen (flat M) := by
  have hentry (i : Fin m) : |M i i| ≤ eLen (flat M) := by
    rw [← Real.sqrt_sq_eq_abs (M i i)]
    apply Real.sqrt_le_sqrt
    let j : Fin (m * m) := finProdFinEquiv (i, i)
    have hj : flat M j = M i i := by simp [flat, j]
    rw [← hj]
    unfold sqNorm
    exact Finset.single_le_sum (f := fun p => flat M p ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  change |∑ i, M i i| ≤ _
  calc
    |∑ i, M i i| ≤ ∑ i, |M i i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin m, eLen (flat M) := Finset.sum_le_sum fun i _ => hentry i
    _ = (m : ℝ) * eLen (flat M) := by simp
    _ ≤ (r₀ : ℝ) * eLen (flat M) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (Real.sqrt_nonneg _)

private lemma familyBound_trace_mean {d m : ℕ} {r : ℝ}
    {F : Vec d → Set (Vec m)} (hr : 1 < r) (hF : MovingBody r F)
    (hn : ∀ j, (∫ x, secLog F x j ∂cubeProb d) = 0) :
    (∫ x, (matLog (cov (unif (F x)))).trace ∂cubeProb d) = 0 := by
  obtain ⟨_, _, _, hc, _, _⟩ := moving_facts hr hF
  change (∫ x, ∑ i, matLog (cov (unif (F x))) i i ∂cubeProb d) = 0
  rw [integral_finsetSum]
  · apply Finset.sum_eq_zero
    intro i _
    simpa only [secLog, flat, Equiv.symm_apply_apply] using
      hn (finProdFinEquiv (i, i))
  · intro i _
    simpa only [secLog, flat, Equiv.symm_apply_apply] using
      familyBound_integrable hr (continuousOn_pi.mp hc (finProdFinEquiv (i, i)))

private lemma familyBound_trace_ellipsoid {d m : ℕ} {r : ℝ}
    {F : Vec d → Set (Vec m)} (hr : 1 < r) (hF : MovingBody r F)
    (he : ∀ x ∈ box d r, Ellipsoid (F x))
    (hn : ∀ j, (∫ x, secLog F x j ∂cubeProb d) = 0) :
    ∀ x ∈ box d r, (matLog (cov (unif (F x)))).trace =
      2 * (volLog F x - ∫ y, volLog F y ∂cubeProb d) := by
  letI := familyBound_prob d
  let t : Vec d → ℝ := fun x => (matLog (cov (unif (F x)))).trace
  let k : ℝ := t 0 - 2 * volLog F 0
  have h0 : (0 : Vec d) ∈ box d r := by
    intro i
    simp only [Pi.zero_apply, abs_zero]
    exact lt_trans zero_lt_one hr
  obtain ⟨_, hc, _, _, _, hf⟩ := moving_facts hr hF
  have ht (x : Vec d) (hx : x ∈ box d r) : t x = 2 * volLog F x + k := by
    have hd := familyBound_ellipsoid_det (hF.body 0 h0) (hf 0 h0).1
      (he 0 h0) (he x hx)
    dsimp only [k, t, volLog]
    rw [familyBound_trace_log (hf x hx).1, familyBound_trace_log (hf 0 h0).1, hd]
    ring
  have hz : (∫ x, 2 * volLog F x + k ∂cubeProb d) = 0 := by
    refine Eq.trans (integral_congr_ae ?_) (familyBound_trace_mean hr hF hn)
    filter_upwards [familyBound_ae (d := d) hr] with x hx
    exact (ht x hx).symm
  rw [integral_add ((familyBound_integrable hr hc).const_mul 2) (integrable_const k),
    integral_const_mul] at hz
  simp only [integral_const, probReal_univ, one_smul] at hz
  intro x hx
  change t x = _
  rw [ht x hx]
  linarith

private lemma familyBound_trace_integral {d m r₀ : ℕ} {r : ℝ}
    {F : Vec d → Set (Vec m)} (hr : 1 < r) (hF : MovingBody r F)
    (hkind : (∀ x ∈ box d r, Ellipsoid (F x)) ∨ m ≤ r₀)
    (hn : ∀ j, (∫ x, secLog F x j ∂cubeProb d) = 0) :
    (∫ x, |(matLog (cov (unif (F x)))).trace| ∂cubeProb d) ≤
      (r₀ : ℝ) * (∫ x, eLen (secLog F x) ∂cubeProb d) +
      2 * (∫ x, |volLog F x - ∫ y, volLog F y ∂cubeProb d| ∂cubeProb d) := by
  obtain ⟨_, hc, _, ht, _, _⟩ := moving_facts hr hF
  have hi := familyBound_integrable hr (familyBound_elen_cont ht)
  have hj : Integrable
      (fun x => |volLog F x - ∫ y, volLog F y ∂cubeProb d|) (cubeProb d) :=
    familyBound_integrable hr (hc.sub continuousOn_const).abs
  rw [← integral_const_mul, ← integral_const_mul,
    ← integral_add (hi.const_mul (r₀ : ℝ)) (hj.const_mul 2)]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _)
    ((hi.const_mul (r₀ : ℝ)).add (hj.const_mul 2))
  filter_upwards [familyBound_ae (d := d) hr] with x hx
  by_cases hm : m ≤ r₀
  · exact (familyBound_trace_small hm _).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (abs_nonneg _)))
  · rw [familyBound_trace_ellipsoid hr hF (hkind.resolve_right hm) hn x hx,
      abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))

private lemma familyBound_adjust_facts {d m : ℕ} {r : ℝ}
    {F : Vec d → Set (Vec m)} (A : Vec m ≃ₗ[ℝ] Vec m)
    (L : Vec d →ₗ[ℝ] Vec m) (hF : MovingBody r F) (x : Vec d) (hx : x ∈ box d r) :
    secMean (adjust A L F) x = secMean (fun y => A '' F y) x - L x ∧
    cov (unif (adjust A L F x)) = cov (unif (A '' F x)) ∧
    fourth (adjust A L F x) = fourth (A '' F x) := by
  have he : adjust A L F x = (fun y => y + -(L x)) '' (A '' F x) := by
    rw [image_image]
    simp only [adjust, Function.comp_def, sub_eq_add_neg]
  have h := familyBound_translate ((familyBound_moving A hF).body x hx) (-(L x))
  unfold secMean
  rw [he, sub_eq_add_neg]
  exact h

private lemma familyBound_face_mean {d m : ℕ} {r : ℝ}
    {F : Vec d → Set (Vec m)} (hr : 1 < r) (hF : MovingBody r F) (b : Prop) :
    ∃ L : Vec d →ₗ[ℝ] Vec m, ∀ x,
      eLen (secMean F x - L x) ≤ eLen (secVec b F x - facePart (secVec b F) x) := by
  classical
  let M : Matrix (Fin m) (Fin d) ℝ :=
    Matrix.of fun j i => slope (fun y => secMean F y j) i
  let L : Vec d →ₗ[ℝ] Vec m := Matrix.toLin' M
  have hl (x : Vec d) (j : Fin m) :
      L x j = ∑ i, slope (fun y => secMean F y j) i * x i := by
    rfl
  obtain ⟨_, _, _, _, _, hf⟩ := moving_facts hr hF
  have ho (j : Fin m) : (∫ x, secMean F x j ∂cubeProb d) = 0 := by
    apply familyBound_odd hr
    intro x hx
    rw [(hf x hx).2.2.1]
    rfl
  refine ⟨L, ?_⟩
  intro x
  let v := secVec b F x - facePart (secVec b F) x
  have he : secMean F x - L x = fun j : Fin m => v (Fin.castAdd (m ^ 4) j) := by
    funext j
    simp only [v, Pi.sub_apply, facePart, secVec, Fin.append_left, ho, zero_add, hl]
  rw [he]
  exact familyBound_left v

private lemma familyBound_face_fourth {d m : ℕ} {r : ℝ}
    {F : Vec d → Set (Vec m)} (hr : 1 < r) (hF : MovingBody r F)
    {b : Prop} (hb : b) (x : Vec d) :
    eLen (fourth (F x) - fun p => ∫ y, fourth (F y) p ∂cubeProb d) ≤
      eLen (secVec b F x - facePart (secVec b F) x) := by
  classical
  obtain ⟨_, _, _, _, _, hf⟩ := moving_facts hr hF
  have hs (j : Fin (m ^ 4)) (i : Fin d) :
      slope (fun y => fourth (F y) j) i = 0 := by
    apply familyBound_slope_even hr
    intro y hy
    rw [(hf y hy).2.2.2.2]
  let v := secVec b F x - facePart (secVec b F) x
  have he : (fourth (F x) - fun p => ∫ y, fourth (F y) p ∂cubeProb d) =
      fun j : Fin (m ^ 4) => v (Fin.natAdd m j) := by
    funext j
    simp only [v, Pi.sub_apply, facePart, secVec, Fin.append_right, if_pos hb, hs,
      zero_mul, Finset.sum_const_zero, add_zero]
  rw [he]
  exact familyBound_right v

private lemma familyBound_shear {d m : ℕ} {r : ℝ}
    {F : Vec d → Set (Vec m)} (hr : 1 < r) (hF : MovingBody r F)
    (A : Vec m ≃ₗ[ℝ] Vec m) (r₀ : ℕ) :
    ∃ L : Vec d →ₗ[ℝ] Vec m,
      (∀ x ∈ box d r, cov (unif (adjust A L F x)) = cov (unif (A '' F x))) ∧
      (∫ x, eLen (secMean (adjust A L F) x) ∂cubeProb d) ≤
        (∫ x, eLen (secVec (m ≤ r₀) (fun y => A '' F y) x -
          facePart (secVec (m ≤ r₀) (fun y => A '' F y)) x) ∂cubeProb d) ∧
      (if m ≤ r₀ then ∫ x, eLen (fourth (adjust A L F x) -
          fun p => ∫ y, fourth (adjust A L F y) p ∂cubeProb d) ∂cubeProb d
        else 0) ≤
        (∫ x, eLen (secVec (m ≤ r₀) (fun y => A '' F y) x -
          facePart (secVec (m ≤ r₀) (fun y => A '' F y)) x) ∂cubeProb d) := by
  let H := fun y => A '' F y
  let G := secVec (m ≤ r₀) H
  have hH : MovingBody r H := familyBound_moving A hF
  obtain ⟨L, hl⟩ := familyBound_face_mean hr hH (m ≤ r₀)
  have ha := familyBound_adjust_facts A L hF
  have hc : ContinuousOn G (box d r) := familyBound_vec_cont hr hH _
  have hp : Continuous (facePart G) := by
    unfold facePart
    fun_prop
  have hi : Integrable (fun x => eLen (G x - facePart G x)) (cubeProb d) :=
    familyBound_integrable hr (familyBound_elen_cont (hc.sub hp.continuousOn))
  refine ⟨L, fun x hx => (ha x hx).2.1, ?_, ?_⟩
  · apply integral_mono_of_nonneg (Eventually.of_forall fun _ => Real.sqrt_nonneg _) hi
    filter_upwards [familyBound_ae (d := d) hr] with x hx
    rw [(ha x hx).1]
    exact hl x
  · by_cases hb : m ≤ r₀
    · rw [if_pos hb]
      have he (p : Fin (m ^ 4)) :
          (∫ y, fourth (adjust A L F y) p ∂cubeProb d) =
            ∫ y, fourth (H y) p ∂cubeProb d := by
        apply integral_congr_ae
        filter_upwards [familyBound_ae (d := d) hr] with y hy
        exact congrFun (ha y hy).2.2 p
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => Real.sqrt_nonneg _) hi
      filter_upwards [familyBound_ae (d := d) hr] with x hx
      have he' : (fun p => ∫ y, fourth (adjust A L F y) p ∂cubeProb d) =
          fun p => ∫ y, fourth (H y) p ∂cubeProb d := funext he
      rw [(ha x hx).2.2, he']
      exact familyBound_face_fourth hr hH hb x
    · rw [if_neg hb]
      exact integral_nonneg fun _ => Real.sqrt_nonneg _

private lemma familyBound_local {d : ℕ} {ι : Type} [Fintype ι] {s : ι → ℕ}
    {r ε c : ℝ} {u : Vec d → ℝ} {F H : (i : ι) → Vec d → Set (Vec (s i))}
    (r₀ : ℕ) (hu : EvenProfile u ε r)
    (hrest : ConcaveOn ℝ (box d r) (fun x => u x - ∑ i, volLog (F i) x))
    (hH : ∀ i, MovingBody r (H i))
    (hk : ∀ i, ∃ k : ℝ, ∀ x ∈ box d r, volLog (H i) x = volLog (F i) x + k)
    (hn : ∀ i j, (∫ x, secLog (H i) x j ∂cubeProb d) = 0)
    (hnear : ∀ i, ∀ x ∈ box d r, ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ box d r, ∀ b ∈ box d r,
      ‖a - x‖ < δ → ‖b - x‖ < δ →
        sqNorm (secLog (H i) a - secLog (H i) b) ≤ c * midGap (volLog (H i)) a b ∧
        eLen (secLog (H i) a + secLog (H i) b - (2 : ℝ) • secLog (H i) (mid (a, b))) ≤
          c * midGap (volLog (H i)) a b ∧
        eLen (secVec (s i ≤ r₀) (H i) a + secVec (s i ≤ r₀) (H i) b -
          (2 : ℝ) • secVec (s i ≤ r₀) (H i) (mid (a, b))) ≤
          c * Real.exp (c * eLen (secLog (H i) (mid (a, b)))) *
            midGap (volLog (H i)) a b) :
    LocalBlocks c ε r u
      (fun i x => volLog (H i) x - ∫ y, volLog (H i) y ∂cubeProb d)
      (fun i => secLog (H i)) (fun i => secVec (s i ≤ r₀) (H i)) := by
  choose k he using hk
  let z := fun i => ∫ y, volLog (H i) y ∂cubeProb d
  have hf := fun i => moving_facts hu.one_lt (hH i)
  refine ⟨hu, ?_, ?_, ?_, ?_, ?_, hn, ?_, ?_, ?_⟩
  · intro i
    apply familyBound_concave_shift (hf i).1 (-z i)
    intro x _
    exact sub_eq_add_neg _ _
  · apply familyBound_concave_shift hrest (∑ i, (z i - k i))
    intro x hx
    have hs : (∑ i, (volLog (H i) x - z i)) =
        (∑ i, volLog (F i) x) - ∑ i, (z i - k i) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [he i x hx]
      ring
    change u x - (∑ i, (volLog (H i) x - z i)) =
      u x - (∑ i, volLog (F i) x) + ∑ i, (z i - k i)
    rw [hs]
    ring
  · intro i x hx
    obtain ⟨_, _, _, _, _, h⟩ := hf i
    rw [(h x hx).2.1]
  · intro i x hx
    obtain ⟨_, _, _, _, _, h⟩ := hf i
    exact (h x hx).2.2.2.1
  · intro i
    exact familyBound_center hu.one_lt (hf i).2.1
  · intro i
    exact (hf i).2.2.2.1
  · intro i
    exact familyBound_vec_cont hu.one_lt (hH i) _
  · intro i x hx
    obtain ⟨δ, hδ, hd⟩ := hnear i x hx
    refine ⟨δ, hδ, ?_⟩
    intro a ha b hb hax hbx
    have hg : midGap (fun y => volLog (H i) y - ∫ w, volLog (H i) w ∂cubeProb d) a b =
        midGap (volLog (H i)) a b := by
      unfold midGap
      ring
    rw [hg]
    exact hd a ha b hb hax hbx

/-- Fixed coordinates and shears in which all sections are close to normal position. Every
block is a family of ellipsoids or has dimension at most `r₀`. -/
theorem family_bound (r₀ : ℕ) : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ (d : ℕ) (ι : Type) [Fintype ι] (s : ι → ℕ) (r ε : ℝ) (u : Vec d → ℝ)
      (F : (i : ι) → Vec d → Set (Vec (s i))), (∀ i, MovingBody r (F i)) →
      (∀ i, (∀ x ∈ box d r, Ellipsoid (F i x)) ∨ s i ≤ r₀) → EvenProfile u ε r →
      ConcaveOn ℝ (box d r) (fun x => u x - ∑ i, volLog (F i) x) → ε ≤ ε₀ →
      ∃ (A : (i : ι) → Vec (s i) ≃ₗ[ℝ] Vec (s i)) (L : (i : ι) → Vec d →ₗ[ℝ] Vec (s i)),
        ∑ i, (∫ x, |(matLog (cov (unif (adjust (A i) (L i) (F i) x)))).trace| ∂cubeProb d) ≤
          C * deltaOf u ∧
        ∑ i, (∫ x, eLen (secLog (adjust (A i) (L i) (F i)) x) ∂cubeProb d) ≤ C * deltaOf u ∧
        ∑ i, (∫ x, eLen (secMean (adjust (A i) (L i) (F i)) x) ∂cubeProb d) ≤ C * deltaOf u ∧
        ∑ i, (if s i ≤ r₀ then ∫ x, eLen (fourth (adjust (A i) (L i) (F i) x) -
            fun p => ∫ y, fourth (adjust (A i) (L i) (F i) y) p ∂cubeProb d) ∂cubeProb d
          else 0) ≤ C * deltaOf u ∧
        (∫ x, Real.exp (u x) * max (blockLen (fun i => secLog (adjust (A i) (L i) (F i))) x -
            1 / 2) 0 ^ 2 ∂cubeProb d) ≤ C * deltaOf u ^ 2 := by
  classical
  obtain ⟨c, hc, hnear⟩ := familyBound_near r₀
  obtain ⟨ε₀, B, hε₀, hB, hblocks⟩ := blocks_local c hc.le
  refine ⟨ε₀, ((r₀ : ℝ) + 2) * B, hε₀, by positivity, ?_⟩
  intro d ι inst s r ε u F hF hkind hu hrest hε
  have hr := hu.one_lt
  have hnorm := fun i => familyBound_normalize hr (hF i)
  choose A k hk hn using hnorm
  let H : (i : ι) → Vec d → Set (Vec (s i)) := fun i x => A i '' F i x
  have hH : ∀ i, MovingBody r (H i) := fun i => familyBound_moving (A i) (hF i)
  have hK : ∀ i, (∀ x ∈ box d r, Ellipsoid (H i x)) ∨ s i ≤ r₀ := by
    intro i
    rcases hkind i with he | hm
    · exact Or.inl fun x hx => familyBound_ellipsoid_image (A i) (he x hx)
    · exact Or.inr hm
  let l : ι → Vec d → ℝ :=
    fun i x => volLog (H i) x - ∫ y, volLog (H i) y ∂cubeProb d
  let T : (i : ι) → Vec d → Vec (s i * s i) := fun i => secLog (H i)
  let G : (i : ι) → Vec d → Vec (s i + s i ^ 4) :=
    fun i => secVec (s i ≤ r₀) (H i)
  have hloc : LocalBlocks c ε r u l T G :=
    familyBound_local (F := F) (H := H) r₀ hu hrest hH
      (fun i => ⟨k i, hk i⟩) hn
      (fun i => hnear d (s i) r (H i) hr (hH i) (hK i))
  have hbound : BlockBound B u l T G :=
    hblocks d ι (fun i => s i * s i) (fun i => s i + s i ^ 4)
      u l T G ε r hloc hε
  have hnonneg : 0 ≤ B * deltaOf u :=
    le_trans (Finset.sum_nonneg fun i _ => integral_nonneg fun _ => abs_nonneg _)
      hbound.logs
  have hBC : B ≤ ((r₀ : ℝ) + 2) * B := by
    have h₀ : 0 ≤ (r₀ : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg h₀ hB.le]
  have hBC' : B * deltaOf u ≤ ((r₀ : ℝ) + 2) * B * deltaOf u := by
    rw [mul_assoc]
    have h₀ : 0 ≤ (r₀ : ℝ) := Nat.cast_nonneg _
    nlinarith [mul_nonneg h₀ hnonneg]
  have hs := fun i => familyBound_shear hr (hF i) (A i) r₀
  choose L hcov hmean hfourth using hs
  let P : (i : ι) → Vec d → Set (Vec (s i)) := fun i => adjust (A i) (L i) (F i)
  have hsec (i : ι) (x : Vec d) (hx : x ∈ box d r) :
      secLog (P i) x = T i x := by
    change flat (matLog (cov (unif (adjust (A i) (L i) (F i) x)))) =
      flat (matLog (cov (unif (A i '' F i x))))
    rw [hcov i x hx]
  refine ⟨A, L, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      ∑ i, (∫ x, |(matLog (cov (unif (adjust (A i) (L i) (F i) x)))).trace|
          ∂cubeProb d) ≤
          ∑ i, ((r₀ : ℝ) * (∫ x, eLen (T i x) ∂cubeProb d) +
            2 * (∫ x, |l i x| ∂cubeProb d)) := by
            apply Finset.sum_le_sum
            intro i _
            refine le_trans (le_of_eq (integral_congr_ae ?_))
              (familyBound_trace_integral hr (hH i) (hK i) (hn i))
            filter_upwards [familyBound_ae (d := d) hr] with x hx
            rw [hcov i x hx]
      _ = (r₀ : ℝ) * (∑ i, ∫ x, eLen (T i x) ∂cubeProb d) +
          2 * (∑ i, ∫ x, |l i x| ∂cubeProb d) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (r₀ : ℝ) * (B * deltaOf u) + 2 * (B * deltaOf u) :=
        add_le_add (mul_le_mul_of_nonneg_left hbound.shapes (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left hbound.logs (by norm_num))
      _ = ((r₀ : ℝ) + 2) * B * deltaOf u := by ring
  · refine le_trans ?_ (hbound.shapes.trans hBC')
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro i _
    apply integral_congr_ae
    filter_upwards [familyBound_ae (d := d) hr] with x hx
    exact congrArg eLen (hsec i x hx)
  · refine le_trans ?_ (hbound.vectors.trans hBC')
    exact Finset.sum_le_sum fun i _ => hmean i
  · refine le_trans ?_ (hbound.vectors.trans hBC')
    exact Finset.sum_le_sum fun i _ => hfourth i
  · refine le_trans ?_ (hbound.large.trans
      (mul_le_mul_of_nonneg_right hBC (sq_nonneg _)))
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [familyBound_ae (d := d) hr] with x hx
    have he : blockLen (fun i => secLog (P i)) x = blockLen T x := by
      unfold blockLen
      apply congrArg Real.sqrt
      apply Finset.sum_congr rfl
      intro i _
      exact congrArg sqNorm (hsec i x hx)
    change Real.exp (u x) * max (blockLen (fun i => secLog (P i)) x - 1 / 2) 0 ^ 2 =
      Real.exp (u x) * max (blockLen T x - 1 / 2) 0 ^ 2
    rw [he]

end CubeMarginal
