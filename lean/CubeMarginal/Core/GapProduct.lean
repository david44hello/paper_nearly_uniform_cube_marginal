-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.LossFinite
public import CubeMarginal.Core.LossIdentity
public import CubeMarginal.Core.LossZero

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

private lemma gapProduct_gap_eq {n : ℕ} (f : Vec n → ℝ) :
    gap f = LogConcaveEntropy278.cubeGap f := by
  simp only [gap, LogConcaveEntropy278.cubeGap, LogConcaveEntropy278.gap,
    Fintype.card_fin] <;> rfl

private lemma gapProduct_joint_eq {d k : ℕ} (p : Vec d × Vec k → ℝ) :
    jointGap p = LogConcaveEntropy278.jointGap p := by
  simp only [jointGap, LogConcaveEntropy278.jointGap, LogConcaveEntropy278.gap,
    Fintype.card_sum, Fintype.card_fin, Nat.cast_add] <;> rfl

private lemma gapProduct_volume_pos {n : ℕ} {B : Set (Vec n)} (h : ConvexBody B) :
    0 < volume.real B := by
  rw [Measure.real_def]
  exact ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior volume h.interior_nonempty).ne'
    h.compact.measure_ne_top

private lemma gapProduct_law {n : ℕ} {B : Set (Vec n)} (h : ConvexBody B) :
    LogConcaveEntropy278.Law volume (unif B) :=
  LogConcaveEntropy278.law_uniform h.compact.measurableSet (gapProduct_volume_pos h)

private lemma gapProduct_moments {n : ℕ} {B : Set (Vec n)} (h : ConvexBody B) :
    LogConcaveEntropy278.Affine.FiniteSecondMoments (unif B) := by
  intro i
  have he : (fun x : Vec n => x i ^ 2 * unif B x) =
      B.indicator (fun x => x i ^ 2 * (volume.real B)⁻¹) := by
    funext x
    by_cases hx : x ∈ B <;> simp [unif, hx]
  rw [he, integrable_indicator_iff h.compact.measurableSet]
  exact (show Continuous (fun x : Vec n => x i ^ 2 * (volume.real B)⁻¹) by
    fun_prop).continuousOn.integrableOn_compact h.compact

private lemma gapProduct_volume_image {n : ℕ} (T : Vec n ≃ₗ[ℝ] Vec n) (c : Vec n)
    (B : Set (Vec n)) :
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

private lemma gapProduct_unif_image {n : ℕ} (T : Vec n ≃ₗ[ℝ] Vec n) (c : Vec n)
    (B : Set (Vec n)) :
    unif ((fun x => T x + c) '' B) =
      LogConcaveEntropy278.Affine.transform T c (unif B) := by
  funext y
  have hm : y ∈ (fun x => T x + c) '' B ↔ T.symm (y - c) ∈ B := by
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa only [add_sub_cancel_right, T.symm_apply_apply] using hx
    · intro hx
      exact ⟨T.symm (y - c), hx, by simp only [T.apply_symm_apply, sub_add_cancel]⟩
  unfold LogConcaveEntropy278.Affine.transform unif
  by_cases hx : T.symm (y - c) ∈ B
  · rw [Set.indicator_of_mem (hm.mpr hx), Set.indicator_of_mem hx,
      gapProduct_volume_image, mul_inv, div_eq_mul_inv, mul_comm]
  · rw [Set.indicator_of_notMem (mt hm.mp hx), Set.indicator_of_notMem hx, zero_div]

theorem bodyGap_image {n : ℕ} (T : Vec n ≃ₗ[ℝ] Vec n) (c : Vec n) {B : Set (Vec n)}
    (h : ConvexBody B) : bodyGap ((fun x => T x + c) '' B) = bodyGap B := by
  simp only [bodyGap, gapProduct_unif_image, gapProduct_gap_eq]
  exact LogConcaveEntropy278.cubeGap_affine T c
    (gapProduct_law h) (gapProduct_moments h)

private lemma gapProduct_closedBall (V : Type) [NormedAddCommGroup V]
    [NormedSpace ℝ V] [ProperSpace V] :
    ConvexBody (Metric.closedBall (0 : V) 1) := by
  refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, ⟨0, ?_⟩⟩
  exact Metric.ball_subset_interior_closedBall (Metric.mem_ball_self zero_lt_one)

private lemma gapProduct_cube_body (n : ℕ) : ConvexBody (cube n) := by
  have he : cube n = Metric.closedBall (0 : Vec n) 1 := by
    ext x
    simp only [cube, Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (show (0 : ℝ) ≤ 1 from zero_le_one), Real.norm_eq_abs]
  rw [he]
  exact gapProduct_closedBall (Vec n)

private lemma gapProduct_cube_volume (n : ℕ) :
    volume.real (cube n) = (2 : ℝ) ^ n := by
  change volume.real (LogConcaveEntropy278.verticalCube n 1) = (2 : ℝ) ^ n
  rw [Measure.real_def, LogConcaveEntropy278.volume_verticalCube n zero_le_one,
    one_pow, mul_one, ENNReal.toReal_ofReal (by positivity)]

private lemma gapProduct_cube_cov (n : ℕ) :
    cov (unif (cube n)) = Matrix.diagonal (fun _ : Fin n => (1 : ℝ) / 3) := by
  have hm (i : Fin n) : mean (unif (cube n)) i = 0 :=
    LogConcaveEntropy278.Cube.box_first 1 ((volume.real (cube n))⁻¹) i
  ext i j
  simp only [cov, Matrix.of_apply, hm, sub_zero, Matrix.diagonal_apply]
  have h2 : (∫ x : Vec n, x i * x j * unif (cube n) x) =
      (if i = j then (1 : ℝ) ^ 2 / 3 else 0) *
        ((2 * max (1 : ℝ) 0) ^ n * (volume.real (cube n))⁻¹) :=
    LogConcaveEntropy278.Cube.box_second 1 ((volume.real (cube n))⁻¹) i j
  rw [h2, gapProduct_cube_volume, max_eq_left (show (0 : ℝ) ≤ 1 from zero_le_one),
    one_pow, mul_one, mul_inv_cancel₀ (show (2 : ℝ) ^ n ≠ 0 by positivity), mul_one]

theorem bodyGap_cube (n : ℕ) : bodyGap (cube n) = 0 := by
  have h := gapProduct_cube_body n
  have he : entropy (unif (cube n)) = Real.log (volume.real (cube n)) :=
    LogConcaveEntropy278.entropy_uniform h.compact.measurableSet (gapProduct_volume_pos h)
  have h12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12 : ℝ) = 2 ^ 2 * 3 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have h3 : Real.log (1 / 3) = -Real.log 3 := by
    rw [one_div, Real.log_inv]
  rw [bodyGap, gap, he, gapProduct_cube_volume, gapProduct_cube_cov,
    Matrix.det_diagonal, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Real.log_pow, Real.log_pow, h3, h12]
  ring

private lemma gapProduct_linear_body {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ}
    (E : V ≃ₗ[ℝ] Vec n) {A : Set V} (h : ConvexBody A) :
    ConvexBody (E '' A) := by
  let H : V ≃ₜ Vec n := E.toContinuousLinearEquiv.toHomeomorph
  refine ⟨h.compact.image E.toContinuousLinearEquiv.continuous,
    h.convex.linear_image E.toLinearMap, ?_⟩
  change (interior (H '' A)).Nonempty
  rw [← H.image_interior]
  exact h.interior_nonempty.image H

private lemma gapProduct_ball_body (n : ℕ) : ConvexBody (ball n) := by
  let E : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] Vec n :=
    WithLp.linearEquiv 2 ℝ (Vec n)
  have he : ball n =
      E '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    ext x
    have hm : x ∈ E '' Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ↔
        E.symm x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      Set.mem_image_iff_of_inverse E.symm_apply_apply E.apply_symm_apply
    have hs : ‖E.symm x‖ ^ 2 = sqNorm x :=
      EuclideanSpace.real_norm_sq_eq (E.symm x)
    rw [ball, Set.mem_setOf_eq, hm, Metric.mem_closedBall, dist_zero_right,
      ← sq_le_one_iff₀ (norm_nonneg (E.symm x)), hs]
  rw [he]
  exact gapProduct_linear_body E (gapProduct_closedBall (EuclideanSpace ℝ (Fin n)))

theorem bodyGap_ellipsoid {n : ℕ} {E : Set (Vec n)} (h : Ellipsoid E) :
    bodyGap E = bodyGap (ball n) := by
  obtain ⟨T, c, rfl⟩ := h
  exact bodyGap_image T c (gapProduct_ball_body n)

theorem bodyGap_parallelepiped {n : ℕ} {P : Set (Vec n)} (h : Parallelepiped P) :
    bodyGap P = 0 := by
  obtain ⟨T, c, rfl⟩ := h
  rw [bodyGap_image T c (gapProduct_cube_body n), bodyGap_cube]

-- Two systems of linear coordinates on the same set give the same gap.
private lemma gapProduct_change {V : Type} [AddCommGroup V] [Module ℝ V]
    {m n : ℕ} (E : V ≃ₗ[ℝ] Vec m) (F : V ≃ₗ[ℝ] Vec n)
    {S : Set V} (h : ConvexBody (E '' S)) :
    bodyGap (F '' S) = bodyGap (E '' S) := by
  have hmn : m = n := by
    have hd := (E.symm.trans F : Vec m ≃ₗ[ℝ] Vec n).finrank_eq
    simpa only [Vec, Module.finrank_pi, Fintype.card_fin] using hd
  subst n
  simpa only [Set.image_image, LinearEquiv.trans_apply,
    LinearEquiv.symm_apply_apply, add_zero] using
    bodyGap_image (E.symm.trans F) 0 h

private lemma gapProduct_prod_body {m n : ℕ} {A : Set (Vec m)} {B : Set (Vec n)}
    (hA : ConvexBody A) (hB : ConvexBody B) :
    ConvexBody (A ×ˢ B) := by
  refine ⟨hA.compact.prod hB.compact, hA.convex.prod hB.convex, ?_⟩
  rw [interior_prod_eq]
  exact hA.interior_nonempty.prod hB.interior_nonempty

private lemma gapProduct_unif_prod {m n : ℕ} (A : Set (Vec m)) (B : Set (Vec n)) :
    unif (A ×ˢ B) = fun z => unif A z.1 * unif B z.2 := by
  have hv : volume.real (A ×ˢ B) = volume.real A * volume.real B :=
    measureReal_prod_prod (μ := volume) (ν := volume) A B
  funext z
  by_cases ha : z.1 ∈ A <;> by_cases hb : z.2 ∈ B <;>
    simp [unif, Set.indicator, Set.mem_prod, ha, hb, hv, mul_inv] <;>
    exact mul_comm _ _

private lemma gapProduct_joint_prod {m n : ℕ} {A : Set (Vec m)} {B : Set (Vec n)}
    (hA : ConvexBody A) (hB : ConvexBody B) :
    jointGap (unif (A ×ˢ B)) = bodyGap A + bodyGap B := by
  simp only [gapProduct_unif_prod, gapProduct_joint_eq, bodyGap, gapProduct_gap_eq]
  exact LogConcaveEntropy278.jointGap_prod
    (gapProduct_law hA) (gapProduct_law hB)
    (gapProduct_moments hA) (gapProduct_moments hB)

private lemma gapProduct_unif_split {m n : ℕ} (S : Set (Vec m × Vec n)) :
    unif (LogConcaveEntropy278.split m n ⁻¹' S) =
      unif S ∘ LogConcaveEntropy278.split m n := by
  have hv : volume.real (LogConcaveEntropy278.split m n ⁻¹' S) = volume.real S :=
    congrArg ENNReal.toReal
      ((LogConcaveEntropy278.split_preserving m n).measure_preimage_equiv S)
  funext x
  by_cases hx : LogConcaveEntropy278.split m n x ∈ S <;>
    simp [unif, Set.indicator, Set.mem_preimage, Function.comp_apply, hv, hx]

-- Joining the two coordinate blocks preserves volume and reindexes covariance.
private lemma gapProduct_join (m n : ℕ) :
    ∃ J : (Vec m × Vec n) ≃ₗ[ℝ] Vec (m + n),
      ∀ S : Set (Vec m × Vec n), bodyGap (J '' S) = jointGap (unif S) := by
  let L : Vec (m + n) ≃ₗ[ℝ] (Vec m × Vec n) :=
    { (LogConcaveEntropy278.split m n).toEquiv with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨L.symm, fun S => ?_⟩
  have he : L.symm '' S = LogConcaveEntropy278.split m n ⁻¹' S :=
    (LogConcaveEntropy278.split m n).toEquiv.image_symm_eq_preimage S
  rw [he, bodyGap, gapProduct_unif_split, gapProduct_gap_eq, gapProduct_joint_eq]
  exact LogConcaveEntropy278.gap_split (unif S)

-- Adjoin one factor to a product whose linear coordinates have already been chosen.
private lemma gapProduct_extend {V : Type} [AddCommGroup V] [Module ℝ V]
    {m n : ℕ} {A : Set (Vec m)} {D : Set V}
    (E : V ≃ₗ[ℝ] Vec n) (hA : ConvexBody A) (hD : ConvexBody (E '' D)) :
    ∃ F : (Vec m × V) ≃ₗ[ℝ] Vec (m + n),
      ConvexBody (F '' (A ×ˢ D)) ∧
        bodyGap (F '' (A ×ˢ D)) = bodyGap A + bodyGap (E '' D) := by
  obtain ⟨J, hJ⟩ := gapProduct_join m n
  let G : (Vec m × V) ≃ₗ[ℝ] (Vec m × Vec n) :=
    (LinearEquiv.refl ℝ (Vec m)).prodCongr E
  have hG : G '' (A ×ˢ D) = A ×ˢ (E '' D) := by
    change (Prod.map (id : Vec m → Vec m) E) '' (A ×ˢ D) = A ×ˢ (E '' D)
    rw [Set.prodMap_image_prod, Set.image_id]
  have hc : (G.trans J) '' (A ×ˢ D) = J '' (A ×ˢ (E '' D)) :=
    (Set.image_comp J G (A ×ˢ D)).trans (congrArg (Set.image J) hG)
  refine ⟨G.trans J, ?_⟩
  rw [hc, hJ]
  exact ⟨gapProduct_linear_body J (gapProduct_prod_body hA hD),
    gapProduct_joint_prod hA hD⟩

private lemma gapProduct_splitAt {ι : Type} [DecidableEq ι]
    (s : ι → ℕ) (B : (i : ι) → Set (Vec (s i))) (i : ι) :
    ∃ L : Sum' s ≃ₗ[ℝ]
        (Vec (s i) × Sum' (fun j : {j : ι // j ≠ i} => s j.1)),
      L '' {w | ∀ j, w j ∈ B j} =
        B i ×ˢ {w : Sum' (fun j : {j : ι // j ≠ i} => s j.1) |
          ∀ j, w j ∈ B j.1} := by
  let L : Sum' s ≃ₗ[ℝ]
      (Vec (s i) × Sum' (fun j : {j : ι // j ≠ i} => s j.1)) :=
    { Equiv.piSplitAt i (fun j => Vec (s j)) with
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨L, ?_⟩
  apply Set.ext
  intro z
  obtain ⟨w, rfl⟩ := L.surjective z
  rw [L.injective.mem_set_image]
  change (∀ j, w j ∈ B j) ↔
    w i ∈ B i ∧ ∀ j : {j : ι // j ≠ i}, w j.1 ∈ B j.1
  constructor
  · intro hw
    exact ⟨hw i, fun j => hw j.1⟩
  · rintro ⟨hi, hr⟩ j
    by_cases hj : j = i
    · subst j
      exact hi
    · exact hr ⟨j, hj⟩

private lemma gapProduct_empty {ι : Type} [Fintype ι] [IsEmpty ι]
    (s : ι → ℕ) (B : (i : ι) → Set (Vec (s i))) :
    ∃ k : ℕ, ∃ E : Sum' s ≃ₗ[ℝ] Vec k,
      ConvexBody (E '' {w | ∀ i, w i ∈ B i}) ∧
        bodyGap (E '' {w | ∀ i, w i ∈ B i}) = ∑ i, bodyGap (B i) := by
  letI : Subsingleton (Sum' s) :=
    ⟨fun _ _ => funext fun i => isEmptyElim i⟩
  letI : Subsingleton (Vec 0) :=
    ⟨fun _ _ => funext fun i => Fin.elim0 i⟩
  let E : Sum' s ≃ₗ[ℝ] Vec 0 := LinearEquiv.ofSubsingleton _ _
  have he : E '' {w | ∀ i, w i ∈ B i} = cube 0 := by
    apply Set.ext
    intro x
    constructor
    · intro _
      exact fun i => Fin.elim0 i
    · intro _
      exact ⟨E.symm x, fun i => isEmptyElim i, E.apply_symm_apply x⟩
  refine ⟨0, E, ?_⟩
  rw [he, bodyGap_cube, Fintype.sum_empty]
  exact ⟨gapProduct_cube_body 0, rfl⟩

-- Induction constructs coordinates in which the product is a convex body
-- and its gap is the sum of the gaps of its factors.
private lemma gapProduct_sections_aux (N : ℕ) :
    ∀ (ι : Type) [Fintype ι] (s : ι → ℕ) (B : (i : ι) → Set (Vec (s i))),
      Fintype.card ι = N → (∀ i, ConvexBody (B i)) →
      ∃ k : ℕ, ∃ E : Sum' s ≃ₗ[ℝ] Vec k,
        ConvexBody (E '' {w | ∀ i, w i ∈ B i}) ∧
          bodyGap (E '' {w | ∀ i, w i ∈ B i}) = ∑ i, bodyGap (B i) := by
  classical
  induction N using Nat.strongRecOn with
  | ind N ih =>
    intro ι inst s B hN h
    rcases isEmpty_or_nonempty ι with hempty | hne
    · letI : IsEmpty ι := hempty
      exact gapProduct_empty s B
    obtain ⟨i⟩ := hne
    let t : {j : ι // j ≠ i} → ℕ := fun j => s j.1
    let D : (j : {j : ι // j ≠ i}) → Set (Vec (t j)) := fun j => B j.1
    have hlt : Fintype.card {j : ι // j ≠ i} < N := by
      rw [← hN]
      exact Fintype.card_subtype_lt (p := fun j : ι => j ≠ i) (x := i)
        (fun hj => hj rfl)
    obtain ⟨k, E, hE, he⟩ :=
      ih _ hlt {j : ι // j ≠ i} t D rfl (fun j => h j.1)
    obtain ⟨F, hF, hf⟩ := gapProduct_extend E (h i) hE
    obtain ⟨G, hG⟩ := gapProduct_splitAt s B i
    have hc : (G.trans F) '' {w : Sum' s | ∀ j, w j ∈ B j} =
        F '' (B i ×ˢ {w : Sum' t | ∀ j, w j ∈ D j}) :=
      (Set.image_comp F G {w : Sum' s | ∀ j, w j ∈ B j}).trans
        (congrArg (Set.image F) hG)
    refine ⟨s i + k, G.trans F, ?_⟩
    rw [hc]
    refine ⟨hF, ?_⟩
    exact hf.trans ((congrArg (fun x : ℝ => bodyGap (B i) + x) he).trans
      (Fintype.sum_eq_add_sum_subtype_ne (fun j => bodyGap (B j)) i).symm)

/-- The gap is additive on products, in any linear coordinates. -/
theorem bodyGap_sections {k : ℕ} {ι : Type} [Fintype ι] {s : ι → ℕ}
    (E : Sum' s ≃ₗ[ℝ] Vec k) {B : (i : ι) → Set (Vec (s i))} (h : ∀ i, ConvexBody (B i)) :
    bodyGap (E '' {w | ∀ i, w i ∈ B i}) = ∑ i, bodyGap (B i) := by
  obtain ⟨m, F, hF, hf⟩ := gapProduct_sections_aux (Fintype.card ι) ι s B rfl h
  exact (gapProduct_change F E hF).trans hf

/-- The gap of a linear image of `Q × ∏ R i`. -/
theorem jointGap_image {d k : ℕ} {ι : Type} [Fintype ι] {s : ι → ℕ}
    (T : (Vec d × Sum' s) ≃ₗ[ℝ] (Vec d × Vec k)) {R : (i : ι) → Set (Vec (s i))}
    (h : ∀ i, ConvexBody (R i)) :
    jointGap (unif (T '' {w | w.1 ∈ cube d ∧ ∀ i, w.2 i ∈ R i})) = ∑ i, bodyGap (R i) := by
  let D : Set (Sum' s) := {w | ∀ i, w i ∈ R i}
  obtain ⟨n, E, hE, he⟩ := gapProduct_sections_aux (Fintype.card ι) ι s R rfl h
  obtain ⟨F, hF, hf⟩ :=
    gapProduct_extend (D := D) E (gapProduct_cube_body d) hE
  obtain ⟨J, hJ⟩ := gapProduct_join d k
  change jointGap (unif (T '' (cube d ×ˢ D))) = ∑ i, bodyGap (R i)
  have hc : J '' (T '' (cube d ×ˢ D)) = (T.trans J) '' (cube d ×ˢ D) :=
    Set.image_image J T (cube d ×ˢ D)
  rw [← hJ, hc, gapProduct_change F (T.trans J) hF, hf, bodyGap_cube, zero_add]
  exact he

end CubeMarginal
