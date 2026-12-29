-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.TvBasic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

private lemma boxZero_cube_eq (m : ℕ) :
    cube m = Metric.closedBall (0 : Vec m) 1 := by
  ext x
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  simp only [cube, Set.mem_setOf_eq, Real.norm_eq_abs]

private lemma boxZero_cube (m : ℕ) : ConvexBody (cube m) := by
  rw [boxZero_cube_eq]
  refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, ?_⟩
  refine ⟨0, ?_⟩
  exact interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))

private lemma boxZero_imageBody {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m) (c : Vec m)
    {B : Set (Vec m)} (h : ConvexBody B) :
    ConvexBody ((fun x => T x + c) '' B) := by
  let e : Vec m ≃ₜ Vec m :=
    T.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight c)
  have hc : Continuous (fun x => T x + c) := e.continuous
  have ho : IsOpenMap (fun x => T x + c) := e.isOpenMap
  refine ⟨h.compact.image hc, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, h.convex hx hy ha hb hab, ?_⟩
    change T (a • x + b • y) + c = a • (T x + c) + b • (T y + c)
    rw [map_add, map_smul, map_smul, smul_add, smul_add,
      add_add_add_comm (a • T x) (a • c) (b • T y) (b • c),
      ← add_smul, hab, one_smul]
  · exact (h.interior_nonempty.image (fun x => T x + c)).mono
      (interior_maximal (Set.image_mono interior_subset) (ho _ isOpen_interior))

private lemma boxZero_int_unif {m : ℕ} {B : Set (Vec m)} (hB : MeasurableSet B)
    (g : Vec m → ℝ) :
    (∫ x, g x * unif B x) = (∫ x in B, g x) * (volume.real B)⁻¹ := by
  have he : (fun x => g x * unif B x) =
      B.indicator (fun x => g x * (volume.real B)⁻¹) := by
    funext x
    by_cases hx : x ∈ B <;> simp [unif, hx]
  rw [he, integral_indicator hB, integral_mul_const]

private lemma boxZero_integral_image {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m) (c : Vec m)
    {B : Set (Vec m)} (h : ConvexBody B) (g : Vec m → ℝ) :
    (∫ y, g y * unif ((fun x => T x + c) '' B) y) =
      ∫ x, g (T x + c) * unif B x := by
  let f : Vec m → Vec m := fun x => T x + c
  let L : Vec m →L[ℝ] Vec m := T.toContinuousLinearEquiv.toContinuousLinearMap
  have hI : ConvexBody (f '' B) := boxZero_imageBody T c h
  have hd : ∀ x ∈ B, HasFDerivWithinAt f L B x := by
    intro x _
    exact (L.hasFDerivAt.add_const c).hasFDerivWithinAt
  have hi : Set.InjOn f B := by
    intro x _ y _ hxy
    exact T.injective (add_right_cancel (show T x + c = T y + c from hxy))
  have changeIntegral (u : Vec m → ℝ) :
      (∫ y, u y * unif (f '' B) y) =
        (∫ x in B, u (f x)) * (|L.det| * (volume.real (f '' B))⁻¹) := by
    have hj : (∫ y in f '' B, u y) = ∫ x in B, |L.det| • u (f x) := by
      exact integral_image_eq_integral_abs_det_fderiv_smul volume
        h.compact.measurableSet (f' := fun _ => L) hd hi u
    rw [boxZero_int_unif hI.compact.measurableSet, hj]
    simp only [smul_eq_mul, integral_const_mul]
    ring
  have h1 := changeIntegral (fun _ => 1)
  simp only [one_mul, (unif_facts hI).2.2.2, setIntegral_const,
    smul_eq_mul, mul_one] at h1
  have hV : |L.det| * (volume.real (f '' B))⁻¹ = (volume.real B)⁻¹ := by
    apply mul_left_cancel₀ (unif_facts h).1.ne'
    rw [mul_inv_cancel₀ (unif_facts h).1.ne']
    exact h1.symm
  change (∫ y, g y * unif (f '' B) y) = ∫ x, g (f x) * unif B x
  rw [changeIntegral g, hV,
    boxZero_int_unif h.compact.measurableSet (fun x => g (f x))]

private lemma boxZero_mean_image {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m) (c : Vec m)
    {B : Set (Vec m)} (h : ConvexBody B) :
    mean (unif ((fun x => T x + c) '' B)) = T (mean (unif B)) + c := by
  have hid : IntegrableOn (fun x : Vec m => x) B :=
    continuous_id.continuousOn.integrableOn_compact h.compact
  have hlin (p : Vec m →L[ℝ] ℝ) :
      (∫ x in B, p x) = p (∫ x in B, x) := by
    first
    | exact p.integral_comp_comm hid
    | exact (p.integral_comp_comm hid).symm
  have hm : mean (unif B) = (volume.real B)⁻¹ • (∫ x in B, x) := by
    funext i
    let p : Vec m →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hp : (∫ x in B, x i) = (∫ x in B, x) i := hlin p
    change (∫ x, x i * unif B x) =
      (volume.real B)⁻¹ * (∫ x in B, x) i
    rw [boxZero_int_unif h.compact.measurableSet (fun x => x i), hp, mul_comm]
  funext i
  let p : Vec m →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let L : Vec m →L[ℝ] Vec m := T.toContinuousLinearEquiv.toContinuousLinearMap
  have hp : (∫ x in B, T x i) = T (∫ x in B, x) i := hlin (p.comp L)
  have hi : IntegrableOn (fun x : Vec m => T x i) B :=
    (p.comp L).continuous.continuousOn.integrableOn_compact h.compact
  have hc : IntegrableOn (fun _ : Vec m => c i) B :=
    continuous_const.continuousOn.integrableOn_compact h.compact
  change (∫ y, y i * unif ((fun x => T x + c) '' B) y) =
    T (mean (unif B)) i + c i
  rw [boxZero_integral_image T c h (fun y => y i),
    boxZero_int_unif h.compact.measurableSet (fun x => (T x + c) i)]
  simp only [Pi.add_apply]
  rw [integral_add hi hc, hp, setIntegral_const, smul_eq_mul, hm,
    map_smul, Pi.smul_apply, smul_eq_mul]
  calc
    _ = (volume.real B)⁻¹ * T (∫ x in B, x) i +
        c i * (volume.real B * (volume.real B)⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (unif_facts h).1.ne', mul_one]

private lemma boxZero_mean_cube (m : ℕ) : mean (unif (cube m)) = 0 := by
  let N : Vec m ≃ₗ[ℝ] Vec m :=
    { toFun := fun x => -x
      invFun := fun x => -x
      left_inv := fun x => neg_neg x
      right_inv := fun x => neg_neg x
      map_add' := by
        intro x y
        abel
      map_smul' := by
        intro a x
        simp }
  have hn (x : Vec m) (hx : x ∈ cube m) : -x ∈ cube m := by
    intro i
    simpa only [Pi.neg_apply, abs_neg] using hx i
  have hs : (fun x => N x + (0 : Vec m)) '' cube m = cube m := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change -y + (0 : Vec m) ∈ cube m
      rw [add_zero]
      exact hn y hy
    · intro hx
      refine ⟨-x, hn x hx, ?_⟩
      change - -x + 0 = x
      simp
  have hm := boxZero_mean_image N 0 (boxZero_cube m)
  rw [hs, add_zero] at hm
  funext i
  have hi : mean (unif (cube m)) i = -mean (unif (cube m)) i := congrFun hm i
  change mean (unif (cube m)) i = (0 : ℝ)
  linarith

theorem boxDist_nonneg {m : ℕ} (B : Set (Vec m)) : 0 ≤ boxDist B := by
  letI : Nonempty (Vec m ≃ₗ[ℝ] Vec m) := ⟨LinearEquiv.refl ℝ (Vec m)⟩
  unfold boxDist
  exact le_ciInf fun T => tv_nonneg _ _

theorem boxDist_image {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m) (c : Vec m) {B : Set (Vec m)}
    (h : ConvexBody B) : boxDist ((fun x => T x + c) '' B) = boxDist B := by
  let A := (fun x => T x + c) '' B
  let f : (Vec m ≃ₗ[ℝ] Vec m) → ℝ := fun S =>
    tv (unif B) (unif ((fun x => S x + mean (unif B)) '' cube m))
  let g : (Vec m ≃ₗ[ℝ] Vec m) → ℝ := fun S =>
    tv (unif A) (unif ((fun x => S x + mean (unif A)) '' cube m))
  have heq (S : Vec m ≃ₗ[ℝ] Vec m) : g (S.trans T) = f S := by
    have himage :
        (fun x => (S.trans T) x + mean (unif A)) '' cube m =
          (fun y => T y + c) '' ((fun x => S x + mean (unif B)) '' cube m) := by
      dsimp only [A]
      rw [boxZero_mean_image T c h, Set.image_image]
      simp only [LinearEquiv.trans_apply, map_add, add_assoc]
    dsimp only [g, f]
    rw [himage]
    exact tv_unif_image T c B ((fun x => S x + mean (unif B)) '' cube m)
  have hr : Set.range g = Set.range f := by
    ext t
    constructor
    · rintro ⟨S, rfl⟩
      refine ⟨S.trans T.symm, ?_⟩
      have he : (S.trans T.symm).trans T = S := by
        apply LinearEquiv.ext
        intro x
        simp
      rw [← heq, he]
    · rintro ⟨S, rfl⟩
      exact ⟨S.trans T, heq S⟩
  exact congrArg sInf hr

private lemma boxZero_cube_dist (m : ℕ) : boxDist (cube m) = 0 := by
  refine le_antisymm ?_ (boxDist_nonneg _)
  let f : (Vec m ≃ₗ[ℝ] Vec m) → ℝ := fun T =>
    tv (unif (cube m))
      (unif ((fun x => T x + mean (unif (cube m))) '' cube m))
  have hb : BddBelow (Set.range f) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨T, rfl⟩
    exact tv_nonneg _ _
  change (⨅ T, f T) ≤ 0
  apply (ciInf_le hb (LinearEquiv.refl ℝ (Vec m))).trans
  simp [f, boxZero_mean_cube, tv]

private lemma boxZero_approx {m : ℕ} {B : Set (Vec m)} (h0 : boxDist B = 0) :
    ∃ T : ℕ → (Vec m ≃ₗ[ℝ] Vec m),
      Tendsto (fun n => tv (unif B)
        (unif ((fun x => T n x + mean (unif B)) '' cube m))) atTop (𝓝 0) := by
  letI : Nonempty (Vec m ≃ₗ[ℝ] Vec m) := ⟨LinearEquiv.refl ℝ (Vec m)⟩
  let f : (Vec m ≃ₗ[ℝ] Vec m) → ℝ := fun S =>
    tv (unif B) (unif ((fun x => S x + mean (unif B)) '' cube m))
  have hf : (⨅ S, f S) = 0 := h0
  have hex (n : ℕ) : ∃ S, f S < 1 / ((n : ℝ) + 1) := by
    by_contra! hn
    have hle : 1 / ((n : ℝ) + 1) ≤ ⨅ S, f S := le_ciInf hn
    rw [hf] at hle
    exact (not_lt_of_ge hle) (by positivity)
  choose T hT using hex
  refine ⟨T, ?_⟩
  change Tendsto (fun n => f (T n)) atTop (𝓝 0)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat
    (fun n => tv_nonneg _ _) (fun n => (hT n).le)

private lemma boxZero_pos {m : ℕ} {A : Set (Vec m)} (h : ConvexBody A)
    {x : Vec m} (hx : x ∈ A) {ε : ℝ} (hε : 0 < ε) :
    0 < ∫ y in Metric.ball x ε, unif A y := by
  have hcl : x ∈ closure (interior A) := by
    rw [Convex.closure_interior_eq_closure_of_nonempty_interior
      h.convex h.interior_nonempty]
    exact subset_closure hx
  have hne : (Metric.ball x ε ∩ interior A).Nonempty :=
    (mem_closure_iff.mp hcl) _ Metric.isOpen_ball (Metric.mem_ball_self hε)
  have hv : 0 < volume (Metric.ball x ε ∩ interior A) :=
    (Metric.isOpen_ball.inter isOpen_interior).measure_pos volume hne
  have hp : 0 < volume (Metric.ball x ε ∩ A) :=
    hv.trans_le (measure_mono (fun _ hy => ⟨hy.1, interior_subset hy.2⟩))
  have hf : volume (Metric.ball x ε ∩ A) < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_right) h.compact.measure_lt_top
  have hr : 0 < volume.real (Metric.ball x ε ∩ A) :=
    ENNReal.toReal_pos hp.ne' hf.ne
  rw [unif, setIntegral_indicator h.compact.measurableSet, setIntegral_const,
    smul_eq_mul]
  exact mul_pos hr (inv_pos.mpr (unif_facts h).1)

private lemma boxZero_hit {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m) (c : Vec m)
    {A D s : Set (Vec m)} (hA : ConvexBody A) (hD : ConvexBody D)
    (hs : IsOpen s)
    (ht : 2 * tv (unif ((fun x => T x + c) '' A)) (unif D) <
      ∫ x in s, unif A x) :
    ∃ x ∈ s, x ∈ A ∧ T x + c ∈ D := by
  let f : Vec m → Vec m := fun x => T x + c
  let g : Vec m → ℝ := (f '' s).indicator (fun _ => 1)
  have hf : Function.Injective f := by
    intro x y hxy
    exact T.injective (add_right_cancel (show T x + c = T y + c from hxy))
  have ho : IsOpenMap f :=
    (T.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight c)).isOpenMap
  have hI : ConvexBody (f '' A) := boxZero_imageBody T c hA
  have hout {x : Vec m} {U : Set (Vec m)} (hx : x ∉ U) : f x ∉ f '' U := by
    rintro ⟨y, hy, he⟩
    apply hx
    exact hf he ▸ hy
  have hleft : (fun y => g y * unif (f '' A) y) =
      (f '' s).indicator (unif (f '' A)) := by
    funext y
    by_cases hy : y ∈ f '' s <;> simp [g, hy]
  have hright : (fun x => g (f x) * unif A x) = s.indicator (unif A) := by
    funext x
    by_cases hx : x ∈ s
    · have hx' : f x ∈ f '' s := ⟨x, hx, rfl⟩
      simp [g, hx, hx']
    · have hx' := hout hx
      simp [g, hx, hx']
  have he := boxZero_integral_image T c hA g
  change (∫ y, g y * unif (f '' A) y) = ∫ x, g (f x) * unif A x at he
  rw [hleft, hright, integral_indicator hs.measurableSet] at he
  by_contra hnot
  have hbound : (∫ y, (f '' s).indicator (unif (f '' A)) y) ≤
      ∫ y, |unif (f '' A) y - unif D y| := by
    have hi := (unif_facts hI).2.2.1
    have hd := (unif_facts hD).2.2.1
    refine integral_mono (hi.indicator (ho s hs).measurableSet) (hi.sub hd).abs ?_
    intro y
    change (f '' s).indicator (unif (f '' A)) y ≤
      |unif (f '' A) y - unif D y|
    by_cases hy : y ∈ f '' s
    · rw [Set.indicator_of_mem hy]
      obtain ⟨x, hxs, rfl⟩ := hy
      by_cases hx : x ∈ A
      · have hxd : f x ∉ D := fun hd' => hnot ⟨x, hxs, hx, hd'⟩
        have hz : unif D (f x) = 0 := by simp [unif, hxd]
        rw [hz, sub_zero]
        exact le_abs_self _
      · have hz : unif (f '' A) (f x) = 0 := by simp [unif, hout hx]
        rw [hz]
        exact abs_nonneg _
    · rw [Set.indicator_of_notMem hy]
      exact abs_nonneg _
  change 2 * tv (unif (f '' A)) (unif D) < ∫ x in s, unif A x at ht
  apply (not_le.mpr ht)
  rw [← he]
  refine hbound.trans ?_
  unfold tv
  exact le_of_eq (by ring)

private lemma boxZero_select {m : ℕ} {x : Vec m} (p : ℕ → Vec m → Prop)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∃ y ∈ Metric.ball x ε, p n y) :
    ∃ (k : ℕ → ℕ) (y : ℕ → Vec m), Tendsto k atTop atTop ∧
      Tendsto y atTop (𝓝 x) ∧ ∀ n, p (k n) (y n) := by
  have hex (n : ℕ) : ∃ (k : ℕ) (y : Vec m),
      n ≤ k ∧ y ∈ Metric.ball x (1 / ((n : ℝ) + 1)) ∧ p k y := by
    obtain ⟨k, hnk, y, hy, hp⟩ :=
      ((eventually_ge_atTop n).and (h (1 / ((n : ℝ) + 1)) (by positivity))).exists
    exact ⟨k, y, hnk, hy, hp⟩
  choose k y hky using hex
  refine ⟨k, y, ?_, ?_, fun n => (hky n).2.2⟩
  · exact tendsto_atTop_mono (fun n => (hky n).1) tendsto_id
  · have hd : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hd.eventually (gt_mem_nhds hε)] with n hn
    exact lt_trans (Metric.mem_ball.mp (hky n).2.1) hn

private lemma boxZero_eval {m : ℕ} {L : ℕ → (Vec m →L[ℝ] Vec m)}
    {F : Vec m →L[ℝ] Vec m} {y : ℕ → Vec m} {z : Vec m}
    (hL : Tendsto L atTop (𝓝 F)) (hy : Tendsto y atTop (𝓝 z)) :
    Tendsto (fun n => L n (y n)) atTop (𝓝 (F z)) := by
  have hdiff : Tendsto (fun n => L n - F) atTop (𝓝 (F - F)) :=
    hL.sub tendsto_const_nhds
  have hmain : Tendsto (fun n => F (y n) - F z) atTop (𝓝 (F z - F z)) :=
    ((F.continuous.tendsto z).comp hy).sub tendsto_const_nhds
  have hb : Tendsto
      (fun n => ‖L n - F‖ * ‖y n‖ + ‖F (y n) - F z‖) atTop (𝓝 0) := by
    simpa only [sub_self, norm_zero, zero_mul, add_zero] using
      (hdiff.norm.mul hy.norm).add hmain.norm
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn
  change dist (L n (y n)) (F z) < ε
  calc
    _ ≤ dist (L n (y n)) (F (y n)) + dist (F (y n)) (F z) :=
      dist_triangle _ _ _
    _ ≤ ‖L n - F‖ * ‖y n‖ + ‖F (y n) - F z‖ := by
      rw [dist_eq_norm, dist_eq_norm]
      have hop : ‖L n (y n) - F (y n)‖ ≤ ‖L n - F‖ * ‖y n‖ :=
        (L n - F).le_opNorm (y n)
      exact add_le_add hop le_rfl
    _ < ε := hn

private lemma boxZero_limit {m : ℕ} {B : Set (Vec m)} (h : ConvexBody B)
    (c : Vec m) (T : ℕ → (Vec m ≃ₗ[ℝ] Vec m)) (a : ℕ → ℝ)
    (r : ℝ) (F : Vec m →L[ℝ] Vec m)
    (ha : Tendsto a atTop (𝓝 r))
    (hL : Tendsto
      (fun n => a n • (T n).toContinuousLinearEquiv.toContinuousLinearMap)
      atTop (𝓝 F))
    (ht : Tendsto (fun n => tv (unif B)
      (unif ((fun x => T n x + c) '' cube m))) atTop (𝓝 0)) :
    (fun z => r • z) '' B = (fun x => F x + r • c) '' cube m := by
  let P : ℕ → Set (Vec m) := fun n => (fun x => T n x + c) '' cube m
  have hQ := boxZero_cube m
  have hP (n : ℕ) : ConvexBody (P n) := boxZero_imageBody (T n) c hQ
  have ht' : Tendsto (fun n => 2 * tv (unif B) (unif (P n))) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul 2
  have hlim (k : ℕ → ℕ) (y : ℕ → Vec m) {z : Vec m}
      (hk : Tendsto k atTop atTop) (hy : Tendsto y atTop (𝓝 z)) :
      Tendsto (fun n => a (k n) • (T (k n) (y n) + c)) atTop
        (𝓝 (F z + r • c)) := by
    have h1 : Tendsto (fun n => a (k n) • T (k n) (y n)) atTop (𝓝 (F z)) :=
      boxZero_eval (hL.comp hk) hy
    have h2 : Tendsto (fun n => a (k n) • c) atTop (𝓝 (r • c)) :=
      (ha.comp hk).smul tendsto_const_nhds
    simpa only [smul_add] using h1.add h2
  apply Set.Subset.antisymm
  · rintro _ ⟨z, hz, rfl⟩
    have hhit : ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∃ y ∈ Metric.ball z ε, y ∈ P n := by
      intro ε hε
      filter_upwards [ht'.eventually (gt_mem_nhds (boxZero_pos h hz hε))] with n hn
      have he : (fun x => (LinearEquiv.refl ℝ (Vec m)) x + (0 : Vec m)) '' B = B := by
        simp
      obtain ⟨y, hy, _, hyp⟩ :=
        boxZero_hit (LinearEquiv.refl ℝ (Vec m)) 0 h (hP n)
          (s := Metric.ball z ε) Metric.isOpen_ball (by rw [he]; exact hn)
      exact ⟨y, hy, by simpa using hyp⟩
    obtain ⟨k, y, hk, hy, hp⟩ := boxZero_select (x := z) (fun n y => y ∈ P n) hhit
    change ∀ n, ∃ x ∈ cube m, T (k n) x + c = y n at hp
    choose x hx hxy using hp
    obtain ⟨w, hw, ψ, hψ, hwlim⟩ := hQ.compact.tendsto_subseq hx
    have hkψ := hk.comp hψ.tendsto_atTop
    have hw' := hlim (k ∘ ψ) (x ∘ ψ) hkψ hwlim
    have he : (fun n => a ((k ∘ ψ) n) • (T ((k ∘ ψ) n) ((x ∘ ψ) n) + c)) =
        (fun n => a ((k ∘ ψ) n) • y (ψ n)) := by
      funext n
      simp only [Function.comp_apply, hxy]
    rw [he] at hw'
    have hy' : Tendsto (fun n => a ((k ∘ ψ) n) • y (ψ n)) atTop (𝓝 (r • z)) :=
      (ha.comp hkψ).smul (hy.comp hψ.tendsto_atTop)
    exact ⟨w, hw, tendsto_nhds_unique hw' hy'⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hhit : ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∃ y ∈ Metric.ball x ε, y ∈ cube m ∧ T n y + c ∈ B := by
      intro ε hε
      filter_upwards [ht'.eventually (gt_mem_nhds (boxZero_pos hQ hx hε))] with n hn
      apply boxZero_hit (T n) c hQ h Metric.isOpen_ball
      rw [tv_comm]
      exact hn
    obtain ⟨k, y, hk, hy, hp⟩ := boxZero_select (x := x)
      (fun n y => y ∈ cube m ∧ T n y + c ∈ B) hhit
    have hb : ∀ n, T (k n) (y n) + c ∈ B := fun n => (hp n).2
    obtain ⟨z, hz, ψ, hψ, hzlim⟩ := h.compact.tendsto_subseq hb
    have hkψ := hk.comp hψ.tendsto_atTop
    have h1 := (ha.comp hkψ).smul hzlim
    have h2 := hlim (k ∘ ψ) (y ∘ ψ) hkψ (hy.comp hψ.tendsto_atTop)
    exact ⟨z, hz, tendsto_nhds_unique h1 h2⟩

private lemma boxZero_normalized_limit {m : ℕ} {B : Set (Vec m)} (h : ConvexBody B)
    (c : Vec m) (T : ℕ → (Vec m ≃ₗ[ℝ] Vec m))
    (ht : Tendsto (fun n => tv (unif B)
      (unif ((fun x => T n x + c) '' cube m))) atTop (𝓝 0)) :
    ∃ (r : ℝ) (F : Vec m →L[ℝ] Vec m), r + ‖F‖ = 1 ∧
      (fun z => r • z) '' B = (fun x => F x + r • c) '' cube m := by
  let L : ℕ → (Vec m →L[ℝ] Vec m) :=
    fun n => (T n).toContinuousLinearEquiv.toContinuousLinearMap
  let a : ℕ → ℝ := fun n => (1 + ‖L n‖)⁻¹
  let u : ℕ → ℝ × (Vec m →L[ℝ] Vec m) := fun n => (a n, a n • L n)
  have ha (n : ℕ) : 0 < a n := by
    dsimp only [a]
    positivity
  have hab (n : ℕ) : a n + ‖a n • L n‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (ha n).le]
    calc
      _ = a n * (1 + ‖L n‖) := by ring
      _ = 1 := inv_mul_cancel₀ (by positivity : (1 + ‖L n‖ : ℝ) ≠ 0)
  have hub (n : ℕ) : u n ∈ Metric.closedBall (0 : ℝ × (Vec m →L[ℝ] Vec m)) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖(a n, a n • L n)‖ ≤ 1
    rw [Prod.norm_def]
    change max ‖a n‖ ‖a n • L n‖ ≤ 1
    rw [Real.norm_of_nonneg (ha n).le, max_le_iff]
    constructor <;> linarith [ha n, hab n, norm_nonneg (a n • L n)]
  obtain ⟨⟨r, F⟩, _, φ, hφ, hu⟩ :=
    (isCompact_closedBall (0 : ℝ × (Vec m →L[ℝ] Vec m)) 1).tendsto_subseq hub
  have hr : Tendsto (fun n => a (φ n)) atTop (𝓝 r) :=
    (continuous_fst.tendsto (r, F)).comp hu
  have hF : Tendsto (fun n => a (φ n) • L (φ n)) atTop (𝓝 F) :=
    (continuous_snd.tendsto (r, F)).comp hu
  have he : r + ‖F‖ = 1 := by
    have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (r + ‖F‖)) := by
      simpa only [hab] using hr.add hF.norm
    exact tendsto_nhds_unique hc tendsto_const_nhds
  refine ⟨r, F, he, ?_⟩
  exact boxZero_limit h c (T ∘ φ) (a ∘ φ) r F hr hF
    (ht.comp hφ.tendsto_atTop)

private lemma boxZero_scale_ne_zero {m : ℕ} {B : Set (Vec m)}
    (c : Vec m) (r : ℝ) (F : Vec m →L[ℝ] Vec m)
    (hn : r + ‖F‖ = 1)
    (he : (fun z => r • z) '' B = (fun x => F x + r • c) '' cube m) :
    r ≠ 0 := by
  intro hr
  have hf : F = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    let b : ℝ := (1 + ‖x‖)⁻¹
    have hb : 0 < b := by
      dsimp only [b]
      positivity
    have hx : b • x ∈ cube m := by
      rw [boxZero_cube_eq, Metric.mem_closedBall, dist_zero_right,
        norm_smul, Real.norm_of_nonneg hb.le]
      dsimp only [b]
      rw [inv_mul_le_iff₀ (by positivity : (0 : ℝ) < 1 + ‖x‖)]
      linarith
    have hm : F (b • x) + r • c ∈ (fun z => r • z) '' B := by
      rw [he]
      exact ⟨b • x, hx, rfl⟩
    obtain ⟨z, _, hz⟩ := hm
    change r • z = F (b • x) + r • c at hz
    rw [hr, zero_smul, zero_smul, add_zero, map_smul] at hz
    change F x = 0
    exact (smul_eq_zero.mp hz.symm).resolve_left hb.ne'
  simp [hr, hf] at hn

private lemma boxZero_surjective {m : ℕ} {B : Set (Vec m)} (h : ConvexBody B)
    (G : Vec m →ₗ[ℝ] Vec m) (c : Vec m)
    (he : B = (fun x => G x + c) '' cube m) :
    Function.Surjective G := by
  obtain ⟨x, hx⟩ := h.interior_nonempty
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hxB : x ∈ B := interior_subset hx
  rw [he] at hxB
  obtain ⟨u, _, hu⟩ := hxB
  change G u + c = x at hu
  intro y
  let t : ℝ := δ / (‖y‖ + 1)
  have ht : 0 < t := by
    dsimp only [t]
    positivity
  have hy : t • y + x ∈ B := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg ht.le]
    calc
      _ < t * (‖y‖ + 1) := mul_lt_mul_of_pos_left (by linarith) ht
      _ = δ := div_mul_cancel₀ _ (by positivity : ‖y‖ + 1 ≠ 0)
  rw [he] at hy
  obtain ⟨v, _, hv⟩ := hy
  change G v + c = t • y + x at hv
  have hd : G v - G u = t • y := by
    calc
      _ = (G v + c) - (G u + c) := by abel
      _ = t • y := by rw [hv, hu, add_sub_cancel_right]
  refine ⟨t⁻¹ • (v - u), ?_⟩
  rw [map_smul, map_sub, hd, inv_smul_smul₀ ht.ne']

private lemma boxZero_of_limit {m : ℕ} {B : Set (Vec m)} (h : ConvexBody B)
    (c : Vec m) (r : ℝ) (F : Vec m →L[ℝ] Vec m)
    (hn : r + ‖F‖ = 1)
    (he : (fun z => r • z) '' B = (fun x => F x + r • c) '' cube m) :
    Parallelepiped B := by
  have hr := boxZero_scale_ne_zero c r F hn he
  let G : Vec m →ₗ[ℝ] Vec m := r⁻¹ • F.toLinearMap
  have hG (x : Vec m) : r • (G x + c) = F x + r • c := by
    change r • (r⁻¹ • F x + c) = F x + r • c
    rw [smul_add, smul_inv_smul₀ hr]
  have hcan : Function.Injective (fun z : Vec m => r • z) := by
    intro x y hxy
    simpa only [inv_smul_smul₀ hr] using congrArg (fun z : Vec m => r⁻¹ • z) hxy
  have hB : B = (fun x => G x + c) '' cube m := by
    ext z
    constructor
    · intro hz
      have hm : r • z ∈ (fun x => F x + r • c) '' cube m := by
        rw [← he]
        exact ⟨z, hz, rfl⟩
      obtain ⟨x, hx, hxe⟩ := hm
      exact ⟨x, hx, hcan ((hG x).trans hxe)⟩
    · rintro ⟨x, hx, rfl⟩
      have hm : F x + r • c ∈ (fun z => r • z) '' B := by
        rw [he]
        exact ⟨x, hx, rfl⟩
      obtain ⟨z, hz, hze⟩ := hm
      have hz' : z = G x + c := hcan (hze.trans (hG x).symm)
      change G x + c ∈ B
      rw [← hz']
      exact hz
  have hs := boxZero_surjective h G c hB
  have hi : Function.Injective G := by
    first
    | exact LinearMap.injective_iff_surjective.mpr hs
    | exact (LinearMap.injective_iff_surjective G).mpr hs
  exact ⟨LinearEquiv.ofBijective G ⟨hi, hs⟩, c, hB⟩

/-- Distance zero is attained. -/
theorem boxDist_eq_zero_iff {m : ℕ} {B : Set (Vec m)} (h : ConvexBody B) :
    boxDist B = 0 ↔ Parallelepiped B := by
  constructor
  · intro h0
    obtain ⟨T, ht⟩ := boxZero_approx h0
    obtain ⟨r, F, hn, he⟩ :=
      boxZero_normalized_limit h (mean (unif B)) T ht
    exact boxZero_of_limit h (mean (unif B)) r F hn he
  · rintro ⟨T, c, hB⟩
    rw [hB, boxDist_image T c (boxZero_cube m), boxZero_cube_dist]

end CubeMarginal
