-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

theorem tv_nonneg {E : Type*} [MeasureSpace E] (f g : E → ℝ) : 0 ≤ tv f g := by
  unfold tv
  exact div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)

theorem tv_comm {E : Type*} [MeasureSpace E] (f g : E → ℝ) : tv f g = tv g f := by
  unfold tv
  exact congrArg (· / 2) (integral_congr_ae (ae_of_all _ fun _ => abs_sub_comm _ _))

theorem tv_triangle {E : Type*} [MeasureSpace E] {f g h : E → ℝ} (hf : Integrable f)
    (hg : Integrable g) (hh : Integrable h) : tv f h ≤ tv f g + tv g h := by
  unfold tv
  rw [← add_div, ← integral_add (hf.sub' hg).abs (hg.sub' hh).abs]
  exact div_le_div_of_nonneg_right (integral_mono (hf.sub' hh).abs
    ((hf.sub' hg).abs.add (hg.sub' hh).abs) fun x => abs_sub_le _ _ _) (by norm_num)

private lemma tvBasic_integrable {E : Type*} [MeasureSpace E] {f : E → ℝ}
    (hf : (∫ x, f x) = 1) : Integrable f := by
  apply Integrable.of_integral_ne_zero
  rw [hf]
  exact one_ne_zero

theorem unif_facts {m : ℕ} {B : Set (Vec m)} (h : ConvexBody B) :
    0 < volume.real B ∧ MeasurableSet B ∧ Integrable (unif B) ∧ (∫ y, unif B y) = 1 := by
  have hpos : 0 < volume.real B := by
    rw [Measure.real_def]
    exact ENNReal.toReal_pos
      (Measure.measure_pos_of_nonempty_interior volume h.interior_nonempty).ne'
      h.compact.measure_ne_top
  have hm : MeasurableSet B := h.compact.measurableSet
  have hint : (∫ y, unif B y) = 1 := by
    rw [unif, integral_indicator_const _ hm, smul_eq_mul, mul_inv_cancel₀ hpos.ne']
  exact ⟨hpos, hm, tvBasic_integrable hint, hint⟩

private lemma tvBasic_unif_nonneg {E : Type*} [MeasureSpace E] (A : Set E) (x : E) :
    0 ≤ unif A x := by
  unfold unif
  exact Set.indicator_nonneg (fun _ _ => inv_nonneg.mpr measureReal_nonneg) x

-- For densities of mass one, total variation is one minus their overlap.
private lemma tvBasic_overlap {E : Type*} [MeasureSpace E] {f g : E → ℝ}
    (hf : (∫ x, f x) = 1) (hg : (∫ x, g x) = 1) :
    tv f g = 1 - ∫ x, min (f x) (g x) := by
  have fi := tvBasic_integrable hf
  have gi := tvBasic_integrable hg
  have mi : Integrable (fun x => min (f x) (g x)) := fi.inf gi
  have he : (fun x => |f x - g x|) = fun x => f x + g x - 2 * min (f x) (g x) := by
    funext x
    rcases le_total (f x) (g x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have si : Integrable (fun x => f x + g x) := fi.add gi
  rw [tv, he, integral_sub si (mi.const_mul _), integral_add fi gi,
    integral_const_mul, hf, hg]
  ring

theorem tv_unif_le_one {m : ℕ} {A B : Set (Vec m)} (hA : ConvexBody A) (hB : ConvexBody B) :
    tv (unif A) (unif B) ≤ 1 := by
  rw [tvBasic_overlap (unif_facts hA).2.2.2 (unif_facts hB).2.2.2]
  exact sub_le_self _ (integral_nonneg fun x =>
    le_min (tvBasic_unif_nonneg A x) (tvBasic_unif_nonneg B x))

private lemma tvBasic_affine_injective {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m) (c : Vec m) :
    Function.Injective (fun y => T y + c) := by
  intro x y h
  exact T.injective (add_right_cancel h)

private lemma tvBasic_volume_image {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m) (c : Vec m)
    (A : Set (Vec m)) :
    volume.real ((fun y => T y + c) '' A) =
      |(T : Vec m →ₗ[ℝ] Vec m).det| * volume.real A := by
  have hlin : volume (T '' A) =
      ENNReal.ofReal |(T : Vec m →ₗ[ℝ] Vec m).det| * volume A :=
    Measure.addHaar_image_linearMap (volume : Measure (Vec m))
      (T : Vec m →ₗ[ℝ] Vec m) A
  simp only [Measure.real_def]
  rw [← Set.image_image (fun z : Vec m => z + c) T A,
    Set.image_add_right, measure_preimage_add_right, hlin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]

private lemma tvBasic_det_mul_unif {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m) (c : Vec m)
    (A : Set (Vec m)) (y : Vec m) :
    |(T : Vec m →ₗ[ℝ] Vec m).det| * unif ((fun z => T z + c) '' A) (T y + c) =
      unif A y := by
  have hd : |(T : Vec m →ₗ[ℝ] Vec m).det| ≠ 0 :=
    (abs_pos.mpr T.isUnit_det'.ne_zero).ne'
  have hm : T y + c ∈ (fun z => T z + c) '' A ↔ y ∈ A :=
    (tvBasic_affine_injective T c).mem_set_image (s := A) (a := y)
  unfold unif
  by_cases hy : y ∈ A
  · rw [Set.indicator_of_mem (hm.mpr hy), Set.indicator_of_mem hy,
      tvBasic_volume_image T c A, mul_inv, mul_inv_cancel_left₀ hd]
  · rw [Set.indicator_of_notMem (mt hm.mp hy), Set.indicator_of_notMem hy, mul_zero]

private lemma tvBasic_integral_affine {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m) (c : Vec m)
    (f : Vec m → ℝ) :
    (∫ z, f z) = ∫ y, |(T : Vec m →ₗ[ℝ] Vec m).det| * f (T y + c) := by
  let L : Vec m →L[ℝ] Vec m :=
    LinearMap.toContinuousLinearMap (T : Vec m →ₗ[ℝ] Vec m)
  have hd : ∀ y ∈ (univ : Set (Vec m)),
      HasFDerivWithinAt (fun z => T z + c) L univ y := by
    intro y _
    exact (L.hasFDerivAt.add_const c).hasFDerivWithinAt
  have himg : (fun y => T y + c) '' univ = univ := by
    rw [Set.image_univ, Set.range_eq_univ]
    intro z
    exact ⟨T.symm (z - c), by simp only [T.apply_symm_apply, sub_add_cancel]⟩
  have hdet : L.det = (T : Vec m →ₗ[ℝ] Vec m).det := rfl
  have h := integral_image_eq_integral_abs_det_fderiv_smul volume MeasurableSet.univ
    hd (tvBasic_affine_injective T c).injOn f
  rw [himg, hdet] at h
  simp only [Measure.restrict_univ, smul_eq_mul] at h
  exact h

/-- Invariance under invertible affine maps. -/
theorem tv_unif_image {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m) (c : Vec m) (A B : Set (Vec m)) :
    tv (unif ((fun y => T y + c) '' A)) (unif ((fun y => T y + c) '' B)) =
      tv (unif A) (unif B) := by
  unfold tv
  rw [tvBasic_integral_affine T c]
  refine congrArg (· / 2) (integral_congr_ae (ae_of_all _ fun y => ?_))
  simp only [← tvBasic_det_mul_unif T c A y, ← tvBasic_det_mul_unif T c B y,
    ← mul_sub, abs_mul, abs_abs]

private lemma tvBasic_unif_pi {ι : Type} [Fintype ι] {s : ι → ℕ}
    (A : (i : ι) → Set (Vec (s i))) :
    unif {w : Sum' s | ∀ i, w i ∈ A i} =
      fun w : Sum' s => ∏ i, unif (A i) (w i) := by
  have hvol : volume.real {w : Sum' s | ∀ i, w i ∈ A i} =
      ∏ i, volume.real (A i) := by
    have he : {w : Sum' s | ∀ i, w i ∈ A i} = Set.pi Set.univ A := by
      ext w
      simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
    rw [he]
    simp only [Measure.real_def, volume_pi_pi, ENNReal.toReal_prod]
  funext w
  unfold unif
  by_cases hw : w ∈ {v : Sum' s | ∀ i, v i ∈ A i}
  · rw [Set.indicator_of_mem hw, hvol, ← Finset.prod_inv_distrib]
    change ∀ i, w i ∈ A i at hw
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Set.indicator_of_mem (hw i)]
  · rw [Set.indicator_of_notMem hw]
    change ¬ ∀ i, w i ∈ A i at hw
    obtain ⟨i, hi⟩ := not_forall.mp hw
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [Set.indicator_of_notMem hi]

private lemma tvBasic_pi_mass {ι : Type} [Fintype ι] {s : ι → ℕ}
    {A : (i : ι) → Set (Vec (s i))} (hA : ∀ i, ConvexBody (A i)) :
    (∫ w : Sum' s, unif {v : Sum' s | ∀ i, v i ∈ A i} w) = 1 := by
  rw [tvBasic_unif_pi A]
  refine (integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (E := fun i => Vec (s i))
    (fun i => unif (A i))).trans ?_
  exact Finset.prod_eq_one fun i _ => (unif_facts (hA i)).2.2.2

private lemma tvBasic_overlap_upper {E : Type*} [MeasureSpace E] {f g p : E → ℝ}
    (hf : (∫ x, f x) = 1) (hg : (∫ x, g x) = 1)
    (hp : ∀ x, 0 ≤ p x) (hle : ∀ x, p x ≤ min (f x) (g x)) :
    tv f g ≤ 1 - ∫ x, p x := by
  rw [tvBasic_overlap hf hg]
  have mi : Integrable (fun x => min (f x) (g x)) :=
    (tvBasic_integrable hf).inf (tvBasic_integrable hg)
  exact sub_le_sub_left
    (integral_mono_of_nonneg (ae_of_all _ hp) mi (ae_of_all _ hle)) 1

private lemma tvBasic_prod_min_le {ι : Type} [Fintype ι] (a b : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    (∏ i, min (a i) (b i)) ≤ min (∏ i, a i) (∏ i, b i) := by
  have hm : ∀ i ∈ (Finset.univ : Finset ι), 0 ≤ min (a i) (b i) :=
    fun i _ => le_min (ha i) (hb i)
  exact le_min
    (Finset.prod_le_prod₀ hm (fun i _ => min_le_left _ _))
    (Finset.prod_le_prod₀ hm (fun i _ => min_le_right _ _))

private lemma tvBasic_prod_overlap_integral {ι : Type} [Fintype ι] {s : ι → ℕ}
    {A B : (i : ι) → Set (Vec (s i))}
    (hA : ∀ i, ConvexBody (A i)) (hB : ∀ i, ConvexBody (B i)) :
    (∏ i, (1 - tv (unif (A i)) (unif (B i)))) =
      ∫ w : Sum' s, ∏ i, min (unif (A i) (w i)) (unif (B i) (w i)) := by
  symm
  refine (integral_fintype_prod_volume_eq_prod (𝕜 := ℝ) (E := fun i => Vec (s i))
    (fun i x => min (unif (A i) x) (unif (B i) x))).trans ?_
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [tvBasic_overlap (unif_facts (hA i)).2.2.2 (unif_facts (hB i)).2.2.2,
    sub_sub_cancel]

private lemma tvBasic_compl_prod_le {ι : Type} (d : ι → ℝ)
    (hd0 : ∀ i, 0 ≤ d i) (hd1 : ∀ i, d i ≤ 1) (t : Finset ι) :
    1 - (∏ i ∈ t, (1 - d i)) ≤ ∑ i ∈ t, d i := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hp : (∏ j ∈ t, (1 - d j)) ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => sub_nonneg.mpr (hd1 j))
        (fun j _ => sub_le_self _ (hd0 j))
    calc
      _ = d i * (∏ j ∈ t, (1 - d j)) + (1 - (∏ j ∈ t, (1 - d j))) := by ring
      _ ≤ _ := add_le_add (mul_le_of_le_one_right (hd0 i) hp) ih

/-- The distance of products is at most the sum of the distances. -/
theorem tv_unif_pi {ι : Type} [Fintype ι] {s : ι → ℕ} {A B : (i : ι) → Set (Vec (s i))}
    (hA : ∀ i, ConvexBody (A i)) (hB : ∀ i, ConvexBody (B i)) :
    tv (unif {w : Sum' s | ∀ i, w i ∈ A i}) (unif {w : Sum' s | ∀ i, w i ∈ B i}) ≤
      ∑ i, tv (unif (A i)) (unif (B i)) := by
  refine le_trans ?_ (tvBasic_compl_prod_le
    (fun i => tv (unif (A i)) (unif (B i)))
    (fun i => tv_nonneg _ _)
    (fun i => tv_unif_le_one (hA i) (hB i)) Finset.univ)
  rw [tvBasic_prod_overlap_integral hA hB]
  refine tvBasic_overlap_upper (tvBasic_pi_mass hA) (tvBasic_pi_mass hB) ?_ ?_
  · intro w
    exact Finset.prod_nonneg fun i _ =>
      le_min (tvBasic_unif_nonneg (A i) (w i)) (tvBasic_unif_nonneg (B i) (w i))
  · intro w
    rw [tvBasic_unif_pi A, tvBasic_unif_pi B]
    exact tvBasic_prod_min_le (fun i => unif (A i) (w i)) (fun i => unif (B i) (w i))
      (fun i => tvBasic_unif_nonneg (A i) (w i))
      (fun i => tvBasic_unif_nonneg (B i) (w i))

end CubeMarginal
