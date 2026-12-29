-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.KernelDefs
public import CubeMarginal.Core.KernelLineDefs

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CubeMarginal

private lemma kernelSegLaw_segProb {a b : ℝ} (h : a < b) :
    IsProbabilityMeasure (segProb a b) := by
  refine ⟨?_⟩
  rw [segProb, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc]
  exact ENNReal.inv_mul_cancel
    (ENNReal.ofReal_ne_zero_iff.mpr (sub_pos.mpr h)) ENNReal.ofReal_ne_top

private lemma kernelSegLaw_unit :
    segProb 0 1 = volume.restrict (Icc (0 : ℝ) 1) := by
  simp [segProb]

private lemma kernelSegLaw_source (a b : ℝ) :
    MeasurePreserving (fun t : ℝ × ℝ × ℝ =>
      let σ := t.1 + t.2.1
      let lo := max a (σ - b)
      let hi := min b (σ - a)
      (t.1, t.2.1, lo + t.2.2 * (hi - lo), σ - (lo + t.2.2 * (hi - lo))))
      ((segProb a b).prod ((segProb a b).prod (segProb 0 1))) (segLaw a b) := by
  refine ⟨?_, rfl⟩
  fun_prop

private lemma kernelSegLaw_probability {a b : ℝ} (h : a < b) :
    IsProbabilityMeasure (segLaw a b) := by
  letI : IsProbabilityMeasure (segProb a b) := kernelSegLaw_segProb h
  letI : IsProbabilityMeasure (segProb 0 1) := kernelSegLaw_segProb zero_lt_one
  refine ⟨?_⟩
  unfold segLaw
  rw [Measure.map_apply (kernelSegLaw_source a b).measurable MeasurableSet.univ,
    preimage_univ, measure_univ]

private lemma kernelSegLaw_first {a b : ℝ} (h : a < b) :
    MeasurePreserving Four.x (segLaw a b) (segProb a b) := by
  letI : IsProbabilityMeasure (segProb a b) := kernelSegLaw_segProb h
  letI : IsProbabilityMeasure (segProb 0 1) := kernelSegLaw_segProb zero_lt_one
  have hx : Measurable (Four.x (E := ℝ)) := measurable_fst
  refine ⟨hx, ?_⟩
  unfold segLaw
  rw [Measure.map_map hx (kernelSegLaw_source a b).measurable]
  exact (measurePreserving_fst (μ := segProb a b)
    (ν := (segProb a b).prod (segProb 0 1))).map_eq

private lemma kernelSegLaw_prod_swap (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    MeasurePreserving (fun t : ℝ × ℝ × ℝ => (t.2.1, t.1, t.2.2))
      (μ.prod (μ.prod ν)) (μ.prod (μ.prod ν)) := by
  have e := measurePreserving_prodAssoc μ μ ν
  have hs : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) :=
    Measure.measurePreserving_swap
  exact e.comp ((hs.prod (MeasurePreserving.id ν)).comp
    (e.symm MeasurableEquiv.prodAssoc))

private lemma kernelSegLaw_swap {a b : ℝ} (h : a < b) :
    MeasurePreserving Four.swap (segLaw a b) (segLaw a b) := by
  letI : IsProbabilityMeasure (segProb a b) := kernelSegLaw_segProb h
  letI : IsProbabilityMeasure (segProb 0 1) := kernelSegLaw_segProb zero_lt_one
  refine (kernelSegLaw_source a b).of_semiconj
    (kernelSegLaw_prod_swap (segProb a b) (segProb 0 1)) ?_ ?_
  · intro t
    simp only [Four.swap, add_comm t.2.1 t.1]
  · unfold Four.swap
    fun_prop

private lemma kernelSegLaw_sum (a b : ℝ) :
    ∀ᵐ z ∂segLaw a b, z.x + z.y = z.u + z.v := by
  have hm : MeasurableSet {z : Four ℝ | z.x + z.y = z.u + z.v} := by
    unfold Four.x Four.y Four.u Four.v
    apply measurableSet_eq_fun <;> fun_prop
  unfold segLaw
  rw [ae_map_iff (kernelSegLaw_source a b).aemeasurable hm]
  refine ae_of_all _ fun t => ?_
  dsimp only [Four.x, Four.y, Four.u, Four.v]
  ring

private lemma kernelSegLaw_bounds {a b s : ℝ} (h : a < b)
    (hs : s ∈ Icc (a + a) (b + b)) :
    max a (s - b) ≤ min b (s - a) := by
  rcases hs with ⟨hs₁, hs₂⟩
  exact max_le (le_min h.le (by linarith)) (le_min (by linarith) (by linarith))

private lemma kernelSegLaw_translate {a b : ℝ} (h : a < b)
    (x : ℝ) (f : ℝ → ℝ) :
    (∫ y in Icc a b, f (x + y)) = ∫ s in Icc (a + x) (b + x), f s := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h.le,
    intervalIntegral.integral_comp_add_left f x,
    intervalIntegral.integral_of_le (add_le_add (le_refl x) h.le),
    add_comm x a, add_comm x b, integral_Icc_eq_integral_Ioc]

private lemma kernelSegLaw_slice (G : ℝ × ℝ → ℝ) (S : Set (ℝ × ℝ))
    (v : ℝ → ℝ × ℝ) (D : Set ℝ) {T : Set ℝ}
    (hv : v ⁻¹' S = T) (hT : MeasurableSet T) :
    (∫ x in D, S.indicator G (v x)) = ∫ x in D ∩ T, G (v x) := by
  calc
    _ = ∫ x in D, (v ⁻¹' S).indicator (G ∘ v) x := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      exact (Set.indicator_comp_right (s := S) v (g := G) (x := x)).symm
    _ = _ := by
      rw [hv, setIntegral_indicator hT]
      <;> rfl

-- Translate y to the sum s for fixed x, then interchange x and s.
private lemma kernelSegLaw_shear {a b : ℝ} (h : a < b)
    (G : ℝ × ℝ → ℝ) (hG : Measurable G) {C : ℝ}
    (hC : ∀ p, ‖G p‖ ≤ C) :
    (∫ x in Icc a b, ∫ y in Icc a b, G (x, x + y)) =
      ∫ s in Icc (a + a) (b + b),
        ∫ x in Icc (max a (s - b)) (min b (s - a)), G (x, s) := by
  let S : Set (ℝ × ℝ) := (fun p : ℝ × ℝ => p.2 - p.1) ⁻¹' Icc a b
  have hm : Measurable (fun p : ℝ × ℝ => p.2 - p.1) := by fun_prop
  have hS : MeasurableSet S := measurableSet_Icc.preimage hm
  have hi : Integrable G ((volume.restrict (Icc a b)).prod
      (volume.restrict (Icc (a + a) (b + b)))) :=
    Integrable.of_bound hG.aestronglyMeasurable C (ae_of_all _ hC)
  calc
    _ = ∫ x in Icc a b, ∫ s in Icc (a + a) (b + b),
        S.indicator G (x, s) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro x hx
      have hp : (fun s : ℝ => (x, s)) ⁻¹' S = Icc (a + x) (b + x) :=
        preimage_sub_const_Icc x a b
      have hsub : Icc (a + x) (b + x) ⊆ Icc (a + a) (b + b) :=
        Icc_subset_Icc (add_le_add le_rfl hx.1) (add_le_add le_rfl hx.2)
      have he := kernelSegLaw_slice G S (fun s => (x, s))
        (Icc (a + a) (b + b)) hp measurableSet_Icc
      rw [Set.inter_eq_right.mpr hsub] at he
      exact (kernelSegLaw_translate h x (fun s => G (x, s))).trans he.symm
    _ = ∫ s in Icc (a + a) (b + b), ∫ x in Icc a b,
        S.indicator G (x, s) := by
      exact integral_integral_swap (f := fun x s => S.indicator G (x, s))
        (hi.indicator hS)
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro s _
      have hp : (fun x : ℝ => (x, s)) ⁻¹' S = Icc (s - b) (s - a) :=
        preimage_const_sub_Icc s a b
      have he := kernelSegLaw_slice G S (fun x => (x, s))
        (Icc a b) hp measurableSet_Icc
      rw [Icc_inter_Icc] at he
      exact he

-- Keeping the length as a factor also covers the degenerate segments.
private lemma kernelSegLaw_affine {l r : ℝ} (hlr : l ≤ r) (f : ℝ → ℝ) :
    (∫ x in Icc l r, f x) =
      (r - l) * ∫ t in Icc (0 : ℝ) 1, f (l + t * (r - l)) := by
  have he := intervalIntegral.mul_integral_comp_add_mul
    (a := 0) (b := 1) (f := f) (r - l) l
  rw [mul_zero, add_zero, mul_one, show l + (r - l) = r by ring,
    intervalIntegral.integral_of_le hlr,
    intervalIntegral.integral_of_le zero_le_one] at he
  simpa only [integral_Icc_eq_integral_Ioc, mul_comm (r - l)] using he.symm

private lemma kernelSegLaw_average {a b : ℝ} (h : a < b) (f : ℝ → ℝ) :
    (∫ x, f x ∂segProb a b) = (b - a)⁻¹ * ∫ x in Icc a b, f x := by
  rw [segProb, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h.le), smul_eq_mul]

private lemma kernelSegLaw_square {a b : ℝ} (h : a < b)
    (G : ℝ × ℝ → ℝ) (hG : Measurable G) {C : ℝ}
    (hC : ∀ p, ‖G p‖ ≤ C) :
    (∫ x, ∫ y, G (x, x + y) ∂segProb a b ∂segProb a b) =
      (b - a)⁻¹ * ((b - a)⁻¹ *
        ∫ s in Icc (a + a) (b + b),
          let l := max a (s - b)
          let r := min b (s - a)
          (r - l) * ∫ t in Icc (0 : ℝ) 1, G (l + t * (r - l), s)) := by
  simp only [kernelSegLaw_average h]
  rw [integral_const_mul, kernelSegLaw_shear h G hG hC]
  refine congrArg (fun v : ℝ => (b - a)⁻¹ * ((b - a)⁻¹ * v)) ?_
  apply setIntegral_congr_fun measurableSet_Icc
  intro s hs
  exact kernelSegLaw_affine (kernelSegLaw_bounds h hs) (fun x => G (x, s))

private lemma kernelSegLaw_triple (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (k : ℝ × ℝ × ℝ → ℝ) (hk : Measurable k) {C : ℝ}
    (hC : ∀ t, ‖k t‖ ≤ C) :
    (∫ t, k t ∂μ.prod (μ.prod ν)) =
      ∫ x, ∫ y, ∫ w, k (x, y, w) ∂ν ∂μ ∂μ := by
  have hi : Integrable k (μ.prod (μ.prod ν)) :=
    Integrable.of_bound hk.aestronglyMeasurable C (ae_of_all _ hC)
  rw [integral_prod k hi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hx : Measurable (fun p : ℝ × ℝ => k (x, p)) :=
    hk.comp (measurable_prodMk_left (x := x))
  have hix : Integrable (fun p : ℝ × ℝ => k (x, p)) (μ.prod ν) :=
    Integrable.of_bound hx.aestronglyMeasurable C
      (ae_of_all _ fun p => hC (x, p))
  exact integral_prod (fun p : ℝ × ℝ => k (x, p)) hix

private lemma kernelSegLaw_resample {a b : ℝ} (h : a < b)
    (g : (ℝ × ℝ) × ℝ → ℝ) (hg : Measurable g) {C : ℝ}
    (hC : ∀ p, ‖g p‖ ≤ C) :
    (∫ t : ℝ × ℝ × ℝ, g ((t.1, t.1 + t.2.1), t.2.2)
      ∂(segProb a b).prod ((segProb a b).prod (segProb 0 1))) =
      (b - a)⁻¹ * ((b - a)⁻¹ *
        ∫ s in Icc (a + a) (b + b),
          let l := max a (s - b)
          let r := min b (s - a)
          (r - l) * ∫ t in Icc (0 : ℝ) 1, ∫ w in Icc (0 : ℝ) 1,
            g ((l + t * (r - l), s), w)) := by
  letI : IsProbabilityMeasure (segProb a b) := kernelSegLaw_segProb h
  letI : IsProbabilityMeasure (segProb 0 1) := kernelSegLaw_segProb zero_lt_one
  let G : ℝ × ℝ → ℝ := fun p => ∫ w, g (p, w) ∂segProb 0 1
  have hG : Measurable G :=
    (hg.stronglyMeasurable.integral_prod_right' (ν := segProb 0 1)).measurable
  have hGC : ∀ p, ‖G p‖ ≤ C := by
    intro p
    have he := norm_integral_le_of_norm_le_const (μ := segProb 0 1)
      (f := fun w => g (p, w)) (C := C) (ae_of_all _ fun w => hC (p, w))
    simpa only [G, probReal_univ, mul_one] using he
  calc
    _ = ∫ x, ∫ y, G (x, x + y) ∂segProb a b ∂segProb a b := by
      exact kernelSegLaw_triple (segProb a b) (segProb 0 1)
        (fun t => g ((t.1, t.1 + t.2.1), t.2.2))
        (by fun_prop) (C := C)
        (fun t => hC ((t.1, t.1 + t.2.1), t.2.2))
    _ = _ := by
      rw [kernelSegLaw_square h G hG hGC]
      simp only [G, kernelSegLaw_unit]

-- Given the sum, both pairs use independent uniform parameters on [0,1].
private lemma kernelSegLaw_integral {a b : ℝ} (h : a < b)
    (F : Four ℝ → ℝ) (hF : Measurable F) {C : ℝ}
    (hC : ∀ z, ‖F z‖ ≤ C) :
    (∫ z, F z ∂segLaw a b) =
      (b - a)⁻¹ * ((b - a)⁻¹ *
        ∫ s in Icc (a + a) (b + b),
          let l := max a (s - b)
          let r := min b (s - a)
          let u := fun t : ℝ => l + t * (r - l)
          (r - l) * ∫ t in Icc (0 : ℝ) 1, ∫ w in Icc (0 : ℝ) 1,
            F (u t, s - u t, u w, s - u w)) := by
  let u : ℝ → ℝ → ℝ := fun s w =>
    max a (s - b) + w * (min b (s - a) - max a (s - b))
  let g : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    F (p.1.1, p.1.2 - p.1.1, u p.1.2 p.2, p.1.2 - u p.1.2 p.2)
  have hg : Measurable g := by
    unfold g u
    fun_prop
  have hgc : ∀ p, ‖g p‖ ≤ C := by
    intro p
    exact hC (p.1.1, p.1.2 - p.1.1, u p.1.2 p.2, p.1.2 - u p.1.2 p.2)
  have he := kernelSegLaw_resample h g hg hgc
  unfold segLaw
  rw [integral_map (kernelSegLaw_source a b).aemeasurable hF.aestronglyMeasurable]
  simpa only [g, u, add_sub_cancel_left] using he

private lemma kernelSegLaw_uniform_flip (s : ℝ) (u : ℝ → ℝ)
    (hu : Measurable u) (F : Four ℝ → ℝ) (hF : Measurable F)
    {C : ℝ} (hC : ∀ z, ‖F z‖ ≤ C) :
    (∫ t in Icc (0 : ℝ) 1, ∫ w in Icc (0 : ℝ) 1,
      F (u w, s - u w, u t, s - u t)) =
      ∫ t in Icc (0 : ℝ) 1, ∫ w in Icc (0 : ℝ) 1,
        F (u t, s - u t, u w, s - u w) := by
  have hm : Measurable (fun p : ℝ × ℝ =>
      F (u p.2, s - u p.2, u p.1, s - u p.1)) := by
    fun_prop
  refine integral_integral_swap
    (f := fun t w => F (u w, s - u w, u t, s - u t)) ?_
  exact Integrable.of_bound hm.aestronglyMeasurable C
    (ae_of_all _ fun p => hC (u p.2, s - u p.2, u p.1, s - u p.1))

private lemma kernelSegLaw_flip_integral {a b : ℝ} (h : a < b)
    (F : Four ℝ → ℝ) (hF : Measurable F) {C : ℝ}
    (hC : ∀ z, ‖F z‖ ≤ C) :
    (∫ z, F (Four.flip z) ∂segLaw a b) = ∫ z, F z ∂segLaw a b := by
  have hm : Measurable (Four.flip (E := ℝ)) := by
    unfold Four.flip
    fun_prop
  rw [kernelSegLaw_integral h (fun z => F (Four.flip z)) (hF.comp hm)
      (C := C) (fun z => hC (Four.flip z)),
    kernelSegLaw_integral h F hF hC]
  refine congrArg (fun v : ℝ => (b - a)⁻¹ * ((b - a)⁻¹ * v)) ?_
  apply setIntegral_congr_fun measurableSet_Icc
  intro s _
  let l := max a (s - b)
  let r := min b (s - a)
  refine congrArg (fun v : ℝ => (r - l) * v) ?_
  exact kernelSegLaw_uniform_flip s (fun t => l + t * (r - l))
    (by fun_prop) F hF hC

private lemma kernelSegLaw_flip {a b : ℝ} (h : a < b) :
    MeasurePreserving Four.flip (segLaw a b) (segLaw a b) := by
  letI : IsProbabilityMeasure (segLaw a b) := kernelSegLaw_probability h
  have hm : Measurable (Four.flip (E := ℝ)) := by
    unfold Four.flip
    fun_prop
  refine ⟨hm, ?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  rw [integral_map hm.aemeasurable F.continuous.aestronglyMeasurable]
  exact kernelSegLaw_flip_integral h F F.continuous.measurable
    (C := ‖F‖) F.norm_coe_le_norm

/-- The symmetries of the interval law. The density of `(x, y)` given the sum is constant on
the segment, so resampling keeps the law. -/
theorem segLaw_symm {a b : ℝ} (h : a < b) :
    IsProbabilityMeasure (segLaw a b) ∧ (segLaw a b).map Four.x = segProb a b ∧
      (segLaw a b).map Four.swap = segLaw a b ∧ (segLaw a b).map Four.flip = segLaw a b ∧
      (∀ᵐ z ∂segLaw a b, z.x + z.y = z.u + z.v ∧ z.x ∈ Icc a b ∧ z.y ∈ Icc a b ∧
        z.u ∈ Icc a b ∧ z.v ∈ Icc a b) := by
  have hfst := kernelSegLaw_first h
  have hswap := kernelSegLaw_swap h
  have hflip := kernelSegLaw_flip h
  refine ⟨kernelSegLaw_probability h, hfst.map_eq, hswap.map_eq, hflip.map_eq, ?_⟩
  have hmem : ∀ᵐ x ∂segProb a b, x ∈ Icc a b := by
    unfold segProb
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  have hx := hfst.quasiMeasurePreserving.ae hmem
  have hy := hswap.quasiMeasurePreserving.ae hx
  have hu := hflip.quasiMeasurePreserving.ae hx
  have hv := hflip.quasiMeasurePreserving.ae hy
  filter_upwards [kernelSegLaw_sum a b, hx, hy, hu, hv] with z hs hx' hy' hu' hv'
  exact ⟨hs, hx', hy', hu', hv'⟩

private lemma kernelSegLaw_square_nonneg (g : ℝ → ℝ) :
    0 ≤ ∫ t in Icc (0 : ℝ) 1, ∫ w in Icc (0 : ℝ) 1, g t * g w := by
  simp_rw [integral_const_mul]
  rw [integral_mul_const]
  exact mul_self_nonneg _

/-- Positivity of the resampling operator, from conditional independence. -/
theorem segLaw_pos {a b : ℝ} (h : a < b) {f : ℝ → ℝ} (hf : GoodFun f) :
    0 ≤ ∫ z, f z.x * f z.u ∂segLaw a b := by
  rcases hf with ⟨hf, B, hB⟩
  have hB₀ : 0 ≤ B := (abs_nonneg (f 0)).trans (hB 0)
  have hm : Measurable (fun z : Four ℝ => f z.x * f z.u) := by
    unfold Four.x Four.u
    fun_prop
  have hb : ∀ z : Four ℝ, ‖f z.x * f z.u‖ ≤ B * B := by
    intro z
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hB z.x) (hB z.u) (abs_nonneg _) hB₀
  rw [kernelSegLaw_integral h (fun z => f z.x * f z.u) hm hb]
  have hp : 0 ≤ (b - a)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr h.le)
  refine mul_nonneg hp (mul_nonneg hp ?_)
  apply setIntegral_nonneg measurableSet_Icc
  intro s hs
  refine mul_nonneg (sub_nonneg.mpr (kernelSegLaw_bounds h hs)) ?_
  exact kernelSegLaw_square_nonneg
    (fun t => f (max a (s - b) + t * (min b (s - a) - max a (s - b))))

end CubeMarginal
