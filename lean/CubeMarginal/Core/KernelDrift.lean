-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.KernelDefs

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CubeMarginal

private lemma kernelDrift_openCube_eq_pi (d : ℕ) :
    openCube d = Set.univ.pi (fun _ : Fin d => Ioo (-1 : ℝ) 1) := by
  ext x
  simp [openCube, abs_lt]

private lemma kernelDrift_cube_eq_pi (d : ℕ) :
    cube d = Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1) := by
  ext x
  rw [mem_univ_pi]
  exact ⟨fun hx i => mem_Icc.2 (abs_le.1 (hx i)), fun hx i => abs_le.2 (mem_Icc.1 (hx i))⟩

private lemma kernelDrift_isOpen_openCube (d : ℕ) : IsOpen (openCube d) := by
  rw [kernelDrift_openCube_eq_pi]
  exact isOpen_set_pi finite_univ fun _ _ => isOpen_Ioo

private lemma kernelDrift_isCompact_cube (d : ℕ) : IsCompact (cube d) := by
  rw [kernelDrift_cube_eq_pi]
  exact isCompact_univ_pi fun _ => isCompact_Icc

private lemma kernelDrift_convex_cube (d : ℕ) : Convex ℝ (cube d) := by
  rw [kernelDrift_cube_eq_pi]
  exact convex_pi fun _ _ => convex_Icc (-1 : ℝ) 1

private lemma kernelDrift_openCube_subset_cube (d : ℕ) : openCube d ⊆ cube d := by
  intro x hx i
  exact le_of_lt (hx i)

private lemma kernelDrift_continuous_fourX {E : Type} [TopologicalSpace E] :
    Continuous (Four.x : Four E → E) :=
  continuous_fst

private lemma kernelDrift_continuous_fourY {E : Type} [TopologicalSpace E] :
    Continuous (Four.y : Four E → E) :=
  continuous_fst.comp continuous_snd

private lemma kernelDrift_measurable_fourX {E : Type} [MeasurableSpace E] :
    Measurable (Four.x : Four E → E) :=
  measurable_fst

private lemma kernelDrift_measurable_fourY {E : Type} [MeasurableSpace E] :
    Measurable (Four.y : Four E → E) :=
  measurable_fst.comp measurable_snd

private lemma kernelDrift_measurable_fourSwap {E : Type} [MeasurableSpace E] :
    Measurable (Four.swap : Four E → Four E) :=
  (measurable_fst.comp measurable_snd).prodMk <|
    measurable_fst.prodMk <|
      (measurable_fst.comp (measurable_snd.comp measurable_snd)).prodMk
        (measurable_snd.comp (measurable_snd.comp measurable_snd))

private lemma kernelDrift_unitProb_eq_Icc :
    unitProb = (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1) := by
  unfold unitProb
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]

private lemma kernelDrift_unitProb_eq_Ioc :
    unitProb = (2 : ℝ≥0∞)⁻¹ • volume.restrict (Ioc (-1 : ℝ) 1) := by
  unfold unitProb
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]

private lemma kernelDrift_integral_unitProb (g : ℝ → ℝ) :
    (∫ t, g t ∂unitProb) = (1 / 2 : ℝ) * ∫ t in (-1 : ℝ)..1, g t := by
  rw [kernelDrift_unitProb_eq_Ioc, integral_smul_measure,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simp [ENNReal.toReal_inv, smul_eq_mul, one_div]

private lemma kernelDrift_isProb_unitProb {κ : ℝ} {Q : Measure (Four ℝ)} (hQ : LineLaw κ Q) :
    IsProbabilityMeasure unitProb := by
  haveI : IsProbabilityMeasure Q := hQ.prob
  rw [← hQ.fst]
  infer_instance

private lemma kernelDrift_lineLaw_snd {κ : ℝ} {Q : Measure (Four ℝ)} (hQ : LineLaw κ Q) :
    Q.map Four.y = unitProb := by
  have hcomp : (Four.y : Four ℝ → ℝ) = Four.x ∘ Four.swap := rfl
  rw [hcomp, ← Measure.map_map kernelDrift_measurable_fourX kernelDrift_measurable_fourSwap,
    hQ.swap, hQ.fst]

private lemma kernelDrift_pi_unitProb_eq_cubeProb {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) (d : ℕ) :
    Measure.pi (fun _ : Fin d => unitProb) = cubeProb d := by
  haveI : IsProbabilityMeasure unitProb := kernelDrift_isProb_unitProb hQ
  refine Measure.pi_eq fun s hs => ?_
  simp only [cubeProb, kernelDrift_cube_eq_pi, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib, volume_pi_pi]
  simp only [kernelDrift_unitProb_eq_Icc, Measure.smul_apply, smul_eq_mul]
  have h_each : ∀ i : Fin d,
      (volume.restrict (Icc (-1 : ℝ) 1)) (s i) = volume (s i ∩ Icc (-1 : ℝ) 1) :=
    fun i => Measure.restrict_apply (hs i)
  simp_rw [h_each, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ENNReal.inv_pow]

private lemma kernelDrift_isProb_cubeProb {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) (d : ℕ) :
    IsProbabilityMeasure (cubeProb d) := by
  haveI : IsProbabilityMeasure unitProb := kernelDrift_isProb_unitProb hQ
  rw [← kernelDrift_pi_unitProb_eq_cubeProb hQ d]
  infer_instance

private lemma kernelDrift_measurable_productMap (d : ℕ) :
    Measurable (fun w : Fin d → Four ℝ =>
      ((fun i => (w i).x, fun i => (w i).y, fun i => (w i).u, fun i => (w i).v) : Four (Vec d))) :=
  (measurable_pi_iff.2 fun i => kernelDrift_measurable_fourX.comp (measurable_pi_apply i)).prodMk <|
    (measurable_pi_iff.2 fun i => kernelDrift_measurable_fourY.comp (measurable_pi_apply i)).prodMk <|
      (measurable_pi_iff.2 fun i =>
        (measurable_fst.comp (measurable_snd.comp measurable_snd)).comp (measurable_pi_apply i)).prodMk
        (measurable_pi_iff.2 fun i =>
          (measurable_snd.comp (measurable_snd.comp measurable_snd)).comp (measurable_pi_apply i))

private lemma kernelDrift_isProb_productLaw {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) (d : ℕ) :
    IsProbabilityMeasure (productLaw d Q) := by
  haveI : IsProbabilityMeasure Q := hQ.prob
  unfold productLaw
  infer_instance

private lemma kernelDrift_productLaw_fst {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) (d : ℕ) :
    (productLaw d Q).map Four.x = cubeProb d := by
  haveI : IsProbabilityMeasure Q := hQ.prob
  haveI : IsProbabilityMeasure unitProb := kernelDrift_isProb_unitProb hQ
  unfold productLaw
  rw [Measure.map_map kernelDrift_measurable_fourX (kernelDrift_measurable_productMap d)]
  have hmp := measurePreserving_pi (fun _ : Fin d => Q) (fun _ : Fin d => unitProb)
    (fun _ => ⟨kernelDrift_measurable_fourX, hQ.fst⟩)
  change (Measure.pi fun _ : Fin d => Q).map (fun w i => Four.x (w i)) = cubeProb d
  rw [hmp.map_eq, kernelDrift_pi_unitProb_eq_cubeProb hQ d]

private lemma kernelDrift_productLaw_snd {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) (d : ℕ) :
    (productLaw d Q).map Four.y = cubeProb d := by
  haveI : IsProbabilityMeasure Q := hQ.prob
  haveI : IsProbabilityMeasure unitProb := kernelDrift_isProb_unitProb hQ
  unfold productLaw
  rw [Measure.map_map kernelDrift_measurable_fourY (kernelDrift_measurable_productMap d)]
  have hmp := measurePreserving_pi (fun _ : Fin d => Q) (fun _ : Fin d => unitProb)
    (fun _ => ⟨kernelDrift_measurable_fourY, kernelDrift_lineLaw_snd hQ⟩)
  change (Measure.pi fun _ : Fin d => Q).map (fun w i => Four.y (w i)) = cubeProb d
  rw [hmp.map_eq, kernelDrift_pi_unitProb_eq_cubeProb hQ d]

private lemma kernelDrift_ae_lineLaw {κ : ℝ} {Q : Measure (Four ℝ)} (hQ : LineLaw κ Q) :
    ∀ᵐ z ∂Q, z.x ∈ Ioo (-1 : ℝ) 1 ∧ z.y ∈ Ioo (-1 : ℝ) 1 ∧ (z.x + z.y) / 2 ∈ Ioo (-1 : ℝ) 1 := by
  filter_upwards [hQ.chord] with z hz
  refine ⟨?_, ?_, ?_⟩
  · have h0 := hz 0 (by norm_num)
    simpa using h0
  · have h1 := hz 1 (by norm_num)
    have heq : z.x + 1 * (z.y - z.x) = z.y := by ring
    rwa [heq] at h1
  · have h2 := hz (1 / 2) (by norm_num)
    have heq : z.x + 1 / 2 * (z.y - z.x) = (z.x + z.y) / 2 := by ring
    rwa [heq] at h2

private lemma kernelDrift_ae_unitProb {κ : ℝ} {Q : Measure (Four ℝ)} (hQ : LineLaw κ Q) :
    ∀ᵐ t ∂unitProb, t ∈ Ioo (-1 : ℝ) 1 := by
  rw [← hQ.fst]
  exact (ae_map_iff (p := fun t => t ∈ Ioo (-1 : ℝ) 1)
    kernelDrift_measurable_fourX.aemeasurable measurableSet_Ioo).2
    ((kernelDrift_ae_lineLaw hQ).mono fun _ hz => hz.1)

private lemma kernelDrift_ae_piQ {κ : ℝ} {Q : Measure (Four ℝ)} (hQ : LineLaw κ Q) (d : ℕ) :
    ∀ᵐ w : Fin d → Four ℝ ∂Measure.pi (fun _ : Fin d => Q),
      ∀ i : Fin d,
        (w i).x ∈ Ioo (-1 : ℝ) 1 ∧ (w i).y ∈ Ioo (-1 : ℝ) 1 ∧
          ((w i).x + (w i).y) / 2 ∈ Ioo (-1 : ℝ) 1 := by
  haveI : IsProbabilityMeasure Q := hQ.prob
  rw [Filter.eventually_all]
  intro i
  exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin d => Q) i).tendsto_ae.eventually
    (kernelDrift_ae_lineLaw hQ)

private lemma kernelDrift_ae_productLaw {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) (d : ℕ) :
    ∀ᵐ z ∂productLaw d Q,
      z.x ∈ openCube d ∧ z.y ∈ openCube d ∧ (1 / 2 : ℝ) • (z.x + z.y) ∈ openCube d := by
  have h_open : IsOpen {z : Four (Vec d) |
      z.x ∈ openCube d ∧ z.y ∈ openCube d ∧ (1 / 2 : ℝ) • (z.x + z.y) ∈ openCube d} :=
    ((kernelDrift_isOpen_openCube d).preimage kernelDrift_continuous_fourX).inter <|
      ((kernelDrift_isOpen_openCube d).preimage kernelDrift_continuous_fourY).inter <|
        (kernelDrift_isOpen_openCube d).preimage
          ((kernelDrift_continuous_fourX.add kernelDrift_continuous_fourY).const_smul (1 / 2 : ℝ))
  unfold productLaw
  rw [ae_map_iff (kernelDrift_measurable_productMap d).aemeasurable h_open.measurableSet]
  filter_upwards [kernelDrift_ae_piQ hQ d] with w hw
  refine ⟨fun i => abs_lt.2 (hw i).1, fun i => abs_lt.2 (hw i).2.1, fun i => ?_⟩
  have h2 : |((w i).x + (w i).y) / 2| < 1 := abs_lt.2 (hw i).2.2
  simp only [Four.x, Four.y, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h2 ⊢
  rw [abs_lt] at h2 ⊢
  constructor <;> linarith [h2.1, h2.2]

private lemma kernelDrift_ae_cubeProb {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) (d : ℕ) :
    ∀ᵐ x ∂cubeProb d, x ∈ openCube d := by
  rw [← kernelDrift_productLaw_fst hQ d]
  exact (ae_map_iff (p := fun x => x ∈ openCube d)
    kernelDrift_measurable_fourX.aemeasurable
    (kernelDrift_isOpen_openCube d).measurableSet).2
    ((kernelDrift_ae_productLaw hQ d).mono fun _ hz => hz.1)

private lemma kernelDrift_oneDim_bound
    {φ h : ℝ → ℝ} (hφ_diff : Differentiable ℝ φ) (hφ'_cont : Continuous (deriv φ))
    (hφ_conc : ConcaveOn ℝ (Icc (-1 : ℝ) 1) φ)
    (hh_meas : Measurable h) (hh_odd : ∀ t, h (-t) = -h t) (hh_bdd : ∀ t, |h t| ≤ 1)
    (hh_le : ∀ t ∈ Ico (0 : ℝ) 1, -h t ≤ 2 * t * (1 - t ^ 2)) :
    (∫ t, deriv φ t * h t ∂unitProb) ≤ -2 * ∫ t, (3 * t ^ 2 - 1) * φ t ∂unitProb := by
  rw [kernelDrift_integral_unitProb, kernelDrift_integral_unitProb]
  suffices h_main :
      (∫ t in (-1 : ℝ)..1, deriv φ t * h t) ≤
        -2 * ∫ t in (-1 : ℝ)..1, (3 * t ^ 2 - 1) * φ t by
    linarith
  have hφ_cont : Continuous φ := hφ_diff.continuous
  have hφ'_anti : AntitoneOn (deriv φ) (Icc (-1 : ℝ) 1) :=
    hφ_conc.antitoneOn_deriv (fun t _ => hφ_diff.differentiableAt)
  have hh_int : ∀ a b : ℝ, IntervalIntegrable h volume a b := fun a b =>
    (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hh_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by simpa [Real.norm_eq_abs] using hh_bdd t)
  have hφh_int : ∀ a b : ℝ, IntervalIntegrable (fun t => deriv φ t * h t) volume a b :=
    fun a b => (hh_int a b).continuousOn_mul hφ'_cont.continuousOn
  have hφnegh_int : ∀ a b : ℝ, IntervalIntegrable (fun t => deriv φ (-t) * h t) volume a b :=
    fun a b => (hh_int a b).continuousOn_mul (hφ'_cont.comp continuous_neg).continuousOn
  have h_split :
      (∫ t in (-1 : ℝ)..1, deriv φ t * h t) =
        (∫ t in (-1 : ℝ)..0, deriv φ t * h t) + ∫ t in (0 : ℝ)..1, deriv φ t * h t :=
    (intervalIntegral.integral_add_adjacent_intervals (hφh_int (-1) 0) (hφh_int 0 1)).symm
  have h_neg :
      (∫ t in (-1 : ℝ)..0, deriv φ t * h t) =
        ∫ t in (0 : ℝ)..1, -(deriv φ (-t) * h t) := by
    have hc :=
      intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 : ℝ))
        (fun t => deriv φ t * h t)
    simp only [neg_zero] at hc
    rw [← hc]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hh_odd t]
    ring
  have h_fold :
      (∫ t in (-1 : ℝ)..1, deriv φ t * h t) =
        ∫ t in (0 : ℝ)..1, (deriv φ (-t) - deriv φ t) * (-h t) := by
    have h_neg_int : IntervalIntegrable (fun t => -(deriv φ (-t) * h t)) volume 0 1 :=
      (hφnegh_int 0 1).neg
    rw [h_split, h_neg, ← intervalIntegral.integral_add h_neg_int (hφh_int 0 1)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    ring
  let p : ℝ → ℝ := fun t => t * (1 - t ^ 2)
  have hp_cont : Continuous p :=
    continuous_id.mul (continuous_const.sub (continuous_pow 2))
  have h_lhs_fold_int :
      IntervalIntegrable (fun t => (deriv φ (-t) - deriv φ t) * (-h t)) volume 0 1 := by
    have heq : (fun t => (deriv φ (-t) - deriv φ t) * (-h t)) =
        (fun t => -(deriv φ (-t) * h t) + deriv φ t * h t) := by
      ext t; ring
    rw [heq]
    exact (hφnegh_int 0 1).neg.add (hφh_int 0 1)
  have h_rhs_fold_int :
      IntervalIntegrable (fun t => (deriv φ (-t) - deriv φ t) * (2 * p t)) volume 0 1 :=
    (((hφ'_cont.comp continuous_neg).sub hφ'_cont).mul
      (continuous_const.mul hp_cont)).intervalIntegrable 0 1
  have h_bound_half :
      (∫ t in (0 : ℝ)..1, (deriv φ (-t) - deriv φ t) * (-h t)) ≤
        ∫ t in (0 : ℝ)..1, (deriv φ (-t) - deriv φ t) * (2 * p t) := by
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num : (0 : ℝ) ≤ 1)
      h_lhs_fold_int h_rhs_fold_int fun t ht => ?_
    have ht_pos : 0 < t := ht.1
    have ht_lt1 : t < 1 := ht.2
    have h_diff_nonneg : 0 ≤ deriv φ (-t) - deriv φ t := by
      have h_anti := hφ'_anti
        (by constructor <;> linarith : -t ∈ Icc (-1 : ℝ) 1)
        (by constructor <;> linarith : t ∈ Icc (-1 : ℝ) 1)
        (by linarith : -t ≤ t)
      linarith
    have h_hle : -h t ≤ 2 * p t := by
      simpa only [p, mul_assoc] using hh_le t ⟨le_of_lt ht_pos, ht_lt1⟩
    exact mul_le_mul_of_nonneg_left h_hle h_diff_nonneg
  have h_unfold :
      (∫ t in (0 : ℝ)..1, (deriv φ (-t) - deriv φ t) * (2 * p t)) =
        -2 * ∫ t in (-1 : ℝ)..1, deriv φ t * p t := by
    have hφp_cont : Continuous (fun t => deriv φ t * p t) := hφ'_cont.mul hp_cont
    have hφnegp_cont : Continuous (fun t => deriv φ (-t) * p (-t)) :=
      (hφ'_cont.comp continuous_neg).mul (hp_cont.comp continuous_neg)
    have h_split_p :
        (∫ t in (-1 : ℝ)..1, deriv φ t * p t) =
          (∫ t in (-1 : ℝ)..0, deriv φ t * p t) + ∫ t in (0 : ℝ)..1, deriv φ t * p t :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hφp_cont.intervalIntegrable (-1) 0) (hφp_cont.intervalIntegrable 0 1)).symm
    have h_neg_p :
        (∫ t in (0 : ℝ)..1, deriv φ (-t) * p (-t)) =
          ∫ t in (-1 : ℝ)..0, deriv φ t * p t := by
      simpa using
        intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 : ℝ))
          (fun t => deriv φ t * p t)
    have h_alg :
        (fun t : ℝ => (deriv φ (-t) - deriv φ t) * (2 * p t)) =
          fun t => (-2 : ℝ) * (deriv φ (-t) * p (-t) + deriv φ t * p t) := by
      ext t
      dsimp [p]
      ring
    rw [h_alg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (hφnegp_cont.intervalIntegrable 0 1)
        (hφp_cont.intervalIntegrable 0 1),
      h_neg_p, ← h_split_p]
  have h_ibp :
      (∫ t in (-1 : ℝ)..1, deriv φ t * p t) =
        ∫ t in (-1 : ℝ)..1, (3 * t ^ 2 - 1) * φ t := by
    let F : ℝ → ℝ := fun t => φ t * p t
    let F' : ℝ → ℝ := fun t => deriv φ t * p t + φ t * (1 - 3 * t ^ 2)
    have hp_deriv : ∀ t : ℝ, HasDerivAt p (1 - 3 * t ^ 2) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1)) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
      have h2 : HasDerivAt p (1 * (1 - t ^ 2) + t * (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1))) t :=
        (hasDerivAt_id' t).mul h1
      have heq : 1 * (1 - t ^ 2) + t * (0 - ((2 : ℕ) : ℝ) * t ^ (2 - 1)) = 1 - 3 * t ^ 2 := by
        push_cast; ring
      rwa [heq] at h2
    have hF_deriv : ∀ t ∈ uIcc (-1 : ℝ) 1, HasDerivAt F (F' t) t := by
      intro t _
      exact (hφ_diff.differentiableAt.hasDerivAt).mul (hp_deriv t)
    have h1_int : IntervalIntegrable (fun t => deriv φ t * p t) volume (-1) 1 :=
      (hφ'_cont.mul hp_cont).intervalIntegrable (-1) 1
    have h2_int : IntervalIntegrable (fun t => φ t * (1 - 3 * t ^ 2)) volume (-1) 1 :=
      (hφ_cont.mul
        (continuous_const.sub (continuous_const.mul (continuous_pow 2)))).intervalIntegrable (-1) 1
    have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (h1_int.add h2_int)
    have hF_end : F 1 - F (-1) = 0 := by dsimp [F, p]; ring
    rw [hF_end, intervalIntegral.integral_add h1_int h2_int] at h_ftc
    have h_flip :
        (∫ t in (-1 : ℝ)..1, φ t * (1 - 3 * t ^ 2)) =
          -(∫ t in (-1 : ℝ)..1, (3 * t ^ 2 - 1) * φ t) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun t _ => ?_
      ring
    linarith
  rw [h_fold]
  calc (∫ t in (0 : ℝ)..1, (deriv φ (-t) - deriv φ t) * (-h t))
      ≤ ∫ t in (0 : ℝ)..1, (deriv φ (-t) - deriv φ t) * (2 * p t) := h_bound_half
    _ = -2 * ∫ t in (-1 : ℝ)..1, deriv φ t * p t := h_unfold
    _ = -2 * ∫ t in (-1 : ℝ)..1, (3 * t ^ 2 - 1) * φ t := by rw [h_ibp]

private lemma kernelDrift_concave_sub_le_sum {d : ℕ} {w : Vec d → ℝ}
    (hw_diff : Differentiable ℝ w) (hw_conc : ConcaveOn ℝ (cube d) w)
    {x y : Vec d} (hx : x ∈ cube d) (hy : y ∈ cube d) :
    w y - w x ≤ ∑ j : Fin d, fderiv ℝ w x (Pi.single j 1) * (y j - x j) := by
  let γ : ℝ → Vec d := fun t => x + t • (y - x)
  have hγ0 : x = γ 0 := by simp [γ]
  have hγ_deriv : HasDerivAt γ (y - x) 0 := by
    simpa [γ, one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (y - x)).const_add x
  have hg_deriv : HasDerivAt (w ∘ γ) (fderiv ℝ w x (y - x)) 0 :=
    (hw_diff.differentiableAt.hasFDerivAt).comp_hasDerivAt_of_eq (0 : ℝ) hγ_deriv hγ0
  have hg_conc : ConcaveOn ℝ (Icc (0 : ℝ) 1) (w ∘ γ) := by
    refine ⟨convex_Icc 0 1, fun s hs t ht a b ha hb hab => ?_⟩
    have hγs : γ s ∈ cube d := by
      have heq : γ s = (1 - s) • x + s • y := by ext i; simp [γ]; ring
      rw [heq]
      exact hw_conc.1 hx hy (by linarith [hs.2]) hs.1 (sub_add_cancel 1 s)
    have hγt : γ t ∈ cube d := by
      have heq : γ t = (1 - t) • x + t • y := by ext i; simp [γ]; ring
      rw [heq]
      exact hw_conc.1 hx hy (by linarith [ht.2]) ht.1 (sub_add_cancel 1 t)
    have hγab : γ (a • s + b • t) = a • γ s + b • γ t := by
      have ha_eq : a = 1 - b := by linarith
      ext i
      simp only [γ, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, ha_eq]
      ring
    simpa only [Function.comp_apply, hγab] using hw_conc.2 hγs hγt ha hb hab
  have h_slope := hg_conc.slope_le_of_hasDerivAt (by norm_num : (0 : ℝ) ∈ Icc 0 1)
    (by norm_num : (1 : ℝ) ∈ Icc 0 1) zero_lt_one hg_deriv
  have h_fderiv : w y - w x ≤ fderiv ℝ w x (y - x) := by
    simpa [slope_def_field, γ] using h_slope
  calc w y - w x
      ≤ fderiv ℝ w x (y - x) := h_fderiv
    _ = fderiv ℝ w x (∑ j : Fin d, ((y - x) j) • Pi.single (M := fun _ => ℝ) j 1) :=
          congrArg (fderiv ℝ w x) (pi_eq_sum_univ' (y - x))
    _ = ∑ j : Fin d, fderiv ℝ w x (Pi.single j 1) * (y j - x j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul, Pi.sub_apply, smul_eq_mul, mul_comm]

private lemma kernelDrift_insertNth_eq_add_smul {n : ℕ} (j : Fin (n + 1)) (t : ℝ) (x' : Vec n) :
    j.insertNth (α := fun _ => ℝ) t x' =
      j.insertNth (α := fun _ => ℝ) (0 : ℝ) x' + t • Pi.single j (1 : ℝ) := by
  refine funext (j.forall_iff_succAbove.2 ⟨?_, fun k => ?_⟩)
  · simp
  · simp [Fin.succAbove_ne j k]

private lemma kernelDrift_continuous_insertNth {n : ℕ} (j : Fin (n + 1)) :
    Continuous (fun p : ℝ × Vec n => j.insertNth (α := fun _ => ℝ) p.1 p.2) := by
  refine continuous_pi (j.forall_iff_succAbove.2 ⟨?_, fun k => ?_⟩)
  · simp only [Fin.insertNth_apply_same]
    exact continuous_fst
  · simp only [Fin.insertNth_apply_succAbove]
    exact (continuous_apply (A := fun _ : Fin n => ℝ) k).comp continuous_snd

private lemma kernelDrift_insertNth_mem_cube {n : ℕ} (j : Fin (n + 1)) {t : ℝ} {x' : Vec n}
    (ht : t ∈ Icc (-1 : ℝ) 1) (hx' : x' ∈ cube n) :
    j.insertNth (α := fun _ => ℝ) t x' ∈ cube (n + 1) := by
  refine j.forall_iff_succAbove.2 ⟨?_, fun k => ?_⟩
  · simpa using abs_le.2 ht
  · simpa using hx' k

private lemma kernelDrift_piFinSuccAbove_symm {α : Type} {n : ℕ} [MeasurableSpace α]
    (j : Fin (n + 1)) (p : α × (Fin n → α)) :
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) j).symm p =
      j.insertNth (α := fun _ => α) p.1 p.2 := by
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]

open scoped ContDiff in
private lemma kernelDrift_coord_bound {κ : ℝ} {Q : Measure (Four ℝ)} (hQ : LineLaw κ Q)
    (n : ℕ) (j : Fin (n + 1)) {w : Vec (n + 1) → ℝ}
    (hw_smooth : ContDiff ℝ ∞ w) (hw_conc : ConcaveOn ℝ (cube (n + 1)) w)
    (hw_bdd : ∃ B : ℝ, ∀ x, |w x| ≤ B) :
    (∫ z : Four (Vec (n + 1)),
        fderiv ℝ w z.x (Pi.single j 1) * ((z.x j + z.y j) / 2 - z.x j)
        ∂productLaw (n + 1) Q) ≤
      -2 * ∫ x : Vec (n + 1), (3 * (x j) ^ 2 - 1) * w x ∂cubeProb (n + 1) := by
  haveI : IsProbabilityMeasure Q := hQ.prob
  haveI : IsProbabilityMeasure unitProb := kernelDrift_isProb_unitProb hQ
  obtain ⟨B₀, hB₀⟩ := hw_bdd
  let B : ℝ := max B₀ 0
  have hB : ∀ x, |w x| ≤ B := fun x => (hB₀ x).trans (le_max_left B₀ 0)
  let dw : Vec (n + 1) → ℝ := fun x => fderiv ℝ w x (Pi.single j 1)
  have hw_diff : Differentiable ℝ w := hw_smooth.differentiable (by simp)
  have hw_cont : Continuous w := hw_smooth.continuous
  have hdw_cont : Continuous dw :=
    (hw_smooth.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
  obtain ⟨M₀, hM₀⟩ :=
    (kernelDrift_isCompact_cube (n + 1)).exists_bound_of_continuousOn hdw_cont.continuousOn
  let M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ x ∈ cube (n + 1), |dw x| ≤ M := by
    intro x hx
    have h := hM₀ x hx
    rw [Real.norm_eq_abs] at h
    exact h.trans (le_max_left M₀ 0)
  let μ_n : Measure (Fin n → Four ℝ) := Measure.pi (fun _ : Fin n => Q)
  haveI : IsProbabilityMeasure μ_n := inferInstance
  let F : Four (Vec (n + 1)) → ℝ :=
    fun z => dw z.x * ((z.x j + z.y j) / 2 - z.x j)
  have hF_cont : Continuous F :=
    (hdw_cont.comp kernelDrift_continuous_fourX).mul <|
      ((((continuous_apply j).comp kernelDrift_continuous_fourX).add
        ((continuous_apply j).comp kernelDrift_continuous_fourY)).div_const 2).sub
        ((continuous_apply j).comp kernelDrift_continuous_fourX)
  let G : Four ℝ × (Fin n → Four ℝ) → ℝ :=
    fun p => dw (j.insertNth (α := fun _ => ℝ) (Four.x p.1) (fun k => Four.x (p.2 k))) *
      ((Four.x p.1 + Four.y p.1) / 2 - Four.x p.1)
  have h_lhs_eq :
      (∫ z : Four (Vec (n + 1)), F z ∂productLaw (n + 1) Q) =
        ∫ p : Four ℝ × (Fin n → Four ℝ), G p ∂(Q.prod μ_n) := by
    unfold productLaw
    rw [integral_map (kernelDrift_measurable_productMap (n + 1)).aemeasurable
      hF_cont.aestronglyMeasurable]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Four ℝ) j
    have hmp := MeasurePreserving.symm e
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => Q) j)
    let F_q : (Fin (n + 1) → Four ℝ) → ℝ :=
      fun q_all => F (fun i => (q_all i).x, fun i => (q_all i).y,
        fun i => (q_all i).u, fun i => (q_all i).v)
    change (∫ q_all, F_q q_all ∂Measure.pi (fun _ : Fin (n + 1) => Q)) =
      ∫ p : Four ℝ × (Fin n → Four ℝ), G p ∂(Q.prod μ_n)
    rw [← hmp.integral_comp' F_q]
    congr 1
    ext p
    have hx_ins :
        (fun i : Fin (n + 1) => Four.x (e.symm p i)) =
          j.insertNth (α := fun _ => ℝ) (Four.x p.1) (fun k => Four.x (p.2 k)) := by
      refine funext (j.forall_iff_succAbove.2 ⟨?_, fun k => ?_⟩)
      · simp [e, kernelDrift_piFinSuccAbove_symm]
      · simp [e, kernelDrift_piFinSuccAbove_symm]
    have hjx : Four.x (e.symm p j) = Four.x p.1 := by
      simp [e, kernelDrift_piFinSuccAbove_symm]
    have hjy : Four.y (e.symm p j) = Four.y p.1 := by
      simp [e, kernelDrift_piFinSuccAbove_symm]
    change dw (fun i => Four.x (e.symm p i)) *
        ((Four.x (e.symm p j) + Four.y (e.symm p j)) / 2 - Four.x (e.symm p j)) = G p
    dsimp only [G]
    rw [hx_ins, hjx, hjy]
  have hπx_cont : Continuous (fun ω' : Fin n → Four ℝ => (fun k : Fin n => Four.x (ω' k))) :=
    continuous_pi fun k => kernelDrift_continuous_fourX.comp (continuous_apply k)
  have hG_cont : Continuous G :=
    (hdw_cont.comp ((kernelDrift_continuous_insertNth j).comp
      ((kernelDrift_continuous_fourX.comp continuous_fst).prodMk
        (hπx_cont.comp continuous_snd)))).mul <|
      ((((kernelDrift_continuous_fourX.comp continuous_fst).add
        (kernelDrift_continuous_fourY.comp continuous_fst)).div_const 2).sub
        (kernelDrift_continuous_fourX.comp continuous_fst))
  have h_ae_fst : ∀ᵐ p : Four ℝ × (Fin n → Four ℝ) ∂(Q.prod μ_n),
      Four.x p.1 ∈ Ioo (-1 : ℝ) 1 ∧ Four.y p.1 ∈ Ioo (-1 : ℝ) 1 ∧
        (Four.x p.1 + Four.y p.1) / 2 ∈ Ioo (-1 : ℝ) 1 :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (kernelDrift_ae_lineLaw hQ)
  have h_ae_ω' : ∀ᵐ ω' : Fin n → Four ℝ ∂μ_n,
      (fun k : Fin n => Four.x (ω' k)) ∈ cube n := by
    filter_upwards [kernelDrift_ae_piQ hQ n] with ω' hω' k
    exact le_of_lt (abs_lt.2 (hω' k).1)
  have h_ae_snd : ∀ᵐ p : Four ℝ × (Fin n → Four ℝ) ∂(Q.prod μ_n),
      (fun k : Fin n => Four.x (p.2 k)) ∈ cube n :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae.eventually h_ae_ω'
  have hG_int : Integrable G (Q.prod μ_n) := by
    refine Integrable.of_bound hG_cont.aestronglyMeasurable M ?_
    filter_upwards [h_ae_fst, h_ae_snd] with p hp1 hp2
    have h_mem : j.insertNth (α := fun _ => ℝ) (Four.x p.1) (fun k => Four.x (p.2 k)) ∈
        cube (n + 1) :=
      kernelDrift_insertNth_mem_cube j ⟨le_of_lt hp1.1.1, le_of_lt hp1.1.2⟩ hp2
    have h_dw : |dw (j.insertNth (α := fun _ => ℝ) (Four.x p.1) (fun k => Four.x (p.2 k)))| ≤ M :=
      hM _ h_mem
    have h_step : |(Four.x p.1 + Four.y p.1) / 2 - Four.x p.1| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hp1.1.1, hp1.1.2, hp1.2.1.1, hp1.2.1.2]
    rw [Real.norm_eq_abs, abs_mul]
    calc |dw (j.insertNth (α := fun _ => ℝ) (Four.x p.1) (fun k => Four.x (p.2 k)))| *
          |(Four.x p.1 + Four.y p.1) / 2 - Four.x p.1|
        ≤ M * 1 := mul_le_mul h_dw h_step (abs_nonneg _) hM_nonneg
      _ = M := mul_one M
  obtain ⟨h, hh_meas, hh_odd, hh_bdd, hh_le, hh_drift⟩ := hQ.drift
  have h_slice : ∀ x' : Vec n, x' ∈ cube n →
      (∫ q : Four ℝ, dw (j.insertNth (α := fun _ => ℝ) q.x x') * ((q.x + q.y) / 2 - q.x) ∂Q) ≤
        ∫ t : ℝ, (-2 : ℝ) * ((3 * t ^ 2 - 1) * w (j.insertNth (α := fun _ => ℝ) t x')) ∂unitProb := by
    intro x' hx'
    let φ : ℝ → ℝ := fun t => w (j.insertNth (α := fun _ => ℝ) t x')
    have hφ_hasDeriv : ∀ t : ℝ, HasDerivAt φ (dw (j.insertNth (α := fun _ => ℝ) t x')) t := by
      intro t
      have h_ins_deriv : HasDerivAt (fun s : ℝ => j.insertNth (α := fun _ => ℝ) s x')
          (Pi.single j (1 : ℝ)) t := by
        have heq : (fun s : ℝ => j.insertNth (α := fun _ => ℝ) s x') =
            fun s : ℝ => j.insertNth (α := fun _ => ℝ) (0 : ℝ) x' + s • Pi.single j (1 : ℝ) := by
          ext s i
          rw [kernelDrift_insertNth_eq_add_smul j s x']
        rw [heq]
        simpa [one_smul] using
          ((hasDerivAt_id' t).smul_const (Pi.single j (1 : ℝ))).const_add
            (j.insertNth (α := fun _ => ℝ) (0 : ℝ) x')
      exact (hw_diff.differentiableAt.hasFDerivAt).comp_hasDerivAt t h_ins_deriv
    have hφ_diff : Differentiable ℝ φ := fun t => (hφ_hasDeriv t).differentiableAt
    have hφ_deriv_eq : deriv φ = fun t => dw (j.insertNth (α := fun _ => ℝ) t x') :=
      funext fun t => (hφ_hasDeriv t).deriv
    have hφ'_cont : Continuous (deriv φ) := by
      rw [hφ_deriv_eq]
      exact hdw_cont.comp ((kernelDrift_continuous_insertNth j).comp
        (continuous_id.prodMk continuous_const))
    have hφ_conc : ConcaveOn ℝ (Icc (-1 : ℝ) 1) φ := by
      refine ⟨convex_Icc (-1) 1, fun s hs t ht a b ha hb hab => ?_⟩
      have hs_mem : j.insertNth (α := fun _ => ℝ) s x' ∈ cube (n + 1) :=
        kernelDrift_insertNth_mem_cube j hs hx'
      have ht_mem : j.insertNth (α := fun _ => ℝ) t x' ∈ cube (n + 1) :=
        kernelDrift_insertNth_mem_cube j ht hx'
      have h_lin : j.insertNth (α := fun _ => ℝ) (a • s + b • t) x' =
          a • j.insertNth (α := fun _ => ℝ) s x' + b • j.insertNth (α := fun _ => ℝ) t x' := by
        have ha_eq : a = 1 - b := by linarith
        refine funext (j.forall_iff_succAbove.2 ⟨?_, fun k => ?_⟩)
        · simp [smul_eq_mul]
        · simp only [Fin.insertNth_apply_succAbove, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            ha_eq]
          ring
      simpa only [φ, h_lin] using hw_conc.2 hs_mem ht_mem ha hb hab
    let f_ind : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator (deriv φ)
    have h_good : GoodFun f_ind := by
      refine ⟨hφ'_cont.measurable.indicator measurableSet_Icc, M, fun t => ?_⟩
      by_cases ht : t ∈ Icc (-1 : ℝ) 1
      · simp only [f_ind, Set.indicator_of_mem ht, hφ_deriv_eq]
        exact hM _ (kernelDrift_insertNth_mem_cube j ht hx')
      · simp only [f_ind, Set.indicator_of_notMem ht, abs_zero]
        exact hM_nonneg
    have h_lhs_ind :
        (∫ q : Four ℝ, dw (j.insertNth (α := fun _ => ℝ) q.x x') * ((q.x + q.y) / 2 - q.x) ∂Q) =
          ∫ q : Four ℝ, f_ind q.x * ((q.x + q.y) / 2 - q.x) ∂Q := by
      refine integral_congr_ae ?_
      filter_upwards [kernelDrift_ae_lineLaw hQ] with q hq
      have hqx : q.x ∈ Icc (-1 : ℝ) 1 := ⟨le_of_lt hq.1.1, le_of_lt hq.1.2⟩
      simp [f_ind, Set.indicator_of_mem hqx, hφ_deriv_eq]
    have h_rhs_ind :
        (∫ t : ℝ, f_ind t * h t ∂unitProb) = ∫ t : ℝ, deriv φ t * h t ∂unitProb := by
      refine integral_congr_ae ?_
      filter_upwards [kernelDrift_ae_unitProb hQ] with t ht
      have htx : t ∈ Icc (-1 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
      simp [f_ind, Set.indicator_of_mem htx]
    rw [h_lhs_ind, hh_drift f_ind h_good, h_rhs_ind, integral_const_mul]
    exact kernelDrift_oneDim_bound hφ_diff hφ'_cont hφ_conc hh_meas hh_odd hh_bdd hh_le
  let H : ℝ × Vec n → ℝ :=
    fun r => (-2 : ℝ) * ((3 * r.1 ^ 2 - 1) * w (j.insertNth (α := fun _ => ℝ) r.1 r.2))
  have hH_cont : Continuous H :=
    continuous_const.mul <|
      ((continuous_const.mul (continuous_fst.pow 2)).sub continuous_const).mul
        (hw_cont.comp (kernelDrift_continuous_insertNth j))
  let H_Q : ℝ × (Fin n → Four ℝ) → ℝ :=
    fun r => H (r.1, fun k => Four.x (r.2 k))
  have hHQ_cont : Continuous H_Q :=
    hH_cont.comp (continuous_fst.prodMk (hπx_cont.comp continuous_snd))
  have hHQ_int : Integrable H_Q (unitProb.prod μ_n) := by
    refine Integrable.of_bound hHQ_cont.aestronglyMeasurable (8 * B) ?_
    have h_t_ae : ∀ᵐ r : ℝ × (Fin n → Four ℝ) ∂(unitProb.prod μ_n), r.1 ∈ Ioo (-1 : ℝ) 1 :=
      Measure.quasiMeasurePreserving_fst.tendsto_ae.eventually (kernelDrift_ae_unitProb hQ)
    filter_upwards [h_t_ae] with r hr
    have h_poly : |3 * r.1 ^ 2 - 1| ≤ 4 := by
      rw [abs_le]
      constructor <;> nlinarith [hr.1, hr.2]
    have h_w : |w (j.insertNth (α := fun _ => ℝ) r.1 (fun k => Four.x (r.2 k)))| ≤ B := hB _
    rw [Real.norm_eq_abs]
    dsimp [H_Q, H]
    rw [abs_mul, abs_mul, show |(-2 : ℝ)| = 2 by norm_num]
    calc 2 * (|3 * r.1 ^ 2 - 1| * |w (j.insertNth (α := fun _ => ℝ) r.1 (fun k => Four.x (r.2 k)))|)
        ≤ 2 * (4 * B) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact mul_le_mul h_poly h_w (abs_nonneg _) (by norm_num)
      _ = 8 * B := by ring
  have h_fubini_lhs :
      (∫ p : Four ℝ × (Fin n → Four ℝ), G p ∂(Q.prod μ_n)) =
        ∫ ω' : Fin n → Four ℝ, (∫ q : Four ℝ, G (q, ω') ∂Q) ∂μ_n :=
    integral_prod_symm G hG_int
  have h_mono_ω' :
      (∫ ω' : Fin n → Four ℝ, (∫ q : Four ℝ, G (q, ω') ∂Q) ∂μ_n) ≤
        ∫ ω' : Fin n → Four ℝ, (∫ t : ℝ, H_Q (t, ω') ∂unitProb) ∂μ_n := by
    refine integral_mono_ae hG_int.integral_prod_right hHQ_int.integral_prod_right ?_
    filter_upwards [h_ae_ω'] with ω' hω'
    exact h_slice (fun k => Four.x (ω' k)) hω'
  have h_rhs_eq :
      (∫ ω' : Fin n → Four ℝ, (∫ t : ℝ, H_Q (t, ω') ∂unitProb) ∂μ_n) =
        -2 * ∫ x : Vec (n + 1), (3 * (x j) ^ 2 - 1) * w x ∂cubeProb (n + 1) := by
    rw [← integral_prod_symm H_Q hHQ_int]
    let π_x : (Fin n → Four ℝ) → Vec n := fun ω' k => Four.x (ω' k)
    have hπx_meas : Measurable π_x :=
      measurable_pi_iff.2 fun k => kernelDrift_measurable_fourX.comp (measurable_pi_apply k)
    have hπx_map : μ_n.map π_x = Measure.pi (fun _ : Fin n => unitProb) :=
      (measurePreserving_pi (fun _ : Fin n => Q) (fun _ : Fin n => unitProb)
        (fun _ => ⟨kernelDrift_measurable_fourX, hQ.fst⟩)).map_eq
    have h_prod_map :
        (unitProb.prod μ_n).map (Prod.map id π_x) =
          unitProb.prod (Measure.pi fun _ : Fin n => unitProb) := by
      rw [← Measure.map_prod_map unitProb μ_n measurable_id hπx_meas, Measure.map_id, hπx_map]
    have h_map_int :
        (∫ r : ℝ × (Fin n → Four ℝ), H_Q r ∂(unitProb.prod μ_n)) =
          ∫ r : ℝ × Vec n, H r ∂(unitProb.prod (Measure.pi fun _ : Fin n => unitProb)) := by
      rw [← h_prod_map,
        integral_map (measurable_id.prodMap hπx_meas).aemeasurable
          hH_cont.aestronglyMeasurable]
      congr 1
    rw [h_map_int]
    let e_u := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) j
    have hmp_u := MeasurePreserving.symm e_u
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => unitProb) j)
    have h_ins_u :
        (∫ r : ℝ × Vec n, H r ∂(unitProb.prod (Measure.pi fun _ : Fin n => unitProb))) =
          ∫ x : Vec (n + 1), (-2 : ℝ) * ((3 * (x j) ^ 2 - 1) * w x)
            ∂Measure.pi (fun _ : Fin (n + 1) => unitProb) := by
      rw [← hmp_u.integral_comp' (fun x : Vec (n + 1) => (-2 : ℝ) * ((3 * (x j) ^ 2 - 1) * w x))]
      congr 1
      ext r
      have hjr : e_u.symm r j = r.1 := by
        simp [e_u, kernelDrift_piFinSuccAbove_symm]
      have her : e_u.symm r = j.insertNth (α := fun _ => ℝ) r.1 r.2 :=
        kernelDrift_piFinSuccAbove_symm j r
      dsimp [H]
      rw [hjr, her]
    rw [h_ins_u, kernelDrift_pi_unitProb_eq_cubeProb hQ (n + 1), integral_const_mul]
  rw [h_lhs_eq, h_fubini_lhs, ← h_rhs_eq]
  exact h_mono_ω'

open scoped ContDiff in
private lemma kernelDrift_smooth_defect {κ : ℝ} {Q : Measure (Four ℝ)} (hQ : LineLaw κ Q) (d : ℕ)
    {w : Vec d → ℝ} (hw_smooth : ContDiff ℝ ∞ w) (hw_conc : ConcaveOn ℝ (cube d) w)
    (hw_bdd : ∃ B : ℝ, ∀ x, |w x| ≤ B) :
    (∫ z : Four (Vec d), (w ((1 / 2 : ℝ) • (z.x + z.y)) - (w z.x + w z.y) / 2) ∂productLaw d Q) ≤
      2 * deltaOf w := by
  cases d with
  | zero =>
    have h_lhs :
        (fun z : Four (Vec 0) => w ((1 / 2 : ℝ) • (z.x + z.y)) - (w z.x + w z.y) / 2) =
          fun _ => (0 : ℝ) := by
      ext z
      have h1 : (1 / 2 : ℝ) • (z.x + z.y) = (0 : Vec 0) := funext fun i => Fin.elim0 i
      have h2 : z.x = (0 : Vec 0) := funext fun i => Fin.elim0 i
      have h3 : z.y = (0 : Vec 0) := funext fun i => Fin.elim0 i
      rw [h1, h2, h3]
      ring
    have h_rhs : (fun x : Vec 0 => score x * w x) = fun _ => (0 : ℝ) := by
      ext x
      simp [score, sqNorm]
    have h_int_lhs :
        (∫ z : Four (Vec 0), (w ((1 / 2 : ℝ) • (z.x + z.y)) - (w z.x + w z.y) / 2)
          ∂productLaw 0 Q) =
          ∫ _ : Four (Vec 0), (0 : ℝ) ∂productLaw 0 Q :=
      congrArg (MeasureTheory.integral (productLaw 0 Q)) h_lhs
    rw [h_int_lhs]
    simp [deltaOf, h_rhs]
  | succ n =>
    haveI : IsProbabilityMeasure Q := hQ.prob
    haveI : IsProbabilityMeasure (productLaw (n + 1) Q) :=
      kernelDrift_isProb_productLaw hQ (n + 1)
    haveI : IsProbabilityMeasure (cubeProb (n + 1)) := kernelDrift_isProb_cubeProb hQ (n + 1)
    obtain ⟨B₀, hB₀⟩ := hw_bdd
    let B : ℝ := max B₀ 0
    have hB : ∀ x, |w x| ≤ B := fun x => (hB₀ x).trans (le_max_left B₀ 0)
    have hw_diff : Differentiable ℝ w := hw_smooth.differentiable (by simp)
    have hw_cont : Continuous w := hw_smooth.continuous
    have hint_mid :
        Integrable (fun z : Four (Vec (n + 1)) => w ((1 / 2 : ℝ) • (z.x + z.y)))
          (productLaw (n + 1) Q) :=
      Integrable.of_bound
        (hw_cont.comp ((kernelDrift_continuous_fourX.add
          kernelDrift_continuous_fourY).const_smul (1 / 2 : ℝ))).aestronglyMeasurable
        B (Filter.Eventually.of_forall fun _ => by simpa [Real.norm_eq_abs] using hB _)
    have hint_x :
        Integrable (fun z : Four (Vec (n + 1)) => w z.x) (productLaw (n + 1) Q) :=
      Integrable.of_bound (hw_cont.comp kernelDrift_continuous_fourX).aestronglyMeasurable
        B (Filter.Eventually.of_forall fun _ => by simpa [Real.norm_eq_abs] using hB _)
    have hint_y :
        Integrable (fun z : Four (Vec (n + 1)) => w z.y) (productLaw (n + 1) Q) :=
      Integrable.of_bound (hw_cont.comp kernelDrift_continuous_fourY).aestronglyMeasurable
        B (Filter.Eventually.of_forall fun _ => by simpa [Real.norm_eq_abs] using hB _)
    have h_eq_xy :
        (∫ z : Four (Vec (n + 1)), w z.y ∂productLaw (n + 1) Q) =
          ∫ z : Four (Vec (n + 1)), w z.x ∂productLaw (n + 1) Q := by
      have hx_map :
          (∫ x : Vec (n + 1), w x ∂cubeProb (n + 1)) =
            ∫ z : Four (Vec (n + 1)), w z.x ∂productLaw (n + 1) Q := by
        rw [← kernelDrift_productLaw_fst hQ (n + 1),
          integral_map kernelDrift_measurable_fourX.aemeasurable hw_cont.aestronglyMeasurable]
      have hy_map :
          (∫ x : Vec (n + 1), w x ∂cubeProb (n + 1)) =
            ∫ z : Four (Vec (n + 1)), w z.y ∂productLaw (n + 1) Q := by
        rw [← kernelDrift_productLaw_snd hQ (n + 1),
          integral_map kernelDrift_measurable_fourY.aemeasurable hw_cont.aestronglyMeasurable]
      rw [← hy_map, hx_map]
    have h_lhs_red :
        (∫ z : Four (Vec (n + 1)),
            (w ((1 / 2 : ℝ) • (z.x + z.y)) - (w z.x + w z.y) / 2) ∂productLaw (n + 1) Q) =
          ∫ z : Four (Vec (n + 1)),
            (w ((1 / 2 : ℝ) • (z.x + z.y)) - w z.x) ∂productLaw (n + 1) Q := by
      have hint_avg :
          Integrable (fun z : Four (Vec (n + 1)) => (w z.x + w z.y) / 2)
            (productLaw (n + 1) Q) :=
        (hint_x.add hint_y).div_const 2
      rw [integral_sub hint_mid hint_avg,
        integral_div (2 : ℝ) (fun z : Four (Vec (n + 1)) => w z.x + w z.y),
        integral_add hint_x hint_y, h_eq_xy, integral_sub hint_mid hint_x]
      ring
    let term : Fin (n + 1) → Four (Vec (n + 1)) → ℝ :=
      fun j z => fderiv ℝ w z.x (Pi.single j 1) * ((z.x j + z.y j) / 2 - z.x j)
    have hterm_int : ∀ j : Fin (n + 1), Integrable (term j) (productLaw (n + 1) Q) := by
      intro j
      let dwj : Vec (n + 1) → ℝ := fun x => fderiv ℝ w x (Pi.single j 1)
      have hdwj_cont : Continuous dwj :=
        (hw_smooth.continuous_fderiv_apply (by simp)).comp (continuous_id.prodMk continuous_const)
      obtain ⟨Mj, hMj⟩ :=
        (kernelDrift_isCompact_cube (n + 1)).exists_bound_of_continuousOn hdwj_cont.continuousOn
      let Mj' : ℝ := max Mj 0
      have hMj'_nonneg : 0 ≤ Mj' := le_max_right Mj 0
      have hterm_cont : Continuous (term j) :=
        (hdwj_cont.comp kernelDrift_continuous_fourX).mul <|
          ((((continuous_apply j).comp kernelDrift_continuous_fourX).add
            ((continuous_apply j).comp kernelDrift_continuous_fourY)).div_const 2).sub
            ((continuous_apply j).comp kernelDrift_continuous_fourX)
      refine Integrable.of_bound hterm_cont.aestronglyMeasurable Mj' ?_
      filter_upwards [kernelDrift_ae_productLaw hQ (n + 1)] with z hz
      have hzx_cube : z.x ∈ cube (n + 1) := kernelDrift_openCube_subset_cube (n + 1) hz.1
      have hdw_le : |dwj z.x| ≤ Mj' := by
        have h := hMj z.x hzx_cube
        rw [Real.norm_eq_abs] at h
        exact h.trans (le_max_left Mj 0)
      have h_step : |(z.x j + z.y j) / 2 - z.x j| ≤ 1 := by
        have hxj := abs_lt.1 (hz.1 j)
        have hyj := abs_lt.1 (hz.2.1 j)
        rw [abs_le]
        constructor <;> linarith [hxj.1, hxj.2, hyj.1, hyj.2]
      rw [Real.norm_eq_abs]
      dsimp [term, dwj] at hdw_le ⊢
      rw [abs_mul]
      calc |fderiv ℝ w z.x (Pi.single j 1)| * |(z.x j + z.y j) / 2 - z.x j|
          ≤ Mj' * 1 := mul_le_mul hdw_le h_step (abs_nonneg _) hMj'_nonneg
        _ = Mj' := mul_one Mj'
    have h_conc_int :
        (∫ z : Four (Vec (n + 1)),
            (w ((1 / 2 : ℝ) • (z.x + z.y)) - w z.x) ∂productLaw (n + 1) Q) ≤
          ∑ j : Fin (n + 1), ∫ z : Four (Vec (n + 1)), term j z ∂productLaw (n + 1) Q := by
      rw [← integral_finsetSum Finset.univ (fun j _ => hterm_int j)]
      refine integral_mono_ae (hint_mid.sub hint_x)
        (integrable_finsetSum Finset.univ (fun j _ => hterm_int j)) ?_
      filter_upwards [kernelDrift_ae_productLaw hQ (n + 1)] with z hz
      have hzx : z.x ∈ cube (n + 1) := kernelDrift_openCube_subset_cube (n + 1) hz.1
      have hzo : (1 / 2 : ℝ) • (z.x + z.y) ∈ cube (n + 1) :=
        kernelDrift_openCube_subset_cube (n + 1) hz.2.2
      have hle := kernelDrift_concave_sub_le_sum hw_diff hw_conc hzx hzo
      refine hle.trans_eq ?_
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [term]
      ring
    have h_sum_coords :
        (∑ j : Fin (n + 1), ∫ z : Four (Vec (n + 1)), term j z ∂productLaw (n + 1) Q) ≤
          ∑ j : Fin (n + 1),
            (-2 * ∫ x : Vec (n + 1), (3 * (x j) ^ 2 - 1) * w x ∂cubeProb (n + 1)) :=
      Finset.sum_le_sum fun j _ =>
        kernelDrift_coord_bound hQ n j hw_smooth hw_conc ⟨B, hB⟩
    let rhsTerm : Fin (n + 1) → Vec (n + 1) → ℝ :=
      fun j x => (3 * (x j) ^ 2 - 1) * w x
    have hrhs_int : ∀ j : Fin (n + 1), Integrable (rhsTerm j) (cubeProb (n + 1)) := by
      intro j
      have hcont : Continuous (rhsTerm j) :=
        ((continuous_const.mul ((continuous_apply j).pow 2)).sub continuous_const).mul hw_cont
      refine Integrable.of_bound hcont.aestronglyMeasurable (4 * B) ?_
      filter_upwards [kernelDrift_ae_cubeProb hQ (n + 1)] with x hx
      have hxj := abs_lt.1 (hx j)
      have h_poly : |3 * (x j) ^ 2 - 1| ≤ 4 := by
        rw [abs_le]
        constructor <;> nlinarith [hxj.1, hxj.2]
      rw [Real.norm_eq_abs]
      dsimp [rhsTerm]
      rw [abs_mul]
      exact mul_le_mul h_poly (hB x) (abs_nonneg _) (by norm_num)
    have h_rhs_delta :
        (∑ j : Fin (n + 1),
            (-2 * ∫ x : Vec (n + 1), (3 * (x j) ^ 2 - 1) * w x ∂cubeProb (n + 1))) =
          2 * deltaOf w := by
      rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ (fun j _ => hrhs_int j)]
      have h_sum_score :
          (fun x : Vec (n + 1) => ∑ j : Fin (n + 1), (3 * (x j) ^ 2 - 1) * w x) =
            fun x : Vec (n + 1) => score x * w x := by
        ext x
        rw [← Finset.sum_mul]
        congr 1
        simp only [score, sqNorm, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]
      change (-2 : ℝ) * (∫ x : Vec (n + 1), ∑ j : Fin (n + 1), (3 * (x j) ^ 2 - 1) * w x
          ∂cubeProb (n + 1)) = 2 * deltaOf w
      rw [h_sum_score]
      unfold deltaOf
      ring
    rw [h_lhs_red]
    exact (h_conc_int.trans h_sum_coords).trans_eq h_rhs_delta

open scoped ContDiff Convolution Topology in
private lemma kernelDrift_exists_smooth_approx (d : ℕ) {u : Vec d → ℝ}
    (hu : ConcaveOn ℝ (openCube d) u) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x ∈ openCube d, |u x| ≤ B) :
    ∃ w : ℕ → Vec d → ℝ,
      (∀ m, ContDiff ℝ ∞ (w m)) ∧
      (∀ m, ConcaveOn ℝ (cube d) (w m)) ∧
      (∀ m x, |w m x| ≤ B) ∧
      (∀ x ∈ openCube d, Filter.Tendsto (fun m => w m x) Filter.atTop (𝓝 (u x))) := by
  let s : ℕ → ℝ := fun m => ((m : ℝ) + 1) / ((m : ℝ) + 2)
  let ε : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hs_pos : ∀ m : ℕ, 0 < s m := fun m => by dsimp [s]; positivity
  have hε_pos : ∀ m : ℕ, 0 < ε m := fun m => by dsimp [ε]; positivity
  have hsε : ∀ m : ℕ, s m * (1 + ε m) = 1 := by
    intro m
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
    dsimp [s, ε]
    field_simp
    ring
  let φ : ∀ m : ℕ, ContDiffBump (0 : Vec d) :=
    fun m => ⟨ε m / 2, ε m, half_pos (hε_pos m), half_lt_self (hε_pos m)⟩
  let U : ℕ → Set (Vec d) := fun m => {x : Vec d | s m • x ∈ openCube d}
  let f : ℕ → Vec d → ℝ := fun m => (U m).indicator (fun x => u (s m • x))
  let w : ℕ → Vec d → ℝ :=
    fun m => ((φ m).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f m)
  have hu_cont : ContinuousOn u (openCube d) := hu.continuousOn (kernelDrift_isOpen_openCube d)
  have hU_open : ∀ m : ℕ, IsOpen (U m) := fun m =>
    (kernelDrift_isOpen_openCube d).preimage (continuous_const_smul (s m))
  have hf_meas : ∀ m : ℕ, AEStronglyMeasurable (f m) volume := by
    intro m
    have hsm_cont : Continuous (fun x : Vec d => s m • x) := continuous_const_smul (s m)
    have hcomp_cont : ContinuousOn (fun x : Vec d => u (s m • x)) (U m) :=
      hu_cont.comp hsm_cont.continuousOn (fun _ hx => hx)
    exact (aestronglyMeasurable_indicator_iff (hU_open m).measurableSet).2
      (hcomp_cont.aestronglyMeasurable (hU_open m).measurableSet)
  have hf_bdd : ∀ (m : ℕ) (x : Vec d), |f m x| ≤ B := by
    intro m x
    by_cases hx : x ∈ U m
    · simp only [f, Set.indicator_of_mem hx]
      exact hB (s m • x) hx
    · simp only [f, Set.indicator_of_notMem hx, abs_zero]
      exact hB0
  have hf_loc : ∀ m : ℕ, LocallyIntegrable (f m) volume := fun m =>
    (memLp_top_of_bound (hf_meas m) B
      (Filter.Eventually.of_forall fun x =>
        by simpa [Real.norm_eq_abs] using hf_bdd m x)).locallyIntegrable le_top
  have hconv_int : ∀ (m : ℕ) (z : Vec d),
      Integrable (fun t => (φ m).normed volume t * f m (z - t)) volume := by
    intro m z
    simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
      ((φ m).hasCompactSupport_normed.convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) (φ m).continuous_normed (hf_loc m) z).integrable
  refine ⟨w, ?_, ?_, ?_, ?_⟩
  · intro m
    exact (φ m).hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (φ m).contDiff_normed (hf_loc m)
  · intro m
    refine ⟨kernelDrift_convex_cube d, fun x hx y hy a b ha hb hab => ?_⟩
    have hz_mem : ∀ {z : Vec d}, z ∈ cube d →
        ∀ {t : Vec d}, t ∈ Metric.ball (0 : Vec d) (ε m) → z - t ∈ U m := by
      intro z hz t ht i
      have ht_norm : ‖t‖ < ε m := by simpa [Metric.mem_ball, dist_zero_right] using ht
      have hti_le : |t i| ≤ ‖t‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm t i
      have hti : |t i| < ε m := hti_le.trans_lt ht_norm
      have hzi : |z i| ≤ 1 := hz i
      have hsub : |z i - t i| < 1 + ε m :=
        abs_lt.2 ⟨by linarith [(abs_le.1 hzi).1, (abs_lt.1 hti).2],
          by linarith [(abs_le.1 hzi).2, (abs_lt.1 hti).1]⟩
      simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul, abs_of_pos (hs_pos m)]
      calc s m * |z i - t i|
          < s m * (1 + ε m) := mul_lt_mul_of_pos_left hsub (hs_pos m)
        _ = 1 := hsε m
    have hab_cube : a • x + b • y ∈ cube d := (kernelDrift_convex_cube d) hx hy ha hb hab
    have hw_def : ∀ z : Vec d, w m z = ∫ t, (φ m).normed volume t * f m (z - t) := fun z => by
      simp [w, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    simp only [smul_eq_mul, hw_def]
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hconv_int m x).const_mul a) ((hconv_int m y).const_mul b)]
    refine integral_mono (((hconv_int m x).const_mul a).add ((hconv_int m y).const_mul b))
      (hconv_int m (a • x + b • y)) fun t => ?_
    dsimp only
    by_cases hφ0 : (φ m).normed (volume : Measure (Vec d)) t = 0
    · simp [hφ0]
    · have ht_supp : t ∈ Function.support ((φ m).normed (volume : Measure (Vec d))) := hφ0
      rw [(φ m).support_normed_eq] at ht_supp
      have ht_ball : t ∈ Metric.ball (0 : Vec d) (ε m) := ht_supp
      have hxt : x - t ∈ U m := hz_mem hx ht_ball
      have hyt : y - t ∈ U m := hz_mem hy ht_ball
      have hab_t : (a • x + b • y) - t ∈ U m := hz_mem hab_cube ht_ball
      simp only [f, Set.indicator_of_mem hxt, Set.indicator_of_mem hyt, Set.indicator_of_mem hab_t]
      have h_lin : s m • ((a • x + b • y) - t) = a • (s m • (x - t)) + b • (s m • (y - t)) := by
        have ha_eq : a = 1 - b := by linarith
        ext i
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, ha_eq]
        ring
      have h_conc :
          a * u (s m • (x - t)) + b * u (s m • (y - t)) ≤ u (s m • ((a • x + b • y) - t)) := by
        simpa only [smul_eq_mul, h_lin] using hu.2 hxt hyt ha hb hab
      have h_mul := mul_le_mul_of_nonneg_left h_conc ((φ m).nonneg_normed (μ := volume) t)
      linarith
  · intro m x
    have hw_def : w m x = ∫ t, (φ m).normed volume t * f m (x - t) := by
      simp [w, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    have h_abs_int : Integrable (fun t => |(φ m).normed volume t * f m (x - t)|) volume := by
      simpa only [Real.norm_eq_abs] using (hconv_int m x).norm
    calc |w m x|
        = |∫ t, (φ m).normed volume t * f m (x - t)| := by rw [hw_def]
      _ ≤ ∫ t, |(φ m).normed volume t * f m (x - t)| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun t => (φ m).normed volume t * f m (x - t))
      _ ≤ ∫ t, (φ m).normed volume t * B := by
            refine integral_mono h_abs_int ((φ m).integrable_normed.mul_const B) fun t => ?_
            rw [abs_mul, abs_of_nonneg ((φ m).nonneg_normed t)]
            exact mul_le_mul_of_nonneg_left (hf_bdd m (x - t)) ((φ m).nonneg_normed t)
      _ = (∫ t, (φ m).normed volume t) * B := integral_mul_const B _
      _ = B := by rw [(φ m).integral_normed, one_mul]
  · intro x hx
    have hφ_out : Filter.Tendsto (fun m : ℕ => (φ m).rOut) Filter.atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hs_lim : Filter.Tendsto s Filter.atTop (𝓝 (1 : ℝ)) := by
      have h_shift :
          Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (((m + 1 : ℕ) : ℝ) + 1)) Filter.atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)
      have h_sub :
          Filter.Tendsto (fun m : ℕ => (1 : ℝ) - 1 / (((m + 1 : ℕ) : ℝ) + 1))
            Filter.atTop (𝓝 ((1 : ℝ) - 0)) :=
        tendsto_const_nhds.sub h_shift
      rw [sub_zero] at h_sub
      refine h_sub.congr fun m => ?_
      have hm2 : ((m : ℝ) + 2) ≠ 0 := by positivity
      have hm2' : (((m + 1 : ℕ) : ℝ) + 1) = (m : ℝ) + 2 := by push_cast; ring
      rw [hm2']
      dsimp [s]
      field_simp
      ring
    let ψ : ℕ × Vec d → Vec d := fun p => s p.1 • p.2
    have hψ_lim : Filter.Tendsto ψ (Filter.atTop ×ˢ 𝓝 x) (𝓝 x) := by
      have h1 : Filter.Tendsto ψ (Filter.atTop ×ˢ 𝓝 x) (𝓝 ((1 : ℝ) • x)) :=
        (hs_lim.comp Filter.tendsto_fst).smul Filter.tendsto_snd
      rwa [one_smul] at h1
    have hu_at : ContinuousAt u x :=
      hu_cont.continuousAt ((kernelDrift_isOpen_openCube d).mem_nhds hx)
    have hu_ψ : Filter.Tendsto (fun p : ℕ × Vec d => u (ψ p)) (Filter.atTop ×ˢ 𝓝 x) (𝓝 (u x)) :=
      hu_at.tendsto.comp hψ_lim
    have h_ev_mem : ∀ᶠ p : ℕ × Vec d in Filter.atTop ×ˢ 𝓝 x, ψ p ∈ openCube d :=
      hψ_lim.eventually ((kernelDrift_isOpen_openCube d).mem_nhds hx)
    have h_uncurry :
        Filter.Tendsto (Function.uncurry f) (Filter.atTop ×ˢ 𝓝 x) (𝓝 (u x)) := by
      refine hu_ψ.congr' ?_
      filter_upwards [h_ev_mem] with p hp
      have hpU : p.2 ∈ U p.1 := hp
      simp [Function.uncurry, f, ψ, Set.indicator_of_mem hpU]
    exact ContDiffBump.convolution_tendsto_right hφ_out (Filter.Eventually.of_forall hf_meas)
      h_uncurry tendsto_const_nhds

open scoped ContDiff Topology in
private lemma kernelDrift_main {κ : ℝ} {Q : Measure (Four ℝ)} (hQ : LineLaw κ Q) (d : ℕ)
    {u : Vec d → ℝ} (hu : ConcaveOn ℝ (openCube d) u) (hb : BoundedOnCube u) :
    (∫ z : Four (Vec d), (u ((1 / 2 : ℝ) • (z.x + z.y)) - (u z.x + u z.y) / 2) ∂productLaw d Q) ≤
      2 * deltaOf u := by
  haveI : IsProbabilityMeasure (productLaw d Q) := kernelDrift_isProb_productLaw hQ d
  haveI : IsProbabilityMeasure (cubeProb d) := kernelDrift_isProb_cubeProb hQ d
  obtain ⟨B₀, hB₀⟩ := hb
  let B : ℝ := max B₀ 0
  have hB_nonneg : 0 ≤ B := le_max_right B₀ 0
  have hB : ∀ x ∈ openCube d, |u x| ≤ B := fun x hx => (hB₀ x hx).trans (le_max_left B₀ 0)
  obtain ⟨w, hw_smooth, hw_conc, hw_bdd, hw_tendsto⟩ :=
    kernelDrift_exists_smooth_approx d hu hB_nonneg hB
  have h_ineq : ∀ m : ℕ,
      (∫ z : Four (Vec d),
          (w m ((1 / 2 : ℝ) • (z.x + z.y)) - (w m z.x + w m z.y) / 2) ∂productLaw d Q) ≤
        2 * deltaOf (w m) :=
    fun m => kernelDrift_smooth_defect hQ d (hw_smooth m) (hw_conc m) ⟨B, hw_bdd m⟩
  let F_L : ℕ → Four (Vec d) → ℝ :=
    fun m z => w m ((1 / 2 : ℝ) • (z.x + z.y)) - (w m z.x + w m z.y) / 2
  let f_L : Four (Vec d) → ℝ :=
    fun z => u ((1 / 2 : ℝ) • (z.x + z.y)) - (u z.x + u z.y) / 2
  have hFL_meas : ∀ m : ℕ, AEStronglyMeasurable (F_L m) (productLaw d Q) := by
    intro m
    have hwc : Continuous (w m) := (hw_smooth m).continuous
    have hc : Continuous (F_L m) :=
      (hwc.comp ((kernelDrift_continuous_fourX.add
        kernelDrift_continuous_fourY).const_smul (1 / 2 : ℝ))).sub <|
        ((hwc.comp kernelDrift_continuous_fourX).add
          (hwc.comp kernelDrift_continuous_fourY)).div_const 2
    exact hc.aestronglyMeasurable
  have hFL_bdd : ∀ m : ℕ, ∀ᵐ z ∂productLaw d Q, ‖F_L m z‖ ≤ 2 * B := by
    intro m
    refine Filter.Eventually.of_forall fun z => ?_
    have h1 := abs_le.1 (hw_bdd m ((1 / 2 : ℝ) • (z.x + z.y)))
    have h2 := abs_le.1 (hw_bdd m z.x)
    have h3 := abs_le.1 (hw_bdd m z.y)
    rw [Real.norm_eq_abs, abs_le]
    dsimp [F_L]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  have hFL_lim :
      ∀ᵐ z ∂productLaw d Q, Filter.Tendsto (fun m => F_L m z) Filter.atTop (𝓝 (f_L z)) := by
    filter_upwards [kernelDrift_ae_productLaw hQ d] with z hz
    exact (hw_tendsto _ hz.2.2).sub (((hw_tendsto _ hz.1).add (hw_tendsto _ hz.2.1)).div_const 2)
  have h_tendsto_L :
      Filter.Tendsto (fun m => ∫ z, F_L m z ∂productLaw d Q) Filter.atTop
        (𝓝 (∫ z, f_L z ∂productLaw d Q)) :=
    tendsto_integral_of_dominated_convergence (fun _ => 2 * B) hFL_meas
      (integrable_const (2 * B)) hFL_bdd hFL_lim
  let F_R : ℕ → Vec d → ℝ := fun m x => score x * w m x
  let f_R : Vec d → ℝ := fun x => score x * u x
  have hscore_cont : Continuous (score : Vec d → ℝ) := by
    unfold score sqNorm
    exact (continuous_const.mul (continuous_finsetSum Finset.univ
      fun i _ => (continuous_apply i).pow 2)).sub continuous_const
  have hFR_meas : ∀ m : ℕ, AEStronglyMeasurable (F_R m) (cubeProb d) := fun m =>
    (hscore_cont.mul (hw_smooth m).continuous).aestronglyMeasurable
  have hFR_bdd : ∀ m : ℕ, ∀ᵐ x ∂cubeProb d, ‖F_R m x‖ ≤ (3 * (d : ℝ)) * B := by
    intro m
    filter_upwards [kernelDrift_ae_cubeProb hQ d] with x hx
    have hsq_nonneg : 0 ≤ sqNorm x :=
      Finset.sum_nonneg fun i _ => sq_nonneg (x i)
    have hsq_le : sqNorm x ≤ (d : ℝ) := by
      unfold sqNorm
      calc (∑ i : Fin d, (x i) ^ 2)
          ≤ ∑ _ : Fin d, (1 : ℝ) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hxi := abs_lt.1 (hx i)
            nlinarith [hxi.1, hxi.2]
        _ = (d : ℝ) := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have hscore_abs : |score x| ≤ 3 * (d : ℝ) := by
      have hd_nonneg : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
      unfold score
      rw [abs_le]
      constructor <;> linarith
    rw [Real.norm_eq_abs]
    dsimp [F_R]
    rw [abs_mul]
    exact mul_le_mul hscore_abs (hw_bdd m x) (abs_nonneg _)
      (mul_nonneg (by norm_num) (Nat.cast_nonneg d))
  have hFR_lim :
      ∀ᵐ x ∂cubeProb d, Filter.Tendsto (fun m => F_R m x) Filter.atTop (𝓝 (f_R x)) := by
    filter_upwards [kernelDrift_ae_cubeProb hQ d] with x hx
    exact tendsto_const_nhds.mul (hw_tendsto x hx)
  have h_tendsto_R_int :
      Filter.Tendsto (fun m => ∫ x, F_R m x ∂cubeProb d) Filter.atTop
        (𝓝 (∫ x, f_R x ∂cubeProb d)) :=
    tendsto_integral_of_dominated_convergence (fun _ => (3 * (d : ℝ)) * B) hFR_meas
      (integrable_const ((3 * (d : ℝ)) * B)) hFR_bdd hFR_lim
  have h_tendsto_R :
      Filter.Tendsto (fun m => 2 * deltaOf (w m)) Filter.atTop (𝓝 (2 * deltaOf u)) :=
    tendsto_const_nhds.mul h_tendsto_R_int.neg
  exact le_of_tendsto_of_tendsto' h_tendsto_L h_tendsto_R h_ineq

/-- The mean midpoint defect of a concave function on the cube. -/
theorem productLaw_defect {κ : ℝ} {Q : Measure (Four ℝ)} (hQ : LineLaw κ Q) (d : ℕ)
    {u : Vec d → ℝ} (hu : ConcaveOn ℝ (openCube d) u) (hb : BoundedOnCube u) :
    (∫ z : Four (Vec d), (u ((1 / 2 : ℝ) • (z.x + z.y)) - (u z.x + u z.y) / 2) ∂productLaw d Q) ≤
      2 * deltaOf u := by
  exact kernelDrift_main hQ d hu hb

end CubeMarginal
