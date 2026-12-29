-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.KernelDefs

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CubeMarginal

private def kernelProduct_pack {d : ℕ} (w : Fin d → Four ℝ) : Four (Vec d) :=
  (fun i => (w i).x, fun i => (w i).y, fun i => (w i).u, fun i => (w i).v)

private lemma kernelProduct_pack_meas (d : ℕ) :
    Measurable (@kernelProduct_pack d) := by
  unfold kernelProduct_pack Four.x Four.y Four.u Four.v
  fun_prop

private lemma kernelProduct_mx {X : Type} [MeasurableSpace X] :
    Measurable (@Four.x X) := by
  exact measurable_fst

private lemma kernelProduct_my {X : Type} [MeasurableSpace X] :
    Measurable (@Four.y X) := by
  exact measurable_fst.comp measurable_snd

private lemma kernelProduct_mu {X : Type} [MeasurableSpace X] :
    Measurable (@Four.u X) := by
  exact measurable_fst.comp (measurable_snd.comp measurable_snd)

private lemma kernelProduct_mv {X : Type} [MeasurableSpace X] :
    Measurable (@Four.v X) := by
  exact measurable_snd.comp (measurable_snd.comp measurable_snd)

private lemma kernelProduct_ms {X : Type} [MeasurableSpace X] :
    Measurable (@Four.swap X) := by
  unfold Four.swap
  fun_prop

private lemma kernelProduct_mf {X : Type} [MeasurableSpace X] :
    Measurable (@Four.flip X) := by
  unfold Four.flip
  fun_prop

private lemma kernelProduct_prob {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) (d : ℕ) :
    IsProbabilityMeasure (productLaw d Q) := by
  letI := hQ.prob
  change IsProbabilityMeasure ((Measure.pi fun _ : Fin d => Q).map kernelProduct_pack)
  constructor
  rw [Measure.map_apply (kernelProduct_pack_meas d) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private lemma kernelProduct_unit_prob {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) : IsProbabilityMeasure unitProb := by
  letI := hQ.prob
  rw [← hQ.fst]
  constructor
  rw [Measure.map_apply kernelProduct_mx MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private lemma kernelProduct_rect_meas {X : Type} [MeasurableSpace X]
    {d : ℕ} (s : Fin d → Set X) (hs : ∀ i, MeasurableSet (s i)) :
    MeasurableSet (Set.pi Set.univ s) := by
  have he : Set.pi Set.univ s =
      ⋂ i : Fin d, (fun w : Fin d → X => w i) ⁻¹' s i := by
    ext w
    simp [Set.mem_pi]
  rw [he]
  exact MeasurableSet.iInter fun i => (measurable_pi_apply i) (hs i)

private lemma kernelProduct_pi_map {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    (d : ℕ) (μ : Measure X) [IsFiniteMeasure μ]
    (f : X → Y) (hf : Measurable f) :
    (Measure.pi fun _ : Fin d => μ).map (fun w i => f (w i)) =
      Measure.pi fun _ : Fin d => μ.map f := by
  have hm : Measurable (fun w : Fin d → X => fun i => f (w i)) := by
    apply measurable_pi_lambda
    intro i
    exact hf.comp (measurable_pi_apply i)
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply hm (kernelProduct_rect_meas s hs)]
  have he : (fun w : Fin d → X => fun i => f (w i)) ⁻¹' Set.pi Set.univ s =
      Set.pi Set.univ (fun i => f ⁻¹' s i) := by
    ext w
    simp [Set.mem_pi]
  rw [he, Measure.pi_pi]
  exact Finset.prod_congr rfl fun i _ => (Measure.map_apply hf (hs i)).symm

private lemma kernelProduct_cube_pi (d : ℕ) :
    Measure.pi (fun _ : Fin d => unitProb) = cubeProb d := by
  have hu : unitProb =
      (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1) := by
    unfold unitProb
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc]
  letI : IsFiniteMeasure unitProb := by
    constructor
    rw [hu, Measure.smul_apply, smul_eq_mul,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact ENNReal.mul_lt_top (by norm_num) isCompact_Icc.measure_lt_top
  apply Measure.pi_eq
  intro s hs
  let t : Fin d → Set ℝ := fun i => s i ∩ Icc (-1 : ℝ) 1
  have he : Set.pi Set.univ s ∩ cube d = Set.pi Set.univ t := by
    ext x
    simp [Set.mem_pi, t, cube, abs_le, forall_and]
  have hv : (volume : Measure (Vec d)) (Set.pi Set.univ t) =
      ∏ i, volume (t i) := by
    change (Measure.pi fun _ : Fin d => (volume : Measure ℝ))
      (Set.pi Set.univ t) = _
    rw [Measure.pi_pi]
  have hval (i : Fin d) :
      unitProb (s i) = (2 : ℝ≥0∞)⁻¹ * volume (t i) := by
    unfold t
    rw [hu, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hs i)]
  unfold cubeProb
  rw [Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply (kernelProduct_rect_meas s hs), he, hv]
  simp only [hval, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.inv_pow]

private lemma kernelProduct_pi_mono {X : Type} [MeasurableSpace X]
    (d : ℕ) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≤ ν) :
    (Measure.pi fun _ : Fin d => μ) ≤ Measure.pi fun _ : Fin d => ν := by
  induction d with
  | zero =>
    apply le_of_eq
    apply Measure.pi_eq
    intro s _
    rw [Measure.pi_pi]
    simp
  | succ d ih =>
    have hm := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (d + 1) => μ) 0).symm
    have hn := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (d + 1) => ν) 0).symm
    have hp := Measure.prod_mono h ih
    rw [← hm.map_eq, ← hn.map_eq]
    apply Measure.le_iff.mpr
    intro s hs
    rw [Measure.map_apply hm.measurable hs, Measure.map_apply hn.measurable hs]
    exact hp _

private lemma kernelProduct_pi_le {X : Type} [MeasurableSpace X]
    (d : ℕ) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ ≤ (2 : ℝ≥0∞) • ν) :
    (Measure.pi fun _ : Fin d => μ) ≤
      (2 : ℝ≥0∞) ^ d • Measure.pi (fun _ : Fin d => ν) := by
  letI : IsFiniteMeasure ((2 : ℝ≥0∞) • ν) := by
    constructor
    rw [Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top ν Set.univ)
  refine (kernelProduct_pi_mono d μ ((2 : ℝ≥0∞) • ν) h).trans ?_
  apply le_of_eq
  apply Measure.pi_eq
  intro s _
  simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma kernelProduct_ae_pi {X : Type} [MeasurableSpace X]
    (d : ℕ) {μ : Measure X} [IsProbabilityMeasure μ]
    {p : X → Prop} (h : ∀ᵐ x ∂μ, p x) :
    ∀ᵐ w ∂(Measure.pi fun _ : Fin d => μ), ∀ i, p (w i) := by
  obtain ⟨s, hs, hms, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp h)
  have hm : MeasurableSet (Set.pi Set.univ (fun _ : Fin d => sᶜ)) := by
    have he : Set.pi Set.univ (fun _ : Fin d => sᶜ) =
        ⋂ i : Fin d, (fun w : Fin d → X => w i) ⁻¹' sᶜ := by
      ext w
      simp [Set.mem_pi]
    rw [he]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) hms.compl
  have ha : ∀ᵐ w ∂(Measure.pi fun _ : Fin d => μ),
      w ∈ Set.pi Set.univ (fun _ : Fin d => sᶜ) := by
    rw [ae_iff]
    change (Measure.pi fun _ : Fin d => μ)
      (Set.pi Set.univ (fun _ : Fin d => sᶜ))ᶜ = 0
    rw [measure_compl hm (measure_ne_top _ _), measure_univ, Measure.pi_pi]
    simp [measure_compl hms (measure_ne_top μ s), hz]
  filter_upwards [ha] with w hw i
  by_contra hn
  exact (hw i (Set.mem_univ i)) (hs hn)

private lemma kernelProduct_fst {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) (d : ℕ) :
    (productLaw d Q).map Four.x = cubeProb d := by
  letI := hQ.prob
  change ((Measure.pi fun _ : Fin d => Q).map kernelProduct_pack).map Four.x = _
  rw [Measure.map_map kernelProduct_mx (kernelProduct_pack_meas d)]
  change (Measure.pi fun _ : Fin d => Q).map (fun w i => (w i).x) = _
  rw [kernelProduct_pi_map d Q Four.x kernelProduct_mx, hQ.fst,
    kernelProduct_cube_pi]

private lemma kernelProduct_cube_prob {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) (d : ℕ) : IsProbabilityMeasure (cubeProb d) := by
  letI := kernelProduct_prob hQ d
  rw [← kernelProduct_fst hQ d]
  constructor
  rw [Measure.map_apply kernelProduct_mx MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private lemma kernelProduct_swap {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) (d : ℕ) :
    (productLaw d Q).map Four.swap = productLaw d Q := by
  letI := hQ.prob
  have hm : Measurable (fun w : Fin d → Four ℝ => fun i => (w i).swap) := by
    apply measurable_pi_lambda
    intro i
    exact kernelProduct_ms.comp (measurable_pi_apply i)
  have he :
      (Measure.pi fun _ : Fin d => Q).map (fun w i => (w i).swap) =
        Measure.pi fun _ : Fin d => Q := by
    rw [kernelProduct_pi_map d Q Four.swap kernelProduct_ms, hQ.swap]
  change ((Measure.pi fun _ : Fin d => Q).map kernelProduct_pack).map Four.swap =
    (Measure.pi fun _ : Fin d => Q).map kernelProduct_pack
  rw [Measure.map_map kernelProduct_ms (kernelProduct_pack_meas d)]
  calc
    _ = ((Measure.pi fun _ : Fin d => Q).map
        (fun w i => (w i).swap)).map kernelProduct_pack := by
      rw [Measure.map_map (kernelProduct_pack_meas d) hm]
      rfl
    _ = _ := by rw [he]

private lemma kernelProduct_flip {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) (d : ℕ) :
    (productLaw d Q).map Four.flip = productLaw d Q := by
  letI := hQ.prob
  have hm : Measurable (fun w : Fin d → Four ℝ => fun i => (w i).flip) := by
    apply measurable_pi_lambda
    intro i
    exact kernelProduct_mf.comp (measurable_pi_apply i)
  have he :
      (Measure.pi fun _ : Fin d => Q).map (fun w i => (w i).flip) =
        Measure.pi fun _ : Fin d => Q := by
    rw [kernelProduct_pi_map d Q Four.flip kernelProduct_mf, hQ.flip]
  change ((Measure.pi fun _ : Fin d => Q).map kernelProduct_pack).map Four.flip =
    (Measure.pi fun _ : Fin d => Q).map kernelProduct_pack
  rw [Measure.map_map kernelProduct_mf (kernelProduct_pack_meas d)]
  calc
    _ = ((Measure.pi fun _ : Fin d => Q).map
        (fun w i => (w i).flip)).map kernelProduct_pack := by
      rw [Measure.map_map (kernelProduct_pack_meas d) hm]
      rfl
    _ = _ := by rw [he]

private lemma kernelProduct_sum {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) (d : ℕ) :
    ∀ᵐ z ∂productLaw d Q, z.x + z.y = z.u + z.v := by
  letI := hQ.prob
  change ∀ᵐ z ∂(Measure.pi fun _ : Fin d => Q).map kernelProduct_pack,
    z.x + z.y = z.u + z.v
  have hm : MeasurableSet {z : Four (Vec d) | z.x + z.y = z.u + z.v} :=
    measurableSet_eq_fun
      (kernelProduct_mx.add kernelProduct_my)
      (kernelProduct_mu.add kernelProduct_mv)
  apply (ae_map_iff (kernelProduct_pack_meas d).aemeasurable
    (p := fun z : Four (Vec d) => z.x + z.y = z.u + z.v) hm).mpr
  filter_upwards [kernelProduct_ae_pi d hQ.sum] with w hw
  exact funext hw

private lemma kernelProduct_chord_set (d : ℕ) :
    MeasurableSet {z : Four (Vec d) |
      ∀ s ∈ Icc (-2 : ℝ) 2, z.x + s • (z.y - z.x) ∈ openCube d} := by
  have he :
      {z : Four (Vec d) |
        ∀ s ∈ Icc (-2 : ℝ) 2, z.x + s • (z.y - z.x) ∈ openCube d} =
      {z : Four (Vec d) |
        (∀ i, |z.x i + (-2 : ℝ) * (z.y i - z.x i)| < 1) ∧
        (∀ i, |z.x i + (2 : ℝ) * (z.y i - z.x i)| < 1)} := by
    ext z
    constructor
    · intro h
      exact ⟨h (-2) (by constructor <;> norm_num), h 2 (by constructor <;> norm_num)⟩
    · rintro ⟨hl, hr⟩ s hs i
      change |z.x i + s * (z.y i - z.x i)| < 1
      obtain ⟨hl₁, hl₂⟩ := abs_lt.mp (hl i)
      obtain ⟨hr₁, hr₂⟩ := abs_lt.mp (hr i)
      obtain ⟨hs₁, hs₂⟩ := hs
      rw [abs_lt]
      rcases le_total 0 (z.y i - z.x i) with h | h
      · constructor
        · nlinarith [mul_le_mul_of_nonneg_right hs₁ h]
        · nlinarith [mul_le_mul_of_nonneg_right hs₂ h]
      · constructor
        · nlinarith [mul_le_mul_of_nonpos_right hs₂ h]
        · nlinarith [mul_le_mul_of_nonpos_right hs₁ h]
  rw [he]
  have hm (s : ℝ) :
      MeasurableSet {z : Four (Vec d) | ∀ i, |z.x i + s * (z.y i - z.x i)| < 1} := by
    simp only [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro i
    apply measurableSet_lt _ measurable_const
    unfold Four.x Four.y
    fun_prop
  exact (hm (-2)).inter (hm 2)

private lemma kernelProduct_chord {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) (d : ℕ) :
    ∀ᵐ z ∂productLaw d Q, ∀ s ∈ Icc (-2 : ℝ) 2,
      z.x + s • (z.y - z.x) ∈ openCube d := by
  letI := hQ.prob
  change ∀ᵐ z ∂(Measure.pi fun _ : Fin d => Q).map kernelProduct_pack,
    ∀ s ∈ Icc (-2 : ℝ) 2, z.x + s • (z.y - z.x) ∈ openCube d
  rw [ae_map_iff (kernelProduct_pack_meas d).aemeasurable
    (kernelProduct_chord_set d)]
  filter_upwards [kernelProduct_ae_pi d hQ.chord] with w hw s hs i
  exact abs_lt.mpr (hw i s hs)

private lemma kernelProduct_mid {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) (d : ℕ) :
    (productLaw d Q).map (fun z => (1 / 2 : ℝ) • (z.x + z.y)) ≤
      (2 : ℝ≥0∞) ^ d • cubeProb d := by
  letI := hQ.prob
  letI := kernelProduct_unit_prob hQ
  let m : Four ℝ → ℝ := fun z => (z.x + z.y) / 2
  have hm : Measurable m := by
    unfold m Four.x Four.y
    fun_prop
  have hm' : Measurable (fun z : Four (Vec d) => (1 / 2 : ℝ) • (z.x + z.y)) := by
    unfold Four.x Four.y
    fun_prop
  have he : (fun z : Four (Vec d) => (1 / 2 : ℝ) • (z.x + z.y)) ∘
      (@kernelProduct_pack d) = (fun w i => m (w i)) := by
    funext w i
    change (1 / 2 : ℝ) * ((w i).x + (w i).y) = ((w i).x + (w i).y) / 2
    ring
  change ((Measure.pi fun _ : Fin d => Q).map kernelProduct_pack).map
    (fun z => (1 / 2 : ℝ) • (z.x + z.y)) ≤ _
  rw [Measure.map_map hm' (kernelProduct_pack_meas d), he,
    kernelProduct_pi_map d Q m hm, ← kernelProduct_cube_pi d]
  exact kernelProduct_pi_le d (Q.map m) unitProb hQ.mid_le

private def kernelProduct_B {X : Type} [MeasurableSpace X] (f : X → ℝ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, |f x| ≤ C

private lemma kernelProduct_B.const {X : Type} [MeasurableSpace X] (c : ℝ) :
    kernelProduct_B (fun _ : X => c) :=
  ⟨measurable_const, |c|, fun _ => le_rfl⟩

private lemma kernelProduct_B.comp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → ℝ} (hf : kernelProduct_B f) {g : Y → X} (hg : Measurable g) :
    kernelProduct_B (fun y => f (g y)) := by
  obtain ⟨hm, C, hC⟩ := hf
  exact ⟨hm.comp hg, C, fun y => hC (g y)⟩

private lemma kernelProduct_B.add {X : Type} [MeasurableSpace X]
    {f g : X → ℝ} (hf : kernelProduct_B f) (hg : kernelProduct_B g) :
    kernelProduct_B (fun x => f x + g x) := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hn, D, hD⟩ := hg
  exact ⟨hm.add hn, C + D, fun x =>
    (abs_add_le (f x) (g x)).trans (add_le_add (hC x) (hD x))⟩

private lemma kernelProduct_B.sub {X : Type} [MeasurableSpace X]
    {f g : X → ℝ} (hf : kernelProduct_B f) (hg : kernelProduct_B g) :
    kernelProduct_B (fun x => f x - g x) := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hn, D, hD⟩ := hg
  refine ⟨hm.sub hn, C + D, fun x => ?_⟩
  change |f x - g x| ≤ C + D
  rw [sub_eq_add_neg]
  exact (abs_add_le _ _).trans
    (add_le_add (hC x) (by simpa using hD x))

private lemma kernelProduct_B.mul {X : Type} [MeasurableSpace X]
    {f g : X → ℝ} (hf : kernelProduct_B f) (hg : kernelProduct_B g) :
    kernelProduct_B (fun x => f x * g x) := by
  obtain ⟨hm, C, hC⟩ := hf
  obtain ⟨hn, D, hD⟩ := hg
  refine ⟨hm.mul hn, C * D, fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC x) (hD x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))

private lemma kernelProduct_B.sq {X : Type} [MeasurableSpace X]
    {f : X → ℝ} (hf : kernelProduct_B f) :
    kernelProduct_B (fun x => f x ^ 2) := by
  simpa only [pow_two] using hf.mul hf

private lemma kernelProduct_B.int {X : Type} [MeasurableSpace X]
    {f : X → ℝ} (hf : kernelProduct_B f) (μ : Measure X) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨hm, C, hC⟩ := hf
  exact Integrable.of_bound hm.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hC x)

private lemma kernelProduct_B.left {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    {f : X × Y → ℝ} (hf : kernelProduct_B f) (x : X) :
    kernelProduct_B (fun y => f (x, y)) :=
  hf.comp (measurable_const.prodMk measurable_id)

private lemma kernelProduct_B.right {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    {f : X × Y → ℝ} (hf : kernelProduct_B f) (y : Y) :
    kernelProduct_B (fun x => f (x, y)) :=
  hf.comp (measurable_id.prodMk measurable_const)

private lemma kernelProduct_B.avg {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    {f : X × Y → ℝ} (hf : kernelProduct_B f)
    (ν : Measure Y) [IsProbabilityMeasure ν] :
    kernelProduct_B (fun x => ∫ y, f (x, y) ∂ν) := by
  refine ⟨?_, ?_⟩
  · exact hf.1.stronglyMeasurable.integral_prod_right'.measurable
  · obtain ⟨C, hC⟩ := hf.2
    refine ⟨C, fun x => ?_⟩
    calc
      |∫ y, f (x, y) ∂ν| ≤ ∫ y, |f (x, y)| ∂ν :=
        abs_integral_le_integral_abs
      _ ≤ ∫ _ : Y, C ∂ν :=
        integral_mono ((hf.left x).int ν).abs (integrable_const C)
          (fun y => hC (x, y))
      _ = C := by simp

private lemma kernelProduct_B.avgLeft {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    {f : X × Y → ℝ} (hf : kernelProduct_B f)
    (μ : Measure X) [IsProbabilityMeasure μ] :
    kernelProduct_B (fun y => ∫ x, f (x, y) ∂μ) := by
  exact (hf.comp measurable_swap).avg μ

private lemma kernelProduct_comm {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X × Y → ℝ} (hf : kernelProduct_B f) :
    (∫ x, ∫ y, f (x, y) ∂ν ∂μ) = ∫ y, ∫ x, f (x, y) ∂μ ∂ν := by
  exact integral_integral_swap (f := fun x y => f (x, y)) (hf.int (μ.prod ν))

private lemma kernelProduct_eval {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p : X → Y}
    (hp : Measurable p) (he : μ.map p = ν)
    {f : Y → ℝ} (hf : Measurable f) :
    (∫ x, f (p x) ∂μ) = ∫ y, f y ∂ν := by
  rw [← he, integral_map hp.aemeasurable hf.aestronglyMeasurable]

private def kernelProduct_M {X : Type} [MeasurableSpace X]
    (P : Measure (Four X)) (μ : Measure X) : Prop :=
  P.map Four.x = μ ∧ P.map Four.y = μ ∧ P.map Four.u = μ ∧ P.map Four.v = μ

private lemma kernelProduct_marginals {X : Type} [MeasurableSpace X]
    {P : Measure (Four X)} {μ : Measure X}
    (hx : P.map Four.x = μ) (hs : P.map Four.swap = P)
    (hf : P.map Four.flip = P) : kernelProduct_M P μ := by
  have hy : P.map Four.y = μ := by
    calc
      _ = (P.map Four.swap).map Four.x := by
        rw [Measure.map_map kernelProduct_mx kernelProduct_ms]
        rfl
      _ = _ := by rw [hs, hx]
  have hu : P.map Four.u = μ := by
    calc
      _ = (P.map Four.flip).map Four.x := by
        rw [Measure.map_map kernelProduct_mx kernelProduct_mf]
        rfl
      _ = _ := by rw [hf, hx]
  have hv : P.map Four.v = μ := by
    calc
      _ = (P.map Four.flip).map Four.y := by
        rw [Measure.map_map kernelProduct_my kernelProduct_mf]
        rfl
      _ = _ := by rw [hf, hy]
  exact ⟨hx, hy, hu, hv⟩

private lemma kernelProduct_int_add {X : Type} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x + g x) μ :=
  hf.add hg

private lemma kernelProduct_int_sub {X : Type} [MeasurableSpace X]
    {μ : Measure X} {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    Integrable (fun x => f x - g x) μ :=
  hf.sub hg

private lemma kernelProduct_center {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : kernelProduct_B f) (a : ℝ)
    (ha : (∫ x, f x ∂μ) = a) :
    (∫ x, f x ^ 2 ∂μ) = a ^ 2 + ∫ x, (f x - a) ^ 2 ∂μ := by
  have h₁ := (hf.sub (kernelProduct_B.const a)).sq.int μ
  have h₂ := ((kernelProduct_B.const (2 * a)).mul hf).int μ
  calc
    _ = ∫ x, ((f x - a) ^ 2 + 2 * a * f x - a ^ 2) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by ring
    _ = _ := by
      rw [integral_sub (kernelProduct_int_add h₁ h₂) (integrable_const (a ^ 2)),
        integral_add h₁ h₂, integral_const_mul, ha]
      simp
      <;> ring

private lemma kernelProduct_rows {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X × Y → ℝ} (hf : kernelProduct_B f)
    {a : X → ℝ} (ha : kernelProduct_B a)
    (he : ∀ x, (∫ y, f (x, y) ∂ν) = a x) :
    (∫ x, ∫ y, f (x, y) ^ 2 ∂ν ∂μ) =
      (∫ x, a x ^ 2 ∂μ) +
      ∫ x, ∫ y, (f (x, y) - a x) ^ 2 ∂ν ∂μ := by
  have hr : kernelProduct_B (fun p : X × Y => (f p - a p.1) ^ 2) :=
    (hf.sub (ha.comp measurable_fst)).sq
  rw [← integral_add (ha.sq.int μ) ((hr.avg ν).int μ)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x =>
    kernelProduct_center ν (hf.left x) (a x) (he x)

private lemma kernelProduct_anova {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X × Y → ℝ} (hf : kernelProduct_B f)
    {a : X → ℝ} {b : Y → ℝ}
    (ha : kernelProduct_B a) (hb : kernelProduct_B b)
    (he : ∀ x, (∫ y, f (x, y) ∂ν) = a x)
    (he' : ∀ y, (∫ x, f (x, y) ∂μ) = b y)
    (hz : (∫ x, a x ∂μ) = 0) :
    (∫ x, ∫ y, f (x, y) ^ 2 ∂ν ∂μ) =
      (∫ x, a x ^ 2 ∂μ) + (∫ y, b y ^ 2 ∂ν) +
      ∫ x, ∫ y, (f (x, y) - a x - b y) ^ 2 ∂ν ∂μ := by
  let g : X × Y → ℝ := fun p => f p - a p.1
  have hg : kernelProduct_B g := hf.sub (ha.comp measurable_fst)
  have hgs : kernelProduct_B (fun p : Y × X => g (p.2, p.1)) :=
    hg.comp measurable_swap
  have he'' : ∀ y, (∫ x, g (x, y) ∂μ) = b y := by
    intro y
    change (∫ x, f (x, y) - a x ∂μ) = b y
    rw [integral_sub ((hf.right y).int μ) (ha.int μ), he', hz, sub_zero]
  have hr : kernelProduct_B (fun p : X × Y => (g p - b p.2) ^ 2) :=
    (hg.sub (hb.comp measurable_snd)).sq
  rw [kernelProduct_rows μ ν hf ha he]
  change (∫ x, a x ^ 2 ∂μ) + (∫ x, ∫ y, g (x, y) ^ 2 ∂ν ∂μ) =
    (∫ x, a x ^ 2 ∂μ) + (∫ y, b y ^ 2 ∂ν) +
      ∫ x, ∫ y, (g (x, y) - b y) ^ 2 ∂ν ∂μ
  rw [kernelProduct_comm μ ν hg.sq,
    kernelProduct_rows ν μ hgs hb he'', kernelProduct_comm μ ν hr, add_assoc]

private def kernelProduct_D {X : Type} (f : X → ℝ) (z : Four X) : ℝ :=
  f z.x - f z.y

private def kernelProduct_H {X : Type} (f : X → ℝ) (z : Four X) : ℝ :=
  f z.x + f z.y - f z.u - f z.v

private lemma kernelProduct_B.D {X : Type} [MeasurableSpace X]
    {f : X → ℝ} (hf : kernelProduct_B f) :
    kernelProduct_B (kernelProduct_D f) :=
  (hf.comp kernelProduct_mx).sub (hf.comp kernelProduct_my)

private lemma kernelProduct_B.H {X : Type} [MeasurableSpace X]
    {f : X → ℝ} (hf : kernelProduct_B f) :
    kernelProduct_B (kernelProduct_H f) :=
  (((hf.comp kernelProduct_mx).add (hf.comp kernelProduct_my)).sub
    (hf.comp kernelProduct_mu)).sub (hf.comp kernelProduct_mv)

private lemma kernelProduct_H_zero {X : Type} [MeasurableSpace X]
    {P : Measure (Four X)} {μ : Measure X} [IsProbabilityMeasure P]
    (hP : kernelProduct_M P μ) {f : X → ℝ} (hf : kernelProduct_B f) :
    (∫ z, kernelProduct_H f z ∂P) = 0 := by
  have hx := (hf.comp kernelProduct_mx).int P
  have hy := (hf.comp kernelProduct_my).int P
  have hu := (hf.comp kernelProduct_mu).int P
  have hv := (hf.comp kernelProduct_mv).int P
  unfold kernelProduct_H
  rw [integral_sub (kernelProduct_int_sub (kernelProduct_int_add hx hy) hu) hv,
    integral_sub (kernelProduct_int_add hx hy) hu,
    integral_add hx hy, kernelProduct_eval kernelProduct_mx hP.1 hf.1,
    kernelProduct_eval kernelProduct_my hP.2.1 hf.1,
    kernelProduct_eval kernelProduct_mu hP.2.2.1 hf.1,
    kernelProduct_eval kernelProduct_mv hP.2.2.2 hf.1]
  ring

private def kernelProduct_zip {X Y : Type} (p : Four X × Four Y) : Four (X × Y) :=
  ((p.1.x, p.2.x), (p.1.y, p.2.y), (p.1.u, p.2.u), (p.1.v, p.2.v))

private lemma kernelProduct_zip_meas {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y] :
    Measurable (@kernelProduct_zip X Y) := by
  unfold kernelProduct_zip Four.x Four.y Four.u Four.v
  fun_prop

private def kernelProduct_D₂ {X Y : Type} (f : X × Y → ℝ)
    (p : Four X × Four Y) : ℝ :=
  kernelProduct_D f (kernelProduct_zip p)

private def kernelProduct_H₂ {X Y : Type} (f : X × Y → ℝ)
    (p : Four X × Four Y) : ℝ :=
  kernelProduct_H f (kernelProduct_zip p)

private lemma kernelProduct_B.D₂ {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    {f : X × Y → ℝ} (hf : kernelProduct_B f) :
    kernelProduct_B (kernelProduct_D₂ f) :=
  hf.D.comp kernelProduct_zip_meas

private lemma kernelProduct_B.H₂ {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    {f : X × Y → ℝ} (hf : kernelProduct_B f) :
    kernelProduct_B (kernelProduct_H₂ f) :=
  hf.H.comp kernelProduct_zip_meas

private def kernelProduct_row {X Y : Type} [MeasurableSpace Y]
    (ν : Measure Y) (f : X × Y → ℝ) (x : X) : ℝ :=
  ∫ y, f (x, y) ∂ν

private def kernelProduct_col {X Y : Type} [MeasurableSpace X]
    (μ : Measure X) (f : X × Y → ℝ) (y : Y) : ℝ :=
  ∫ x, f (x, y) ∂μ

private lemma kernelProduct_H₂_row {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    {Q : Measure (Four Y)} {ν : Measure Y} [IsProbabilityMeasure Q]
    (hQ : kernelProduct_M Q ν) {f : X × Y → ℝ} (hf : kernelProduct_B f)
    (z : Four X) :
    (∫ w, kernelProduct_H₂ f (z, w) ∂Q) =
      kernelProduct_H (kernelProduct_row ν f) z := by
  have hx := ((hf.left z.x).comp kernelProduct_mx).int Q
  have hy := ((hf.left z.y).comp kernelProduct_my).int Q
  have hu := ((hf.left z.u).comp kernelProduct_mu).int Q
  have hv := ((hf.left z.v).comp kernelProduct_mv).int Q
  change (∫ w, f (z.x, w.x) + f (z.y, w.y) - f (z.u, w.u) -
    f (z.v, w.v) ∂Q) = _
  rw [integral_sub (kernelProduct_int_sub (kernelProduct_int_add hx hy) hu) hv,
    integral_sub (kernelProduct_int_add hx hy) hu,
    integral_add hx hy,
    kernelProduct_eval kernelProduct_mx hQ.1 (hf.left z.x).1,
    kernelProduct_eval kernelProduct_my hQ.2.1 (hf.left z.y).1,
    kernelProduct_eval kernelProduct_mu hQ.2.2.1 (hf.left z.u).1,
    kernelProduct_eval kernelProduct_mv hQ.2.2.2 (hf.left z.v).1] <;> rfl

private lemma kernelProduct_H₂_col {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (Four X)} {μ : Measure X} [IsProbabilityMeasure P]
    (hP : kernelProduct_M P μ) {f : X × Y → ℝ} (hf : kernelProduct_B f)
    (w : Four Y) :
    (∫ z, kernelProduct_H₂ f (z, w) ∂P) =
      kernelProduct_H (kernelProduct_col μ f) w := by
  have hx := ((hf.right w.x).comp kernelProduct_mx).int P
  have hy := ((hf.right w.y).comp kernelProduct_my).int P
  have hu := ((hf.right w.u).comp kernelProduct_mu).int P
  have hv := ((hf.right w.v).comp kernelProduct_mv).int P
  change (∫ z, f (z.x, w.x) + f (z.y, w.y) - f (z.u, w.u) -
    f (z.v, w.v) ∂P) = _
  rw [integral_sub (kernelProduct_int_sub (kernelProduct_int_add hx hy) hu) hv,
    integral_sub (kernelProduct_int_add hx hy) hu,
    integral_add hx hy,
    kernelProduct_eval kernelProduct_mx hP.1 (hf.right w.x).1,
    kernelProduct_eval kernelProduct_my hP.2.1 (hf.right w.y).1,
    kernelProduct_eval kernelProduct_mu hP.2.2.1 (hf.right w.u).1,
    kernelProduct_eval kernelProduct_mv hP.2.2.2 (hf.right w.v).1] <;> rfl

private lemma kernelProduct_H₂_split {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (Four X)} {μ : Measure X}
    {Q : Measure (Four Y)} {ν : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure ν]
    (hP : kernelProduct_M P μ) (hQ : kernelProduct_M Q ν)
    {f : X × Y → ℝ} (hf : kernelProduct_B f) :
    (∫ z, ∫ w, kernelProduct_H₂ f (z, w) ^ 2 ∂Q ∂P) =
      (∫ z, kernelProduct_H (kernelProduct_row ν f) z ^ 2 ∂P) +
      (∫ w, kernelProduct_H (kernelProduct_col μ f) w ^ 2 ∂Q) +
      ∫ z, ∫ w, (kernelProduct_H₂ f (z, w) -
        kernelProduct_H (kernelProduct_row ν f) z -
        kernelProduct_H (kernelProduct_col μ f) w) ^ 2 ∂Q ∂P := by
  have ha : kernelProduct_B (kernelProduct_row ν f) := hf.avg ν
  have hb : kernelProduct_B (kernelProduct_col μ f) := hf.avgLeft μ
  exact kernelProduct_anova P Q hf.H₂ ha.H hb.H
    (kernelProduct_H₂_row hQ hf) (kernelProduct_H₂_col hP hf)
    (kernelProduct_H_zero hP ha)

private lemma kernelProduct_cov {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) {f : ℝ → ℝ} (hf : kernelProduct_B f) :
    (∫ x, f x ∂unitProb) ^ 2 ≤ ∫ z, f z.x * f z.y ∂Q := by
  letI := hQ.prob
  let a := ∫ x, f x ∂unitProb
  have hM := kernelProduct_marginals hQ.fst hQ.swap hQ.flip
  have hx := hf.comp kernelProduct_mx
  have hy := hf.comp kernelProduct_my
  have h₁ := (hx.mul hy).int Q
  have h₂ := ((kernelProduct_B.const a).mul (hx.add hy)).int Q
  have hpos := hQ.pos_y (fun x => f x - a) (hf.sub (kernelProduct_B.const a))
  have he :
      (∫ z, (f z.x - a) * (f z.y - a) ∂Q) =
        (∫ z, f z.x * f z.y ∂Q) - a ^ 2 := by
    calc
      _ = ∫ z, (f z.x * f z.y - a * (f z.x + f z.y) + a ^ 2) ∂Q := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => by ring
      _ = _ := by
        rw [integral_add (kernelProduct_int_sub h₁ h₂) (integrable_const (a ^ 2)),
          integral_sub h₁ h₂, integral_const_mul,
          integral_add (hx.int Q) (hy.int Q),
          kernelProduct_eval kernelProduct_mx hM.1 hf.1,
          kernelProduct_eval kernelProduct_my hM.2.1 hf.1]
        simp [a]
        <;> ring
  change 0 ≤ (∫ z, (f z.x - a) * (f z.y - a) ∂Q) at hpos
  rw [he] at hpos
  exact sub_nonneg.mp hpos

private lemma kernelProduct_D_pair {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) {f g : ℝ → ℝ}
    (hf : kernelProduct_B f) (hg : kernelProduct_B g) :
    ((∫ x, f x ∂unitProb) - (∫ x, g x ∂unitProb)) ^ 2 +
      κ / 2 * ((∫ x, (f x - ∫ t, f t ∂unitProb) ^ 2 ∂unitProb) +
        (∫ x, (g x - ∫ t, g t ∂unitProb) ^ 2 ∂unitProb)) ≤
      ∫ z, (f z.x - g z.y) ^ 2 ∂Q := by
  letI := hQ.prob
  letI := kernelProduct_unit_prob hQ
  have hcov := kernelProduct_cov hQ (hf.sub hg)
  rw [integral_sub (hf.int unitProb) (hg.int unitProb)] at hcov
  have h₁ := hQ.gap_const f hf
  have h₂ := hQ.gap_const g hg
  have hfg : kernelProduct_B (fun z : Four ℝ => (f z.x - g z.y) ^ 2) :=
    ((hf.comp kernelProduct_mx).sub (hg.comp kernelProduct_my)).sq
  have hgf : kernelProduct_B (fun z : Four ℝ => (f z.y - g z.x) ^ 2) :=
    ((hf.comp kernelProduct_my).sub (hg.comp kernelProduct_mx)).sq
  have hcross : kernelProduct_B
      (fun z : Four ℝ => (f z.x - g z.x) * (f z.y - g z.y)) :=
    ((hf.sub hg).comp kernelProduct_mx).mul ((hf.sub hg).comp kernelProduct_my)
  have hswap : (∫ z, (f z.y - g z.x) ^ 2 ∂Q) =
      ∫ z, (f z.x - g z.y) ^ 2 ∂Q :=
    kernelProduct_eval kernelProduct_ms hQ.swap hfg.1
  have he :
      (∫ z, (f z.x - g z.y) ^ 2 ∂Q) + (∫ z, (f z.y - g z.x) ^ 2 ∂Q) =
        (∫ z, (f z.x - f z.y) ^ 2 ∂Q) +
        (∫ z, (g z.x - g z.y) ^ 2 ∂Q) +
        2 * (∫ z, (f z.x - g z.x) * (f z.y - g z.y) ∂Q) := by
    have hi := hf.D.sq.int Q
    have hj := hg.D.sq.int Q
    have hk := ((kernelProduct_B.const 2).mul hcross).int Q
    unfold kernelProduct_D at hi hj
    rw [← integral_add (hfg.int Q) (hgf.int Q),
      ← integral_const_mul, ← integral_add hi hj,
      ← integral_add (kernelProduct_int_add hi hj) hk]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by ring
  rw [hswap] at he
  linarith

private def kernelProduct_constGap {X : Type} [MeasurableSpace X]
    (κ : ℝ) (μ : Measure X) (P : Measure (Four X)) : Prop :=
  ∀ f : X → ℝ, kernelProduct_B f →
    κ * ∫ x, (f x - ∫ y, f y ∂μ) ^ 2 ∂μ ≤
      ∫ z, kernelProduct_D f z ^ 2 ∂P

private lemma kernelProduct_const_step {X : Type} [MeasurableSpace X]
    {κ : ℝ} {Q : Measure (Four ℝ)} (hQ : LineLaw κ Q)
    {P : Measure (Four X)} {μ : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    (hP : kernelProduct_M P μ) (hD : kernelProduct_constGap κ μ P)
    {f : X × ℝ → ℝ} (hf : kernelProduct_B f) :
    κ * (∫ x, ∫ t, (f (x, t) - ∫ y, ∫ s, f (y, s) ∂unitProb ∂μ) ^ 2
      ∂unitProb ∂μ) ≤
      ∫ z, ∫ w, kernelProduct_D₂ f (z, w) ^ 2 ∂Q ∂P := by
  letI := hQ.prob
  letI := kernelProduct_unit_prob hQ
  let a := kernelProduct_row unitProb f
  let c := ∫ x, a x ∂μ
  let v : X → ℝ := fun x => ∫ t, (f (x, t) - a x) ^ 2 ∂unitProb
  have ha : kernelProduct_B a := hf.avg unitProb
  have hv : kernelProduct_B v :=
    (hf.sub (ha.comp measurable_fst)).sq.avg unitProb
  have hA := hD a ha
  have hpoint : ∀ z : Four X,
      kernelProduct_D a z ^ 2 + κ / 2 * (v z.x + v z.y) ≤
        ∫ w, kernelProduct_D₂ f (z, w) ^ 2 ∂Q := by
    intro z
    exact kernelProduct_D_pair hQ (hf.left z.x) (hf.left z.y)
  have hvx := hv.comp kernelProduct_mx
  have hvy := hv.comp kernelProduct_my
  have hterm := (kernelProduct_B.const (κ / 2)).mul (hvx.add hvy)
  have hbound := integral_mono
    ((ha.D.sq.add hterm).int P) ((hf.D₂.sq.avg Q).int P) hpoint
  rw [integral_add (ha.D.sq.int P) (hterm.int P), integral_const_mul,
    integral_add (hvx.int P) (hvy.int P),
    kernelProduct_eval kernelProduct_mx hP.1 hv.1,
    kernelProduct_eval kernelProduct_my hP.2.1 hv.1] at hbound
  have he :
      (∫ x, ∫ t, (f (x, t) - c) ^ 2 ∂unitProb ∂μ) =
        (∫ x, (a x - c) ^ 2 ∂μ) + ∫ x, v x ∂μ := by
    have hfc := hf.sub (kernelProduct_B.const c)
    have hac := ha.sub (kernelProduct_B.const c)
    have hmean : ∀ x, (∫ t, f (x, t) - c ∂unitProb) = a x - c := by
      intro x
      rw [integral_sub ((hf.left x).int unitProb) (integrable_const _)]
      simp [a, kernelProduct_row]
    rw [kernelProduct_rows μ unitProb hfc hac hmean]
    congr 1
    apply integral_congr_ae
    filter_upwards with x
    unfold v
    apply integral_congr_ae
    filter_upwards with t
    ring
  change κ * (∫ x, ∫ t, (f (x, t) - c) ^ 2 ∂unitProb ∂μ) ≤ _
  rw [he]
  change κ * (∫ x, (a x - c) ^ 2 ∂μ) ≤ _ at hA
  linarith

private def kernelProduct_mix {X Y : Type} (f : X × Y → ℝ)
    (p : Four X × Four Y) : ℝ :=
  (f (p.1.x, p.2.x) - f (p.1.y, p.2.x)) -
    (f (p.1.x, p.2.y) - f (p.1.y, p.2.y))

private lemma kernelProduct_B.mix {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    {f : X × Y → ℝ} (hf : kernelProduct_B f) :
    kernelProduct_B (kernelProduct_mix f) := by
  have hx : Measurable (fun p : Four X × Four Y => (p.1.x, p.2.x)) :=
    (kernelProduct_mx.comp measurable_fst).prodMk (kernelProduct_mx.comp measurable_snd)
  have hy : Measurable (fun p : Four X × Four Y => (p.1.y, p.2.x)) :=
    (kernelProduct_my.comp measurable_fst).prodMk (kernelProduct_mx.comp measurable_snd)
  have hu : Measurable (fun p : Four X × Four Y => (p.1.x, p.2.y)) :=
    (kernelProduct_mx.comp measurable_fst).prodMk (kernelProduct_my.comp measurable_snd)
  have hv : Measurable (fun p : Four X × Four Y => (p.1.y, p.2.y)) :=
    (kernelProduct_my.comp measurable_fst).prodMk (kernelProduct_my.comp measurable_snd)
  exact ((hf.comp hx).sub (hf.comp hy)).sub ((hf.comp hu).sub (hf.comp hv))

private lemma kernelProduct_swap_bound {X : Type} [MeasurableSpace X]
    {P : Measure (Four X)} [IsProbabilityMeasure P]
    (hs : P.map Four.swap = P) {f : Four X → ℝ} (hf : kernelProduct_B f) :
    (∫ z, (f z - f z.swap) ^ 2 ∂P) ≤ 4 * ∫ z, f z ^ 2 ∂P := by
  have hg := hf.comp kernelProduct_ms
  have hh := (kernelProduct_B.const 2).mul (hf.sq.add hg.sq)
  have he : (∫ z, f z.swap ^ 2 ∂P) = ∫ z, f z ^ 2 ∂P :=
    kernelProduct_eval kernelProduct_ms hs hf.sq.1
  calc
    _ ≤ ∫ z, 2 * (f z ^ 2 + f z.swap ^ 2) ∂P := by
      apply integral_mono ((hf.sub hg).sq.int P) (hh.int P)
      intro z
      nlinarith [sq_nonneg (f z + f z.swap)]
    _ = _ := by
      rw [integral_const_mul, integral_add (hf.sq.int P) (hg.sq.int P), he]
      ring

private lemma kernelProduct_mix_upper {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure (Four X)} {μ : Measure X}
    {Q : Measure (Four Y)} {ν : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure ν]
    (hs : Q.map Four.swap = Q)
    {f : X × Y → ℝ} (hf : kernelProduct_B f) :
    (∫ z, ∫ w, kernelProduct_mix f (z, w) ^ 2 ∂Q ∂P) ≤
      4 * ∫ z, ∫ w, (kernelProduct_H₂ f (z, w) -
        kernelProduct_H (kernelProduct_row ν f) z -
        kernelProduct_H (kernelProduct_col μ f) w) ^ 2 ∂Q ∂P := by
  let a := kernelProduct_row ν f
  let b := kernelProduct_col μ f
  let R : Four X × Four Y → ℝ := fun p =>
    kernelProduct_H₂ f p - kernelProduct_H a p.1 - kernelProduct_H b p.2
  have ha : kernelProduct_B a := hf.avg ν
  have hb : kernelProduct_B b := hf.avgLeft μ
  have hR : kernelProduct_B R :=
    (hf.H₂.sub (ha.H.comp measurable_fst)).sub (hb.H.comp measurable_snd)
  have he : ∀ (z : Four X) (w : Four Y),
      kernelProduct_mix f (z, w) = R (z, w) - R (z, w.swap) := by
    intro z w
    unfold R kernelProduct_mix kernelProduct_H₂ kernelProduct_H kernelProduct_zip
      Four.swap Four.x Four.y Four.u Four.v
    ring
  change _ ≤ 4 * ∫ z, ∫ w, R (z, w) ^ 2 ∂Q ∂P
  rw [← integral_const_mul]
  apply integral_mono ((hf.mix.sq.avg Q).int P)
    (((kernelProduct_B.const 4).mul (hR.sq.avg Q)).int P)
  intro z
  simp only [he]
  exact kernelProduct_swap_bound hs (hR.left z)

private def kernelProduct_res {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (f : X × Y → ℝ) (p : X × Y) : ℝ :=
  f p - kernelProduct_row ν f p.1 - kernelProduct_col μ f p.2 +
    ∫ x, kernelProduct_row ν f x ∂μ

private lemma kernelProduct_B.res {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    {f : X × Y → ℝ} (hf : kernelProduct_B f)
    (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    kernelProduct_B (kernelProduct_res μ ν f) := by
  have ha : kernelProduct_B (kernelProduct_row ν f) := hf.avg ν
  have hb : kernelProduct_B (kernelProduct_col μ f) := hf.avgLeft μ
  exact ((hf.sub (ha.comp measurable_fst)).sub (hb.comp measurable_snd)).add
    (kernelProduct_B.const _)

private lemma kernelProduct_mix_lower {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    {κ : ℝ} (hκ : 0 < κ)
    {P : Measure (Four X)} {μ : Measure X}
    {Q : Measure (Four Y)} {ν : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure ν]
    (hP : kernelProduct_constGap κ μ P)
    (hQ : kernelProduct_constGap κ ν Q)
    {f : X × Y → ℝ} (hf : kernelProduct_B f) :
    κ ^ 2 * (∫ x, ∫ y, kernelProduct_res μ ν f (x, y) ^ 2 ∂ν ∂μ) ≤
      ∫ z, ∫ w, kernelProduct_mix f (z, w) ^ 2 ∂Q ∂P := by
  let a := kernelProduct_row ν f
  let b := kernelProduct_col μ f
  let c := ∫ x, a x ∂μ
  let g : X × Y → ℝ := fun p => f p - a p.1
  let L : Four X × Y → ℝ := fun p => g (p.1.x, p.2) - g (p.1.y, p.2)
  have ha : kernelProduct_B a := hf.avg ν
  have hg : kernelProduct_B g := hf.sub (ha.comp measurable_fst)
  have hL : kernelProduct_B L :=
    (hg.comp ((kernelProduct_mx.comp measurable_fst).prodMk measurable_snd)).sub
      (hg.comp ((kernelProduct_my.comp measurable_fst).prodMk measurable_snd))
  have hr := hf.res μ ν
  have h₁ : ∀ z : Four X,
      κ * (∫ y, L (z, y) ^ 2 ∂ν) ≤ ∫ w, kernelProduct_mix f (z, w) ^ 2 ∂Q := by
    intro z
    let k : Y → ℝ := fun y => f (z.x, y) - f (z.y, y)
    have hk : kernelProduct_B k := (hf.left z.x).sub (hf.left z.y)
    have he : (∫ y, k y ∂ν) = a z.x - a z.y := by
      unfold k
      rw [integral_sub ((hf.left z.x).int ν) ((hf.left z.y).int ν)]
      rfl
    have h := hQ k hk
    rw [he] at h
    have he' : (fun y => L (z, y) ^ 2) =
        (fun y => (k y - (a z.x - a z.y)) ^ 2) := by
      funext y
      unfold L g k
      ring
    rw [he']
    exact h
  have h₂ : ∀ y : Y,
      κ * (∫ x, kernelProduct_res μ ν f (x, y) ^ 2 ∂μ) ≤
        ∫ z, L (z, y) ^ 2 ∂P := by
    intro y
    have he : (∫ x, g (x, y) ∂μ) = b y - c := by
      change (∫ x, f (x, y) - a x ∂μ) = _
      rw [integral_sub ((hf.right y).int μ) (ha.int μ)]
      rfl
    have h := hP (fun x => g (x, y)) (hg.right y)
    rw [he] at h
    have he' : (fun x => kernelProduct_res μ ν f (x, y) ^ 2) =
        (fun x => (g (x, y) - (b y - c)) ^ 2) := by
      funext x
      change (f (x, y) - a x - b y + c) ^ 2 =
        (f (x, y) - a x - (b y - c)) ^ 2
      ring
    rw [he']
    exact h
  have hi := integral_mono
    (((kernelProduct_B.const κ).mul (hL.sq.avg ν)).int P)
    ((hf.mix.sq.avg Q).int P) h₁
  have hj := integral_mono
    (((kernelProduct_B.const κ).mul (hr.sq.avgLeft μ)).int ν)
    ((hL.sq.avgLeft P).int ν) h₂
  rw [integral_const_mul, kernelProduct_comm P ν hL.sq] at hi
  rw [integral_const_mul] at hj
  rw [kernelProduct_comm μ ν hr.sq, sq, mul_assoc]
  exact (mul_le_mul_of_nonneg_left hj hκ.le).trans hi

private lemma kernelProduct_H_lower {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    {κ : ℝ} (hκ : 0 < κ)
    {P : Measure (Four X)} {μ : Measure X}
    {Q : Measure (Four Y)} {ν : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure ν]
    (hP : kernelProduct_M P μ) (hQ : kernelProduct_M Q ν)
    (hs : Q.map Four.swap = Q)
    (hDP : kernelProduct_constGap κ μ P)
    (hDQ : kernelProduct_constGap κ ν Q)
    {f : X × Y → ℝ} (hf : kernelProduct_B f) :
    (∫ z, kernelProduct_H (kernelProduct_row ν f) z ^ 2 ∂P) +
      (∫ w, kernelProduct_H (kernelProduct_col μ f) w ^ 2 ∂Q) +
      κ ^ 2 / 4 * (∫ x, ∫ y, kernelProduct_res μ ν f (x, y) ^ 2 ∂ν ∂μ) ≤
      ∫ z, ∫ w, kernelProduct_H₂ f (z, w) ^ 2 ∂Q ∂P := by
  have hl := kernelProduct_mix_lower hκ hDP hDQ hf
  have hu := kernelProduct_mix_upper (P := P) (μ := μ) (ν := ν) hs hf
  rw [kernelProduct_H₂_split hP hQ hf]
  linarith

private lemma kernelProduct_error_split {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : X × Y → ℝ} (hf : kernelProduct_B f)
    {l : X → ℝ} {k : Y → ℝ}
    (hl : kernelProduct_B l) (hk : kernelProduct_B k)
    (hl₀ : (∫ x, l x ∂μ) = 0) (hk₀ : (∫ y, k y ∂ν) = 0) :
    (∫ x, ∫ y, (f (x, y) - (∫ t, kernelProduct_row ν f t ∂μ) -
      (k y + l x)) ^ 2 ∂ν ∂μ) =
      (∫ x, (kernelProduct_row ν f x - (∫ t, kernelProduct_row ν f t ∂μ) -
        l x) ^ 2 ∂μ) +
      (∫ y, (kernelProduct_col μ f y - (∫ t, kernelProduct_col μ f t ∂ν) -
        k y) ^ 2 ∂ν) +
      ∫ x, ∫ y, kernelProduct_res μ ν f (x, y) ^ 2 ∂ν ∂μ := by
  let a := kernelProduct_row ν f
  let b := kernelProduct_col μ f
  let c := ∫ x, a x ∂μ
  have ha : kernelProduct_B a := hf.avg ν
  have hb : kernelProduct_B b := hf.avgLeft μ
  have hc : (∫ y, b y ∂ν) = c := (kernelProduct_comm μ ν hf).symm
  let F : X × Y → ℝ := fun p => f p - c - (k p.2 + l p.1)
  let A : X → ℝ := fun x => a x - c - l x
  let B : Y → ℝ := fun y => b y - c - k y
  have hF : kernelProduct_B F :=
    (hf.sub (kernelProduct_B.const c)).sub
      ((hk.comp measurable_snd).add (hl.comp measurable_fst))
  have hA : kernelProduct_B A := (ha.sub (kernelProduct_B.const c)).sub hl
  have hB : kernelProduct_B B := (hb.sub (kernelProduct_B.const c)).sub hk
  have hrow : ∀ x, (∫ y, F (x, y) ∂ν) = A x := by
    intro x
    change (∫ y, f (x, y) - c - (k y + l x) ∂ν) = a x - c - l x
    rw [integral_sub (kernelProduct_int_sub ((hf.left x).int ν) (integrable_const c))
      (kernelProduct_int_add (hk.int ν) (integrable_const (l x))),
      integral_sub ((hf.left x).int ν) (integrable_const c),
      integral_add (hk.int ν) (integrable_const (l x)), hk₀]
    simp [a, kernelProduct_row]
  have hcol : ∀ y, (∫ x, F (x, y) ∂μ) = B y := by
    intro y
    change (∫ x, f (x, y) - c - (k y + l x) ∂μ) = b y - c - k y
    rw [integral_sub (kernelProduct_int_sub ((hf.right y).int μ) (integrable_const c))
      (kernelProduct_int_add (integrable_const (k y)) (hl.int μ)),
      integral_sub ((hf.right y).int μ) (integrable_const c),
      integral_add (integrable_const (k y)) (hl.int μ), hl₀]
    simp [b, kernelProduct_col]
  have hzero : (∫ x, A x ∂μ) = 0 := by
    change (∫ x, a x - c - l x ∂μ) = 0
    rw [integral_sub (kernelProduct_int_sub (ha.int μ) (integrable_const c)) (hl.int μ),
      integral_sub (ha.int μ) (integrable_const c), hl₀]
    simp [c]
  change (∫ x, ∫ y, F (x, y) ^ 2 ∂ν ∂μ) =
    (∫ x, A x ^ 2 ∂μ) +
    (∫ y, (b y - (∫ t, b t ∂ν) - k y) ^ 2 ∂ν) +
    ∫ x, ∫ y, kernelProduct_res μ ν f (x, y) ^ 2 ∂ν ∂μ
  rw [hc, kernelProduct_anova μ ν hF hA hB hrow hcol hzero]
  change (∫ x, A x ^ 2 ∂μ) + (∫ y, B y ^ 2 ∂ν) +
    (∫ x, ∫ y, (F (x, y) - A x - B y) ^ 2 ∂ν ∂μ) =
    (∫ x, A x ^ 2 ∂μ) + (∫ y, B y ^ 2 ∂ν) +
    ∫ x, ∫ y, kernelProduct_res μ ν f (x, y) ^ 2 ∂ν ∂μ
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  apply integral_congr_ae
  filter_upwards with y
  change (f (x, y) - c - (k y + l x) - (a x - c - l x) -
    (b y - c - k y)) ^ 2 = (f (x, y) - a x - b y + c) ^ 2
  ring

private lemma kernelProduct_affine_step {X Y : Type}
    [MeasurableSpace X] [MeasurableSpace Y]
    {κ δ : ℝ} (hκ : 0 < κ) (hδ : δ ≤ κ ^ 2 / 4)
    {P : Measure (Four X)} {μ : Measure X}
    {Q : Measure (Four Y)} {ν : Measure Y}
    [IsProbabilityMeasure P] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure Q] [IsProbabilityMeasure ν]
    (hP : kernelProduct_M P μ) (hQ : kernelProduct_M Q ν)
    (hs : Q.map Four.swap = Q)
    (hDP : kernelProduct_constGap κ μ P)
    (hDQ : kernelProduct_constGap κ ν Q)
    {f : X × Y → ℝ} (hf : kernelProduct_B f)
    {l : X → ℝ} {k : Y → ℝ}
    (hl : kernelProduct_B l) (hk : kernelProduct_B k)
    (hl₀ : (∫ x, l x ∂μ) = 0) (hk₀ : (∫ y, k y ∂ν) = 0)
    (ha : δ * (∫ x, (kernelProduct_row ν f x -
        (∫ t, kernelProduct_row ν f t ∂μ) - l x) ^ 2 ∂μ) ≤
      ∫ z, kernelProduct_H (kernelProduct_row ν f) z ^ 2 ∂P)
    (hb : δ * (∫ y, (kernelProduct_col μ f y -
        (∫ t, kernelProduct_col μ f t ∂ν) - k y) ^ 2 ∂ν) ≤
      ∫ w, kernelProduct_H (kernelProduct_col μ f) w ^ 2 ∂Q) :
    δ * (∫ x, ∫ y, (f (x, y) - (∫ t, kernelProduct_row ν f t ∂μ) -
      (k y + l x)) ^ 2 ∂ν ∂μ) ≤
      ∫ z, ∫ w, kernelProduct_H₂ f (z, w) ^ 2 ∂Q ∂P := by
  rw [kernelProduct_error_split μ ν hf hl hk hl₀ hk₀]
  have hn : 0 ≤ ∫ x, ∫ y, kernelProduct_res μ ν f (x, y) ^ 2 ∂ν ∂μ :=
    integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _
  have hc := mul_le_mul_of_nonneg_right hδ hn
  have hd := kernelProduct_H_lower hκ hP hQ hs hDP hDQ hf
  rw [mul_add, mul_add]
  exact (add_le_add (add_le_add ha hb) hc).trans hd

private def kernelProduct_cons {X : Type} {d : ℕ}
    (p : (Fin d → X) × X) : Fin (d + 1) → X :=
  fun i => Fin.cases (motive := fun _ => X) p.2 p.1 i

private lemma kernelProduct_cons_zero {X : Type} {d : ℕ}
    (p : (Fin d → X) × X) : kernelProduct_cons p 0 = p.2 := by
  simp [kernelProduct_cons]

private lemma kernelProduct_cons_succ {X : Type} {d : ℕ}
    (p : (Fin d → X) × X) (i : Fin d) : kernelProduct_cons p i.succ = p.1 i := by
  simp [kernelProduct_cons]

private lemma kernelProduct_cons_meas {X : Type} [MeasurableSpace X] (d : ℕ) :
    Measurable (@kernelProduct_cons X d) := by
  apply measurable_pi_lambda
  intro i
  cases i using Fin.cases with
  | zero =>
    simp only [kernelProduct_cons_zero]
    exact measurable_snd
  | succ i =>
    simp only [kernelProduct_cons_succ]
    exact (measurable_pi_apply i).comp measurable_fst

private lemma kernelProduct_pi_succ {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (d : ℕ) :
    ((Measure.pi fun _ : Fin d => μ).prod μ).map kernelProduct_cons =
      Measure.pi fun _ : Fin (d + 1) => μ := by
  symm
  apply Measure.pi_eq
  intro s hs
  have he : kernelProduct_cons ⁻¹' Set.pi Set.univ s =
      (Set.pi Set.univ (fun i : Fin d => s i.succ)) ×ˢ s 0 := by
    ext p
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      constructor
      · intro i
        simpa only [kernelProduct_cons_succ] using h i.succ
      · simpa only [kernelProduct_cons_zero] using h 0
    · rintro ⟨h, h₀⟩ i
      cases i using Fin.cases with
      | zero => simpa only [kernelProduct_cons_zero] using h₀
      | succ i => simpa only [kernelProduct_cons_succ] using h i
  rw [Measure.map_apply (kernelProduct_cons_meas d) (kernelProduct_rect_meas s hs),
    he, Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_succ, mul_comm]

private lemma kernelProduct_cube_int {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) {d : ℕ}
    {f : Vec (d + 1) → ℝ} (hf : kernelProduct_B f) :
    (∫ x, f x ∂cubeProb (d + 1)) =
      ∫ x, ∫ t, f (kernelProduct_cons (x, t)) ∂unitProb ∂cubeProb d := by
  letI := kernelProduct_unit_prob hQ
  have hg : kernelProduct_B (fun p : Vec d × ℝ => f (kernelProduct_cons p)) :=
    hf.comp (kernelProduct_cons_meas d)
  rw [← kernelProduct_cube_pi (d + 1), ← kernelProduct_cube_pi d,
    ← kernelProduct_pi_succ unitProb d,
    integral_map (kernelProduct_cons_meas d).aemeasurable hf.1.aestronglyMeasurable]
  exact integral_prod _ (hg.int _)

private def kernelProduct_join {d : ℕ}
    (p : Four (Vec d) × Four ℝ) : Four (Vec (d + 1)) :=
  (kernelProduct_cons (p.1.x, p.2.x), kernelProduct_cons (p.1.y, p.2.y),
    kernelProduct_cons (p.1.u, p.2.u), kernelProduct_cons (p.1.v, p.2.v))

private lemma kernelProduct_join_meas (d : ℕ) :
    Measurable (@kernelProduct_join d) := by
  have hm := @kernelProduct_cons_meas ℝ _ d
  unfold kernelProduct_join
  exact (hm.comp ((kernelProduct_mx.comp measurable_fst).prodMk
    (kernelProduct_mx.comp measurable_snd))).prodMk
    ((hm.comp ((kernelProduct_my.comp measurable_fst).prodMk
      (kernelProduct_my.comp measurable_snd))).prodMk
      ((hm.comp ((kernelProduct_mu.comp measurable_fst).prodMk
        (kernelProduct_mu.comp measurable_snd))).prodMk
        (hm.comp ((kernelProduct_mv.comp measurable_fst).prodMk
          (kernelProduct_mv.comp measurable_snd)))))

private lemma kernelProduct_pack_cons {d : ℕ} (w : Fin d → Four ℝ) (z : Four ℝ) :
    kernelProduct_pack (kernelProduct_cons (w, z)) =
      kernelProduct_join (kernelProduct_pack w, z) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  all_goals
    funext i
    cases i using Fin.cases <;>
      simp [kernelProduct_pack, kernelProduct_join, kernelProduct_cons,
        Four.x, Four.y, Four.u, Four.v]

private lemma kernelProduct_law_int {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) {d : ℕ}
    {f : Four (Vec (d + 1)) → ℝ} (hf : kernelProduct_B f) :
    (∫ z, f z ∂productLaw (d + 1) Q) =
      ∫ z, ∫ w, f (kernelProduct_join (z, w)) ∂Q ∂productLaw d Q := by
  letI := hQ.prob
  let R := Measure.pi fun _ : Fin d => Q
  let G : Four (Vec d) × Four ℝ → ℝ := fun p => f (kernelProduct_join p)
  have hG : kernelProduct_B G := hf.comp (kernelProduct_join_meas d)
  have hG' : kernelProduct_B
      (fun p : (Fin d → Four ℝ) × Four ℝ => G (kernelProduct_pack p.1, p.2)) :=
    hG.comp (((kernelProduct_pack_meas d).comp measurable_fst).prodMk measurable_snd)
  change (∫ z, f z ∂(Measure.pi fun _ : Fin (d + 1) => Q).map kernelProduct_pack) =
    ∫ z, ∫ w, G (z, w) ∂Q ∂R.map kernelProduct_pack
  rw [integral_map (kernelProduct_pack_meas (d + 1)).aemeasurable
    hf.1.aestronglyMeasurable, ← kernelProduct_pi_succ Q d,
    integral_map (kernelProduct_cons_meas d).aemeasurable
      (hf.comp (kernelProduct_pack_meas (d + 1))).1.aestronglyMeasurable,
    integral_map (kernelProduct_pack_meas d).aemeasurable
      (hG.avg Q).1.aestronglyMeasurable]
  calc
    _ = ∫ p, G (kernelProduct_pack p.1, p.2) ∂R.prod Q := by
      apply integral_congr_ae
      filter_upwards with p
      rcases p with ⟨w, z⟩
      rw [kernelProduct_pack_cons]
    _ = _ := integral_prod _ (hG'.int (R.prod Q))

private def kernelProduct_cut (x : ℝ) : ℝ :=
  (Ioo (-1 : ℝ) 1).indicator id x

private lemma kernelProduct_cut_B : kernelProduct_B kernelProduct_cut := by
  refine ⟨measurable_id.indicator measurableSet_Ioo, 1, fun x => ?_⟩
  by_cases hx : x ∈ Ioo (-1 : ℝ) 1
  · simpa [kernelProduct_cut, hx] using (abs_lt.mpr hx).le
  · simp [kernelProduct_cut, hx]

private lemma kernelProduct_unit_inside :
    ∀ᵐ x ∂unitProb, x ∈ Ioo (-1 : ℝ) 1 := by
  have h := ae_restrict_mem (μ := (volume : Measure ℝ))
    (measurableSet_Ioo (a := (-1 : ℝ)) (b := 1))
  rw [ae_iff] at h ⊢
  unfold unitProb
  rw [Measure.smul_apply, h, smul_zero]

private lemma kernelProduct_cut_ae :
    ∀ᵐ x ∂unitProb, kernelProduct_cut x = x := by
  filter_upwards [kernelProduct_unit_inside] with x hx
  simp [kernelProduct_cut, hx]

private lemma kernelProduct_cut_zero :
    (∫ x, kernelProduct_cut x ∂unitProb) = 0 := by
  have hz : (∫ x in Ioo (-1 : ℝ) 1, x) = 0 := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num),
      integral_id]
    norm_num
  calc
    _ = ∫ x, x ∂unitProb := integral_congr_ae kernelProduct_cut_ae
    _ = 0 := by
      unfold unitProb
      rw [integral_smul_measure, hz, smul_zero]

private lemma kernelProduct_inside {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) (d : ℕ) :
    ∀ᵐ x ∂cubeProb d, x ∈ openCube d := by
  letI := kernelProduct_unit_prob hQ
  rw [← kernelProduct_cube_pi]
  filter_upwards [kernelProduct_ae_pi d kernelProduct_unit_inside] with x hx i
  exact abs_lt.mpr (hx i)

private lemma kernelProduct_coord_B {d : ℕ} (i : Fin d) :
    kernelProduct_B (fun x : Vec d => kernelProduct_cut (x i)) :=
  kernelProduct_cut_B.comp (measurable_pi_apply i)

private lemma kernelProduct_coord_zero {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) (d : ℕ) (i : Fin d) :
    (∫ x, kernelProduct_cut (x i) ∂cubeProb d) = 0 := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    letI := kernelProduct_unit_prob hQ
    letI := kernelProduct_cube_prob hQ d
    rw [kernelProduct_cube_int hQ (kernelProduct_coord_B i)]
    cases i using Fin.cases with
    | zero =>
      simp only [kernelProduct_cons_zero, kernelProduct_cut_zero]
      simp
    | succ i =>
      simp only [kernelProduct_cons_succ]
      simpa using ih i

private lemma kernelProduct_B.sum {X ι : Type} [MeasurableSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i, kernelProduct_B (f i)) :
    kernelProduct_B (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (kernelProduct_B.const (X := X) 0)
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hf i).add ih

private lemma kernelProduct_sum_int {X ι : Type} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i, kernelProduct_B (f i)) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [integral_add ((hf i).int μ) ((kernelProduct_B.sum s f hf).int μ), ih]

private def kernelProduct_lin {d : ℕ} (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∑ i, 3 * (∫ y, kernelProduct_cut (y i) * f y ∂cubeProb d) * kernelProduct_cut (x i)

private def kernelProduct_line (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  3 * (∫ y, kernelProduct_cut y * f y ∂unitProb) * kernelProduct_cut x

private lemma kernelProduct_line_B (f : ℝ → ℝ) :
    kernelProduct_B (kernelProduct_line f) :=
  (kernelProduct_B.const _).mul kernelProduct_cut_B

private lemma kernelProduct_line_zero (f : ℝ → ℝ) :
    (∫ x, kernelProduct_line f x ∂unitProb) = 0 := by
  unfold kernelProduct_line
  rw [integral_const_mul, kernelProduct_cut_zero, mul_zero]

private lemma kernelProduct_lin_B {d : ℕ} (f : Vec d → ℝ) :
    kernelProduct_B (kernelProduct_lin f) := by
  unfold kernelProduct_lin
  apply kernelProduct_B.sum
  intro i
  exact (kernelProduct_B.const _).mul (kernelProduct_coord_B i)

private lemma kernelProduct_lin_zero {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) {d : ℕ} (f : Vec d → ℝ) :
    (∫ x, kernelProduct_lin f x ∂cubeProb d) = 0 := by
  letI := kernelProduct_cube_prob hQ d
  let F : Fin d → Vec d → ℝ := fun i x =>
    3 * (∫ y, kernelProduct_cut (y i) * f y ∂cubeProb d) * kernelProduct_cut (x i)
  have hF : ∀ i, kernelProduct_B (F i) :=
    fun i => (kernelProduct_B.const _).mul (kernelProduct_coord_B i)
  change (∫ x, ∑ i, F i x ∂cubeProb d) = 0
  rw [kernelProduct_sum_int (cubeProb d) Finset.univ F hF]
  apply Finset.sum_eq_zero
  intro i _
  unfold F
  rw [integral_const_mul, kernelProduct_coord_zero hQ, mul_zero]

private lemma kernelProduct_lin_cons {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) {d : ℕ}
    {f : Vec (d + 1) → ℝ} (hf : kernelProduct_B f)
    (x : Vec d) (t : ℝ) :
    kernelProduct_lin f (kernelProduct_cons (x, t)) =
      kernelProduct_line
        (kernelProduct_col (cubeProb d) (fun p : Vec d × ℝ => f (kernelProduct_cons p))) t +
      kernelProduct_lin
        (kernelProduct_row unitProb (fun p : Vec d × ℝ => f (kernelProduct_cons p))) x := by
  letI := kernelProduct_unit_prob hQ
  letI := kernelProduct_cube_prob hQ d
  let F : Vec d × ℝ → ℝ := fun p => f (kernelProduct_cons p)
  have hF : kernelProduct_B F := hf.comp (kernelProduct_cons_meas d)
  have he₀ :
      (∫ y, kernelProduct_cut (y 0) * f y ∂cubeProb (d + 1)) =
        ∫ s, kernelProduct_cut s * kernelProduct_col (cubeProb d) F s ∂unitProb := by
    rw [kernelProduct_cube_int hQ ((kernelProduct_coord_B 0).mul hf)]
    simp only [kernelProduct_cons_zero]
    have hg : kernelProduct_B (fun p : Vec d × ℝ => kernelProduct_cut p.2 * F p) :=
      (kernelProduct_cut_B.comp measurable_snd).mul hF
    change (∫ y, ∫ s, kernelProduct_cut s * F (y, s) ∂unitProb ∂cubeProb d) = _
    rw [kernelProduct_comm (cubeProb d) unitProb hg]
    apply integral_congr_ae
    filter_upwards with s
    rw [integral_const_mul]
    rfl
  have he₁ (i : Fin d) :
      (∫ y, kernelProduct_cut (y i.succ) * f y ∂cubeProb (d + 1)) =
        ∫ y, kernelProduct_cut (y i) * kernelProduct_row unitProb F y ∂cubeProb d := by
    rw [kernelProduct_cube_int hQ ((kernelProduct_coord_B i.succ).mul hf)]
    simp only [kernelProduct_cons_succ]
    apply integral_congr_ae
    filter_upwards with y
    rw [integral_const_mul]
    rfl
  unfold kernelProduct_lin kernelProduct_line
  rw [Fin.sum_univ_succ]
  simp only [kernelProduct_cons_zero, kernelProduct_cons_succ, he₀, he₁]
  rfl

private lemma kernelProduct_line_gap {κ δ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) (hδ : δ ≤ κ) {f : ℝ → ℝ} (hf : kernelProduct_B f) :
    δ * (∫ x, (f x - (∫ y, f y ∂unitProb) - kernelProduct_line f x) ^ 2 ∂unitProb) ≤
      ∫ z, kernelProduct_H f z ^ 2 ∂Q := by
  have he : (∫ y, kernelProduct_cut y * f y ∂unitProb) =
      ∫ y, y * f y ∂unitProb := by
    apply integral_congr_ae
    filter_upwards [kernelProduct_cut_ae] with y hy
    rw [hy]
  have he' :
      (∫ x, (f x - (∫ y, f y ∂unitProb) - kernelProduct_line f x) ^ 2 ∂unitProb) =
      ∫ x, (f x - (∫ y, f y ∂unitProb) -
        3 * (∫ y, y * f y ∂unitProb) * x) ^ 2 ∂unitProb := by
    apply integral_congr_ae
    filter_upwards [kernelProduct_cut_ae] with x hx
    unfold kernelProduct_line
    rw [he, hx]
  rw [he']
  exact (mul_le_mul_of_nonneg_right hδ
    (integral_nonneg fun x => sq_nonneg _)).trans (hQ.gap_affine f hf)

private def kernelProduct_affGap (δ : ℝ) (d : ℕ) (Q : Measure (Four ℝ)) : Prop :=
  ∀ f : Vec d → ℝ, kernelProduct_B f →
    δ * (∫ x, (f x - (∫ y, f y ∂cubeProb d) - kernelProduct_lin f x) ^ 2 ∂cubeProb d) ≤
      ∫ z, kernelProduct_H f z ^ 2 ∂productLaw d Q

private lemma kernelProduct_gaps {κ : ℝ} (hκ : 0 < κ)
    {Q : Measure (Four ℝ)} (hQ : LineLaw κ Q)
    {δ : ℝ} (hδ : δ ≤ κ) (hδ' : δ ≤ κ ^ 2 / 4) (d : ℕ) :
    kernelProduct_constGap κ (cubeProb d) (productLaw d Q) ∧
      kernelProduct_affGap δ d Q := by
  letI := hQ.prob
  letI := kernelProduct_unit_prob hQ
  have hMQ := kernelProduct_marginals hQ.fst hQ.swap hQ.flip
  have hDQ : kernelProduct_constGap κ unitProb Q :=
    fun f hf => hQ.gap_const f hf
  induction d with
  | zero =>
    letI := kernelProduct_cube_prob hQ 0
    letI := kernelProduct_prob hQ 0
    constructor
    · intro f _
      have he : f = fun _ => f 0 := funext fun x => congrArg f (Subsingleton.elim x 0)
      rw [he]
      simp [kernelProduct_D]
    · intro f _
      have he : f = fun _ => f 0 := funext fun x => congrArg f (Subsingleton.elim x 0)
      rw [he]
      simp [kernelProduct_H, kernelProduct_lin]
      <;> ring_nf
      <;> simp
  | succ d ih =>
    letI := kernelProduct_cube_prob hQ d
    letI := kernelProduct_prob hQ d
    have hMP := kernelProduct_marginals (kernelProduct_fst hQ d)
      (kernelProduct_swap hQ d) (kernelProduct_flip hQ d)
    constructor
    · intro f hf
      let F : Vec d × ℝ → ℝ := fun p => f (kernelProduct_cons p)
      have hF : kernelProduct_B F := hf.comp (kernelProduct_cons_meas d)
      have hs := kernelProduct_const_step hQ hMP ih.1 hF
      have hfun := (hf.sub
        (kernelProduct_B.const (∫ y, f y ∂cubeProb (d + 1)))).sq
      rw [kernelProduct_cube_int hQ hfun, kernelProduct_cube_int hQ hf,
        kernelProduct_law_int hQ hf.D.sq]
      exact hs
    · intro f hf
      let F : Vec d × ℝ → ℝ := fun p => f (kernelProduct_cons p)
      let a := kernelProduct_row unitProb F
      let b := kernelProduct_col (cubeProb d) F
      have hF : kernelProduct_B F := hf.comp (kernelProduct_cons_meas d)
      have ha : kernelProduct_B a := hF.avg unitProb
      have hb : kernelProduct_B b := hF.avgLeft (cubeProb d)
      have hs := kernelProduct_affine_step hκ hδ' hMP hMQ hQ.swap ih.1 hDQ hF
        (kernelProduct_lin_B a) (kernelProduct_line_B b)
        (kernelProduct_lin_zero hQ a) (kernelProduct_line_zero b)
        (ih.2 a ha) (kernelProduct_line_gap hQ hδ hb)
      have hfun := ((hf.sub
        (kernelProduct_B.const (∫ y, f y ∂cubeProb (d + 1)))).sub
        (kernelProduct_lin_B f)).sq
      rw [kernelProduct_cube_int hQ hfun, kernelProduct_cube_int hQ hf,
        kernelProduct_law_int hQ hf.H.sq]
      simp only [kernelProduct_lin_cons hQ hf]
      exact hs

private lemma kernelProduct_open_meas (d : ℕ) : MeasurableSet (openCube d) := by
  unfold openCube
  simp only [Set.setOf_forall]
  apply MeasurableSet.iInter
  intro i
  exact measurableSet_lt (measurable_pi_apply i).abs measurable_const

private def kernelProduct_extend {d : ℕ} (f : Vec d → ℝ) : Vec d → ℝ :=
  (openCube d).indicator f

private lemma kernelProduct_extend_B {d : ℕ} {f : Vec d → ℝ}
    (hf : Measurable f) (hb : BoundedOnCube f) :
    kernelProduct_B (kernelProduct_extend f) := by
  obtain ⟨C, hC⟩ := hb
  refine ⟨hf.indicator (kernelProduct_open_meas d), max C 0, fun x => ?_⟩
  by_cases hx : x ∈ openCube d
  · simpa [kernelProduct_extend, hx] using (hC x hx).trans (le_max_left C 0)
  · simp [kernelProduct_extend, hx]

private lemma kernelProduct_extend_eq {d : ℕ} (f : Vec d → ℝ)
    {x : Vec d} (hx : x ∈ openCube d) :
    kernelProduct_extend f x = f x := by
  simp [kernelProduct_extend, hx]

private lemma kernelProduct_extend_mean {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) {d : ℕ} (f : Vec d → ℝ) :
    (∫ x, kernelProduct_extend f x ∂cubeProb d) = ∫ x, f x ∂cubeProb d := by
  apply integral_congr_ae
  filter_upwards [kernelProduct_inside hQ d] with x hx
  exact kernelProduct_extend_eq f hx

private lemma kernelProduct_extend_moment {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) {d : ℕ} (f : Vec d → ℝ) (i : Fin d) :
    (∫ y, kernelProduct_cut (y i) * kernelProduct_extend f y ∂cubeProb d) =
      ∫ y, y i * f y ∂cubeProb d := by
  apply integral_congr_ae
  filter_upwards [kernelProduct_inside hQ d] with y hy
  have hi : y i ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (hy i)
  simp [kernelProduct_cut, hi, kernelProduct_extend_eq f hy]

private lemma kernelProduct_extend_lin {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) {d : ℕ} (f : Vec d → ℝ)
    {x : Vec d} (hx : x ∈ openCube d) :
    kernelProduct_lin (kernelProduct_extend f) x =
      ∑ i, 3 * (∫ y, y i * f y ∂cubeProb d) * x i := by
  unfold kernelProduct_lin
  apply Finset.sum_congr rfl
  intro i _
  rw [kernelProduct_extend_moment hQ f i]
  have hi : x i ∈ Ioo (-1 : ℝ) 1 := abs_lt.mp (hx i)
  simp [kernelProduct_cut, hi]

private lemma kernelProduct_all_inside {κ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) (d : ℕ) :
    ∀ᵐ z ∂productLaw d Q, z.x ∈ openCube d ∧ z.y ∈ openCube d ∧
      z.u ∈ openCube d ∧ z.v ∈ openCube d := by
  have hM := kernelProduct_marginals (kernelProduct_fst hQ d)
    (kernelProduct_swap hQ d) (kernelProduct_flip hQ d)
  have h (p : Four (Vec d) → Vec d) (hp : Measurable p)
      (he : (productLaw d Q).map p = cubeProb d) :
      ∀ᵐ z ∂productLaw d Q, p z ∈ openCube d := by
    have hi := kernelProduct_inside hQ d
    rw [← he] at hi
    exact (ae_map_iff hp.aemeasurable
      (p := fun x => x ∈ openCube d) (kernelProduct_open_meas d)).mp hi
  filter_upwards [h Four.x kernelProduct_mx hM.1,
    h Four.y kernelProduct_my hM.2.1, h Four.u kernelProduct_mu hM.2.2.1,
    h Four.v kernelProduct_mv hM.2.2.2] with z hx hy hu hv
  exact ⟨hx, hy, hu, hv⟩

private lemma kernelProduct_const_final {κ δ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) (hδ : δ ≤ κ) {d : ℕ}
    (hD : kernelProduct_constGap κ (cubeProb d) (productLaw d Q))
    (f : Vec d → ℝ) (hf : Measurable f) (hb : BoundedOnCube f) :
    δ * ∫ x, (f x - ∫ y, f y ∂cubeProb d) ^ 2 ∂cubeProb d ≤
      ∫ z, (f z.x - f z.y) ^ 2 ∂productLaw d Q := by
  have h := hD (kernelProduct_extend f) (kernelProduct_extend_B hf hb)
  rw [kernelProduct_extend_mean hQ f] at h
  have hl :
      (∫ x, (kernelProduct_extend f x - ∫ y, f y ∂cubeProb d) ^ 2 ∂cubeProb d) =
      ∫ x, (f x - ∫ y, f y ∂cubeProb d) ^ 2 ∂cubeProb d := by
    apply integral_congr_ae
    filter_upwards [kernelProduct_inside hQ d] with x hx
    rw [kernelProduct_extend_eq f hx]
  have hr :
      (∫ z, kernelProduct_D (kernelProduct_extend f) z ^ 2 ∂productLaw d Q) =
      ∫ z, (f z.x - f z.y) ^ 2 ∂productLaw d Q := by
    apply integral_congr_ae
    filter_upwards [kernelProduct_all_inside hQ d] with z hz
    unfold kernelProduct_D
    rw [kernelProduct_extend_eq f hz.1, kernelProduct_extend_eq f hz.2.1]
  rw [hl, hr] at h
  exact (mul_le_mul_of_nonneg_right hδ
    (integral_nonneg fun x => sq_nonneg _)).trans h

private lemma kernelProduct_affine_final {κ δ : ℝ} {Q : Measure (Four ℝ)}
    (hQ : LineLaw κ Q) {d : ℕ} (hA : kernelProduct_affGap δ d Q)
    (m : ℕ) (f : Vec d → Vec m) (hf : Measurable f)
    (hb : ∀ j, BoundedOnCube fun x => f x j) :
    δ * ∫ x, sqNorm (f x - affProj f x) ∂cubeProb d ≤
      ∫ z, sqNorm (f z.x + f z.y - f z.u - f z.v) ∂productLaw d Q := by
  letI := kernelProduct_cube_prob hQ d
  letI := kernelProduct_prob hQ d
  let g : Fin m → Vec d → ℝ := fun j => kernelProduct_extend (fun x => f x j)
  have hg : ∀ j, kernelProduct_B (g j) := fun j =>
    kernelProduct_extend_B ((measurable_pi_apply j).comp hf) (hb j)
  let L : Fin m → Vec d → ℝ := fun j x =>
    (g j x - (∫ y, g j y ∂cubeProb d) - kernelProduct_lin (g j) x) ^ 2
  let R : Fin m → Four (Vec d) → ℝ := fun j z => kernelProduct_H (g j) z ^ 2
  have hL : ∀ j, kernelProduct_B (L j) := fun j =>
    (((hg j).sub (kernelProduct_B.const _)).sub (kernelProduct_lin_B _)).sq
  have hR : ∀ j, kernelProduct_B (R j) := fun j => (hg j).H.sq
  have hl :
      (∫ x, sqNorm (f x - affProj f x) ∂cubeProb d) =
        ∫ x, ∑ j, L j x ∂cubeProb d := by
    apply integral_congr_ae
    filter_upwards [kernelProduct_inside hQ d] with x hx
    unfold sqNorm
    apply Finset.sum_congr rfl
    intro j _
    change (f x j - ((∫ y, f y j ∂cubeProb d) +
      ∑ i, 3 * (∫ y, y i * f y j ∂cubeProb d) * x i)) ^ 2 =
      (kernelProduct_extend (fun y => f y j) x -
        (∫ y, kernelProduct_extend (fun v => f v j) y ∂cubeProb d) -
        kernelProduct_lin (kernelProduct_extend (fun y => f y j)) x) ^ 2
    rw [kernelProduct_extend_eq _ hx, kernelProduct_extend_mean hQ,
      kernelProduct_extend_lin hQ _ hx]
    ring
  have hr :
      (∫ z, sqNorm (f z.x + f z.y - f z.u - f z.v) ∂productLaw d Q) =
        ∫ z, ∑ j, R j z ∂productLaw d Q := by
    apply integral_congr_ae
    filter_upwards [kernelProduct_all_inside hQ d] with z hz
    unfold sqNorm
    apply Finset.sum_congr rfl
    intro j _
    change (f z.x j + f z.y j - f z.u j - f z.v j) ^ 2 =
      (kernelProduct_extend (fun y => f y j) z.x +
        kernelProduct_extend (fun y => f y j) z.y -
        kernelProduct_extend (fun y => f y j) z.u -
        kernelProduct_extend (fun y => f y j) z.v) ^ 2
    rw [kernelProduct_extend_eq _ hz.1, kernelProduct_extend_eq _ hz.2.1,
      kernelProduct_extend_eq _ hz.2.2.1, kernelProduct_extend_eq _ hz.2.2.2]
  rw [hl, hr, kernelProduct_sum_int (cubeProb d) Finset.univ L hL,
    kernelProduct_sum_int (productLaw d Q) Finset.univ R hR, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => hA (g j) (hg j)

/-- The product of one-dimensional laws has a spectral gap that does not depend on the
dimension. -/
theorem productLaw_spec {κ : ℝ} (hκ : 0 < κ) {Q : Measure (Four ℝ)} (hQ : LineLaw κ Q) :
    ∃ κ' : ℝ, 0 < κ' ∧ ∀ d : ℕ, SpaceLaw κ' d (productLaw d Q) := by
  let δ := min κ (κ ^ 2 / 4)
  have hδ : δ ≤ κ := min_le_left _ _
  have hδ' : δ ≤ κ ^ 2 / 4 := min_le_right _ _
  refine ⟨δ, lt_min hκ (by positivity), fun d => ?_⟩
  obtain ⟨hD, hA⟩ := kernelProduct_gaps hκ hQ hδ hδ' d
  exact {
    prob := kernelProduct_prob hQ d
    fst := kernelProduct_fst hQ d
    swap := kernelProduct_swap hQ d
    flip := kernelProduct_flip hQ d
    sum := kernelProduct_sum hQ d
    chord := kernelProduct_chord hQ d
    mid_le := kernelProduct_mid hQ d
    gap_const := kernelProduct_const_final hQ hδ hD
    gap_affine := kernelProduct_affine_final hQ hA
  }

end CubeMarginal
