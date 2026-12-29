-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Definitions
public import CubeMarginal.Core.BodiesLaw

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace CubeMarginal

variable {d k : ℕ} {K : Set (Vec d × Vec k)} {V : Vec d → ℝ}

private lemma bodiesShear_open (d : ℕ) : IsOpen (openCube d) := by
  simp only [openCube, Set.setOf_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_apply i).abs continuous_const

private lemma bodiesShear_zero (d : ℕ) : (0 : Vec d) ∈ openCube d := by
  intro i
  simp

private lemma bodiesShear_subset (d : ℕ) : openCube d ⊆ cube d := by
  intro x hx i
  exact (hx i).le

private lemma bodiesShear_vol_open (d : ℕ) :
    volume (openCube d) = (2 : ℝ≥0∞) ^ d := by
  have he : openCube d = Set.univ.pi (fun _ : Fin d => Ioo (-1 : ℝ) 1) := by
    ext x
    simp [openCube, Set.mem_pi, abs_lt]
  rw [he]
  change (Measure.pi fun _ : Fin d => (volume : Measure ℝ))
    (Set.univ.pi fun _ : Fin d => Ioo (-1 : ℝ) 1) = _
  rw [Measure.pi_pi]
  norm_num [Real.volume_Ioo, Finset.prod_const]

private lemma bodiesShear_vol_closed (d : ℕ) :
    volume (cube d) = (2 : ℝ≥0∞) ^ d := by
  change volume (LogConcaveEntropy278.verticalCube d 1) = _
  rw [LogConcaveEntropy278.volume_verticalCube d (by norm_num : (0 : ℝ) ≤ 1)]
  simp [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]

private lemma bodiesShear_cube_restrict (d : ℕ) :
    (volume : Measure (Vec d)).restrict (cube d) = volume.restrict (openCube d) := by
  have hfin : volume (openCube d) ≠ ⊤ := by
    rw [bodiesShear_vol_open]
    finiteness
  have hz : volume (cube d \ openCube d) = 0 := by
    rw [measure_sdiff (bodiesShear_subset d)
      (bodiesShear_open d).measurableSet.nullMeasurableSet hfin,
      bodiesShear_vol_closed, bodiesShear_vol_open, tsub_self]
  have hae : ∀ᵐ x : Vec d, x ∉ cube d \ openCube d := by
    rw [ae_iff]
    simpa only [not_not, setOf_mem_eq] using hz
  apply Measure.restrict_congr_set
  filter_upwards [hae] with x hx
  exact ⟨fun hc => Classical.byContradiction fun ho => hx ⟨hc, ho⟩,
    fun ho => bodiesShear_subset d ho⟩

private lemma bodiesShear_mass_const (d : ℕ) (a : ℝ) :
    (∫ x, (openCube d).indicator (fun _ => a) x) = (2 : ℝ) ^ d * a := by
  have hv : volume.real (openCube d) = (2 : ℝ) ^ d := by
    change (volume (openCube d)).toReal = _
    rw [bodiesShear_vol_open, ENNReal.toReal_pow]
    norm_num
  rw [integral_indicator (bodiesShear_open d).measurableSet, setIntegral_const,
    smul_eq_mul, hv]

private def bodiesShear_flat (d : ℕ) : Vec d → ℝ :=
  (openCube d).indicator fun _ => ((2 : ℝ) ^ d)⁻¹

private lemma bodiesShear_flat_mass (d : ℕ) :
    (∫ x, bodiesShear_flat d x) = 1 := by
  unfold bodiesShear_flat
  rw [bodiesShear_mass_const, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ d ≠ 0)]

private lemma bodiesShear_flat_law (d : ℕ) :
    densityLaw (bodiesShear_flat d) = cubeProb d := by
  have he : (fun x => ENNReal.ofReal (bodiesShear_flat d x)) =
      (openCube d).indicator (fun _ => ((2 : ℝ≥0∞) ^ d)⁻¹) := by
    funext x
    by_cases hx : x ∈ openCube d
    · simp only [bodiesShear_flat, indicator_of_mem hx]
      rw [ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    · simp [bodiesShear_flat, hx]
  ext s hs
  rw [densityLaw, withDensity_apply _ hs, he,
    lintegral_indicator (bodiesShear_open d).measurableSet, setLIntegral_const,
    Measure.restrict_apply (bodiesShear_open d).measurableSet,
    cubeProb, bodiesShear_cube_restrict, Measure.smul_apply, smul_eq_mul,
    Measure.restrict_apply hs, inter_comm (openCube d) s]

private lemma bodiesShear_int_one {E : Type*} [MeasureSpace E] {f : E → ℝ}
    (h : (∫ x, f x) = 1) : Integrable f volume := by
  by_contra hn
  rw [integral_undef hn] at h
  exact zero_ne_one h

private lemma bodiesShear_density_apply {E : Type*} [MeasureSpace E]
    {f : E → ℝ} (hn : ∀ x, 0 ≤ f x) (hi : Integrable f volume)
    {s : Set E} (hs : MeasurableSet s) :
    densityLaw f s = ENNReal.ofReal (∫ x in s, f x) := by
  rw [densityLaw, withDensity_apply _ hs]
  exact (ofReal_integral_eq_lintegral_ofReal
    (hi.integrableOn (s := s)) (ae_of_all _ hn)).symm

private lemma bodiesShear_marginal_mass {p : Vec d × Vec k → ℝ}
    (hp : EvenLogConcaveDensity p) : (∫ x, marginal p x) = 1 := by
  have hi : Integrable p (volume.prod volume) := bodiesShear_int_one hp.mass
  exact (integral_prod p hi).symm.trans hp.mass

private lemma bodiesShear_flat_ae {p : Vec d × Vec k → ℝ}
    (hp : EvenLogConcaveDensity p) (hb : baseLaw p = cubeProb d) :
    marginal p =ᵐ[volume] bodiesShear_flat d := by
  have hi := bodiesShear_int_one (bodiesShear_marginal_mass hp)
  have hj := bodiesShear_int_one (bodiesShear_flat_mass d)
  have hn : ∀ x, 0 ≤ marginal p x := by
    intro x
    exact integral_nonneg fun y => hp.nonneg (x, y)
  have hm : ∀ x, 0 ≤ bodiesShear_flat d x := by
    intro x
    by_cases hx : x ∈ openCube d
    · rw [bodiesShear_flat, indicator_of_mem hx]
      positivity
    · simp [bodiesShear_flat, hx]
  apply Integrable.ae_eq_of_forall_setIntegral_eq
    (marginal p) (bodiesShear_flat d) hi hj
  intro s hs _
  have he : densityLaw (marginal p) s = densityLaw (bodiesShear_flat d) s := by
    change baseLaw p s = _
    rw [hb, bodiesShear_flat_law]
  rw [bodiesShear_density_apply hn hi hs,
    bodiesShear_density_apply hm hj hs] at he
  have h1 : 0 ≤ ∫ x in s, marginal p x := integral_nonneg hn
  have h2 : 0 ≤ ∫ x in s, bodiesShear_flat d x := integral_nonneg hm
  simpa only [ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2] using
    congrArg ENNReal.toReal he

private lemma bodiesShear_interior (h : BodyData K V)
    {z : Vec d × Vec k} (hz : z ∈ interior K) : z.1 ∈ openCube d := by
  have hc : Continuous (fun t : ℝ => (t • z.1, z.2)) :=
    (continuous_id.smul continuous_const).prodMk continuous_const
  have ht : Filter.Tendsto (fun t : ℝ => (t • z.1, z.2))
      (𝓝[>] (1 : ℝ)) (𝓝 ((1 : ℝ) • z.1, z.2)) :=
    hc.continuousWithinAt
  have ht' : Filter.Tendsto (fun t : ℝ => (t • z.1, z.2))
      (𝓝[>] (1 : ℝ)) (𝓝 z) := by
    simpa only [one_smul] using ht
  have he : ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ), (t • z.1, z.2) ∈ K :=
    ht'.eventually (mem_interior_iff_mem_nhds.mp hz)
  have hgt : ∀ᶠ t : ℝ in 𝓝[>] (1 : ℝ), 1 < t := self_mem_nhdsWithin
  obtain ⟨t, ht1, htz⟩ := (hgt.and he).exists
  have hx : t • z.1 ∈ cube d := by
    rw [← h.projection]
    exact ⟨(t • z.1, z.2), htz, rfl⟩
  intro i
  have hi : |t * z.1 i| ≤ 1 := hx i
  rw [abs_mul, abs_of_pos (by linarith : 0 < t)] at hi
  by_contra! hge
  have hm : t ≤ t * |z.1 i| :=
    le_mul_of_one_le_right (by linarith) hge
  linarith

private lemma bodiesShear_weight_ne (hp : EvenLogConcaveDensity (weighted K V)) :
    (∫ w, rawWeight K V w) ≠ 0 := by
  intro hz
  have hm := hp.mass
  simp [weighted, hz] at hm

private lemma bodiesShear_open_pos (h : BodyData K V)
    (hp : EvenLogConcaveDensity (weighted K V))
    {s : Set (Vec d × Vec k)} (hs : IsOpen s) (hne : (s ∩ K).Nonempty) :
    densityLaw (weighted K V) s ≠ 0 := by
  obtain ⟨z, hzs, hzK⟩ := hne
  have hcl : closure (interior K) = K :=
    (h.body.convex.closure_interior_eq_closure_of_nonempty_interior
      h.body.interior_nonempty).trans h.body.compact.isClosed.closure_eq
  have hzcl : z ∈ closure (interior K) := by rwa [hcl]
  have hne' : (s ∩ interior K).Nonempty :=
    mem_closure_iff.mp hzcl s hs hzs
  have ho : IsOpen (s ∩ interior K) := hs.inter isOpen_interior
  have hsub : s ∩ interior K ⊆ Function.support (weighted K V) := by
    rintro w ⟨_, hw⟩
    have hwK : w ∈ K := interior_subset hw
    have hwx := bodiesShear_interior h hw
    change weighted K V w ≠ 0
    rw [weighted, rawWeight, indicator_of_mem (show w ∈
      {z | z ∈ K ∧ z.1 ∈ openCube d} from ⟨hwK, hwx⟩)]
    exact div_ne_zero (Real.exp_ne_zero _) (bodiesShear_weight_ne hp)
  have hi := bodiesShear_int_one hp.mass
  have hpos : 0 < ∫ w in s, weighted K V w := by
    apply (integral_pos_iff_support_of_nonneg hp.nonneg
      (hi.integrableOn (s := s))).2
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.restrict_apply ho.measurableSet,
      inter_eq_self_of_subset_left inter_subset_left]
    exact ho.measure_pos volume hne'
  rw [bodiesShear_density_apply hp.nonneg hi hs.measurableSet]
  exact (ENNReal.ofReal_pos.mpr hpos).ne'

private lemma bodiesShear_intersects (hp : EvenLogConcaveDensity (weighted K V))
    {s : Set (Vec d × Vec k)} (hs : MeasurableSet s)
    (hne : densityLaw (weighted K V) s ≠ 0) : (s ∩ K).Nonempty := by
  by_contra hempty
  have hz : ∀ᵐ z ∂volume.restrict s, weighted K V z = 0 := by
    filter_upwards [ae_restrict_mem hs] with z hz
    have hnot : z ∉ K := fun hK => hempty ⟨z, hz, hK⟩
    simp [weighted, rawWeight, hnot]
  apply hne
  rw [bodiesShear_density_apply hp.nonneg (bodiesShear_int_one hp.mass) hs,
    integral_eq_zero_of_ae hz, ENNReal.ofReal_zero]

private lemma bodiesShear_geometry (h : BodyData K V)
    (hp : EvenLogConcaveDensity (weighted K V))
    (L : Vec d →ₗ[ℝ] Vec k)
    (hind : ProbabilityTheory.IndepFun (fun z : Vec d × Vec k => z.1)
      (fun z => z.2 - L z.1) (densityLaw (weighted K V))) :
    K = {z | z.1 ∈ cube d ∧ z.2 - L z.1 ∈ (fun w : Vec d × Vec k => w.2 - L w.1) '' K} := by
  let R : Vec d × Vec k → Vec k := fun z => z.2 - L z.1
  let G : Vec d × Vec k → Vec d × Vec k := fun z => (z.1, z.2 + L z.1)
  have hL : Continuous L := L.continuous_of_finiteDimensional
  have hR : Continuous R := continuous_snd.sub (hL.comp continuous_fst)
  have hG : Continuous G :=
    continuous_fst.prodMk (continuous_snd.add (hL.comp continuous_fst))
  ext z
  constructor
  · intro hz
    refine ⟨?_, z, hz, rfl⟩
    rw [← h.projection]
    exact ⟨z, hz, rfl⟩
  · rintro ⟨hx, w, hw, hwR⟩
    change R w = R z at hwR
    rw [← h.projection] at hx
    obtain ⟨v, hv, hvx⟩ := hx
    by_contra hz
    have ho : IsOpen (G ⁻¹' Kᶜ) := h.body.compact.isClosed.isOpen_compl.preimage hG
    have hbad : (z.1, R z) ∈ G ⁻¹' Kᶜ := by
      change G (z.1, R z) ∉ K
      simpa [G, R] using hz
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho (z.1, R z) hbad
    let s := Metric.ball z.1 r
    let t := Metric.ball (R z) r
    have hs : IsOpen s := Metric.isOpen_ball
    have ht : IsOpen t := Metric.isOpen_ball
    have hA : IsOpen ((fun u : Vec d × Vec k => u.1) ⁻¹' s) :=
      hs.preimage continuous_fst
    have hB : IsOpen (R ⁻¹' t) := ht.preimage hR
    have hApos : densityLaw (weighted K V) ((fun u : Vec d × Vec k => u.1) ⁻¹' s) ≠ 0 := by
      apply bodiesShear_open_pos h hp hA
      refine ⟨v, ?_, hv⟩
      change v.1 ∈ Metric.ball z.1 r
      rw [hvx]
      exact Metric.mem_ball_self hr
    have hBpos : densityLaw (weighted K V) (R ⁻¹' t) ≠ 0 := by
      apply bodiesShear_open_pos h hp hB
      refine ⟨w, ?_, hw⟩
      change R w ∈ Metric.ball (R z) r
      rw [hwR]
      exact Metric.mem_ball_self hr
    have hab : densityLaw (weighted K V)
        (((fun u : Vec d × Vec k => u.1) ⁻¹' s) ∩ (R ⁻¹' t)) ≠ 0 := by
      have he := (ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul.mp hind)
        s t hs.measurableSet ht.measurableSet
      exact he ▸ mul_ne_zero hApos hBpos
    obtain ⟨u, hu, huK⟩ :=
      bodiesShear_intersects hp (hA.inter hB).measurableSet hab
    have hub : (u.1, R u) ∈ Metric.ball (z.1, R z) r := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨hu.1, hu.2⟩
    have hout : G (u.1, R u) ∉ K := hball hub
    exact hout (by simpa [G, R] using huK)

private lemma bodiesShear_measurable_B (hd : 1 ≤ d) (hk : 1 ≤ k)
    (h : BodyData K V) {L : Vec d →ₗ[ℝ] Vec k} {B : Set (Vec k)}
    (he : K = {z | z.1 ∈ cube d ∧ z.2 - L z.1 ∈ B}) :
    MeasurableSet B := by
  have hzero := bodiesShear_zero d
  have hf : fiberSet K 0 = B := by
    ext y
    simp [fiberSet, he, bodiesShear_subset d hzero]
  rw [← hf]
  exact ((weighted_spec hd hk h).2.2.1 0 hzero).1.compact.measurableSet

private def bodiesShear_weight (K : Set (Vec d × Vec k)) (V : Vec d → ℝ) :
    Vec d → ℝ :=
  (openCube d).indicator fun x => Real.exp (-V x) / ∫ w, rawWeight K V w

private lemma bodiesShear_point {L : Vec d →ₗ[ℝ] Vec k} {B : Set (Vec k)}
    (he : K = {z | z.1 ∈ cube d ∧ z.2 - L z.1 ∈ B})
    (x : Vec d) (y : Vec k) :
    weighted K V (x, y) =
      B.indicator (fun _ => bodiesShear_weight K V x) (y - L x) := by
  by_cases hx : x ∈ openCube d
  · have hxc := bodiesShear_subset d hx
    by_cases hy : y - L x ∈ B
    · simp [weighted, rawWeight, bodiesShear_weight, he, hx, hxc, hy]
    · simp [weighted, rawWeight, bodiesShear_weight, he, hx, hxc, hy]
  · by_cases hy : y - L x ∈ B
    · simp [weighted, rawWeight, bodiesShear_weight, hx, hy]
    · simp [weighted, rawWeight, bodiesShear_weight, hx, hy]

private lemma bodiesShear_translate {B : Set (Vec k)} (hB : MeasurableSet B)
    (a : Vec k) (c : ℝ) :
    (∫ y, B.indicator (fun _ => c) (y - a)) = c * volume.real B := by
  have he := LogConcaveEntropy278.Affine.integral_transform
    (LinearEquiv.refl ℝ (Vec k)) a (B.indicator fun _ => c)
  rw [LogConcaveEntropy278.Affine.transform_refl, integral_indicator hB,
    setIntegral_const, smul_eq_mul] at he
  exact he.trans (mul_comm _ _)

private lemma bodiesShear_marginal {L : Vec d →ₗ[ℝ] Vec k} {B : Set (Vec k)}
    (he : K = {z | z.1 ∈ cube d ∧ z.2 - L z.1 ∈ B})
    (hB : MeasurableSet B) (x : Vec d) :
    marginal (weighted K V) x = bodiesShear_weight K V x * volume.real B := by
  unfold marginal
  simp_rw [bodiesShear_point (V := V) he x]
  exact bodiesShear_translate hB (L x) _

private lemma bodiesShear_const (hp : EvenLogConcaveDensity (weighted K V))
    (h : BodyData K V) (hb : baseLaw (weighted K V) = cubeProb d)
    {L : Vec d →ₗ[ℝ] Vec k} {B : Set (Vec k)}
    (he : K = {z | z.1 ∈ cube d ∧ z.2 - L z.1 ∈ B})
    (hB : MeasurableSet B) :
    ∃ c : ℝ, ∀ x ∈ openCube d, V x = c := by
  let a : ℝ := (∫ w, rawWeight K V w)⁻¹ * volume.real B
  let b : ℝ := ((2 : ℝ) ^ d)⁻¹
  have hm : ∀ x ∈ openCube d, marginal (weighted K V) x = Real.exp (-V x) * a := by
    intro x hx
    rw [bodiesShear_marginal he hB, bodiesShear_weight, indicator_of_mem hx]
    simp only [a, div_eq_mul_inv, mul_assoc]
  have hv : ContinuousOn V (openCube d) := by
    rw [← (bodiesShear_open d).interior_eq]
    exact h.convex.continuousOn_interior
  have hg : ContinuousOn (fun x => Real.exp (-V x) * a) (openCube d) :=
    (Real.continuous_exp.comp_continuousOn hv.neg).mul continuousOn_const
  have hae := bodiesShear_flat_ae hp hb
  have hall : ∀ x ∈ openCube d, Real.exp (-V x) * a = b := by
    intro x hx
    by_contra hne
    have hopen : IsOpen ({b}ᶜ : Set ℝ) := isClosed_singleton.isOpen_compl
    have hnx : {y | Real.exp (-V y) * a ≠ b} ∈ 𝓝 x :=
      (hg.continuousAt ((bodiesShear_open d).mem_nhds hx))
        (hopen.mem_nhds (show Real.exp (-V x) * a ∈ ({b}ᶜ : Set ℝ) from hne))
    have hn : {y | marginal (weighted K V) y ≠ bodiesShear_flat d y} ∈ 𝓝 x := by
      filter_upwards [hnx, (bodiesShear_open d).mem_nhds hx] with y hy hyo
      change marginal (weighted K V) y ≠ bodiesShear_flat d y
      rw [hm y hyo, bodiesShear_flat, indicator_of_mem hyo]
      exact hy
    have hpos : 0 < volume {y | marginal (weighted K V) y ≠ bodiesShear_flat d y} := by
      obtain ⟨u, hus, hu, hxu⟩ := mem_nhds_iff.mp hn
      exact lt_of_lt_of_le (hu.measure_pos volume ⟨x, hxu⟩) (measure_mono hus)
    exact hpos.ne' (ae_iff.mp hae)
  have h0 := hall 0 (bodiesShear_zero d)
  have ha : a ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h0
    have hbpos : 0 < b := by
      dsimp [b]
      positivity
    exact hbpos.ne h0
  refine ⟨V 0, fun x hx => ?_⟩
  have hexp : Real.exp (-V x) = Real.exp (-V 0) :=
    mul_right_cancel₀ ha ((hall x hx).trans h0.symm)
  exact neg_injective (Real.exp_injective hexp)

private lemma bodiesShear_uniform_base
    (hp : EvenLogConcaveDensity (weighted K V))
    {L : Vec d →ₗ[ℝ] Vec k} {B : Set (Vec k)}
    (he : K = {z | z.1 ∈ cube d ∧ z.2 - L z.1 ∈ B})
    (hB : MeasurableSet B) {c : ℝ} (hc : ∀ x ∈ openCube d, V x = c) :
    baseLaw (weighted K V) = cubeProb d := by
  let a : ℝ := Real.exp (-c) / (∫ w, rawWeight K V w) * volume.real B
  have hm : marginal (weighted K V) = (openCube d).indicator (fun _ => a) := by
    funext x
    rw [bodiesShear_marginal he hB]
    by_cases hx : x ∈ openCube d
    · rw [bodiesShear_weight, indicator_of_mem hx, indicator_of_mem hx, hc x hx]
    · simp [bodiesShear_weight, hx]
  have hmass := bodiesShear_marginal_mass hp
  rw [hm, bodiesShear_mass_const] at hmass
  have ha : a = ((2 : ℝ) ^ d)⁻¹ := by
    apply mul_left_cancel₀ (by positivity : (2 : ℝ) ^ d ≠ 0)
    rw [hmass, mul_inv_cancel₀ (by positivity : (2 : ℝ) ^ d ≠ 0)]
  rw [baseLaw, hm, ha]
  exact bodiesShear_flat_law d

private lemma bodiesShear_rect
    (hp : EvenLogConcaveDensity (weighted K V))
    {L : Vec d →ₗ[ℝ] Vec k} {B : Set (Vec k)}
    (he : K = {z | z.1 ∈ cube d ∧ z.2 - L z.1 ∈ B})
    (hB : MeasurableSet B) {s : Set (Vec d)} {t : Set (Vec k)}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    (∫ z in ((fun z : Vec d × Vec k => z.1) ⁻¹' s) ∩
        ((fun z : Vec d × Vec k => z.2 - L z.1) ⁻¹' t), weighted K V z) =
      (∫ x in s, bodiesShear_weight K V x) * volume.real (t ∩ B) := by
  let A : Set (Vec d × Vec k) :=
    ((fun z : Vec d × Vec k => z.1) ⁻¹' s) ∩
      ((fun z : Vec d × Vec k => z.2 - L z.1) ⁻¹' t)
  have hL : Continuous L := L.continuous_of_finiteDimensional
  have hR : Measurable (fun z : Vec d × Vec k => z.2 - L z.1) :=
    (continuous_snd.sub (hL.comp continuous_fst)).measurable
  have hA : MeasurableSet A := (measurable_fst hs).inter (hR ht)
  have hi : Integrable (A.indicator (weighted K V)) (volume.prod volume) :=
    (bodiesShear_int_one hp.mass).indicator hA
  change (∫ z in A, weighted K V z) = _
  rw [← integral_indicator hA]
  change (∫ z, A.indicator (weighted K V) z ∂volume.prod volume) = _
  rw [integral_prod _ hi, ← integral_indicator hs, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  rw [← bodiesShear_translate (ht.inter hB) (L x)
    (s.indicator (bodiesShear_weight K V) x)]
  apply integral_congr_ae
  filter_upwards with y
  by_cases hx : x ∈ s <;> by_cases hy : y - L x ∈ t <;>
    by_cases hb : y - L x ∈ B <;>
      simp [A, Set.indicator, hx, hy, hb, bodiesShear_point (V := V) he x y]

private lemma bodiesShear_indep
    (hp : EvenLogConcaveDensity (weighted K V))
    {L : Vec d →ₗ[ℝ] Vec k} {B : Set (Vec k)}
    (he : K = {z | z.1 ∈ cube d ∧ z.2 - L z.1 ∈ B})
    (hB : MeasurableSet B) :
    ProbabilityTheory.IndepFun (fun z : Vec d × Vec k => z.1)
      (fun z => z.2 - L z.1) (densityLaw (weighted K V)) := by
  rw [ProbabilityTheory.indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hL : Continuous L := L.continuous_of_finiteDimensional
  have hR : Measurable (fun z : Vec d × Vec k => z.2 - L z.1) :=
    (continuous_snd.sub (hL.comp continuous_fst)).measurable
  have hA : MeasurableSet ((fun z : Vec d × Vec k => z.1) ⁻¹' s) :=
    measurable_fst hs
  have hD : MeasurableSet ((fun z : Vec d × Vec k => z.2 - L z.1) ⁻¹' t) :=
    hR ht
  have hi := bodiesShear_int_one hp.mass
  have hn : 0 ≤ ∫ z in ((fun z : Vec d × Vec k => z.1) ⁻¹' s), weighted K V z :=
    integral_nonneg hp.nonneg
  rw [bodiesShear_density_apply hp.nonneg hi (hA.inter hD),
    bodiesShear_density_apply hp.nonneg hi hA,
    bodiesShear_density_apply hp.nonneg hi hD, ← ENNReal.ofReal_mul hn]
  apply congrArg ENNReal.ofReal
  have h1 := bodiesShear_rect hp he hB hs MeasurableSet.univ
  have h2 := bodiesShear_rect hp he hB MeasurableSet.univ ht
  have h3 := bodiesShear_rect hp he hB MeasurableSet.univ MeasurableSet.univ
  simp only [preimage_univ, inter_univ, univ_inter, setIntegral_univ, hp.mass] at h1 h2 h3
  rw [bodiesShear_rect hp he hB hs ht, h1, h2]
  calc
    (∫ x in s, bodiesShear_weight K V x) * volume.real (t ∩ B) =
        ((∫ x in s, bodiesShear_weight K V x) * volume.real (t ∩ B)) * 1 :=
      (mul_one _).symm
    _ = _ := by
      rw [h3]
      ring

/-- The case `Δ = 0` for bodies: a uniform base and independence after a shear mean that `V`
is constant and that `K` is a product after the shear. -/
theorem uniformShear_iff (hd : 1 ≤ d) (hk : 1 ≤ k) (h : BodyData K V) :
    UniformShear (weighted K V) ↔ (∃ c : ℝ, ∀ x ∈ openCube d, V x = c) ∧ ShearProduct K := by
  have hp := (weighted_spec hd hk h).1
  constructor
  · rintro ⟨hb, L, hind⟩
    have he := bodiesShear_geometry h hp L hind
    have hB := bodiesShear_measurable_B hd hk h he
    exact ⟨bodiesShear_const hp h hb he hB, L, _, he⟩
  · rintro ⟨⟨c, hc⟩, L, B, he⟩
    have hB := bodiesShear_measurable_B hd hk h he
    exact ⟨bodiesShear_uniform_base hp he hB hc, L, bodiesShear_indep hp he hB⟩

end CubeMarginal
