-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.BodiesLaw
public import CubeMarginal.Core.ExhaustRegular
public import CubeMarginal.Core.ExhaustLimit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

section

variable {d k : ℕ} {K : Set (Vec d × Vec k)} {V : Vec d → ℝ} {t : ℝ}

private lemma levelData_cube_eq (d : ℕ) :
    cube d = Metric.closedBall (0 : Vec d) 1 := by
  ext x
  simp only [cube, mem_setOf_eq, Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (show (0 : ℝ) ≤ 1 from zero_le_one), Real.norm_eq_abs]

private lemma levelData_smul_box (ht : 0 < t) {x : Vec d} (hx : x ∈ box d t⁻¹) :
    t • x ∈ openCube d := by
  intro i
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht]
  simpa only [mul_inv_cancel₀ ht.ne'] using mul_lt_mul_of_pos_left (hx i) ht

private lemma levelData_smul_cube (ht : 0 < t) (ht' : t < 1)
    {x : Vec d} (hx : x ∈ cube d) : t • x ∈ openCube d := by
  apply levelData_smul_box ht
  intro i
  exact (hx i).trans_lt ((one_lt_inv₀ ht).mpr ht')

private lemma levelData_smul_open (ht : 0 < t) (ht' : t < 1)
    {x : Vec d} (hx : x ∈ openCube d) : t • x ∈ openCube d :=
  levelData_smul_cube ht ht' (fun i => (hx i).le)

private lemma levelData_neg_open {x : Vec d} (hx : x ∈ openCube d) :
    -x ∈ openCube d := by
  intro i
  simpa only [Pi.neg_apply, abs_neg] using hx i

private lemma levelData_combo (t a b : ℝ) (x y : Vec d) :
    t • (a • x + b • y) = a • (t • x) + b • (t • y) := by
  rw [smul_add, smul_comm t a x, smul_comm t b y]

private lemma levelData_potential (h : BodyData K V) {S : Set (Vec d)}
    (hc : Convex ℝ S) (hm : ∀ x ∈ S, t • x ∈ openCube d) :
    ConvexOn ℝ S (fun x => V (t • x)) := by
  refine ⟨hc, ?_⟩
  intro x hx y hy a b ha hb hab
  change V (t • (a • x + b • y)) ≤ a • V (t • x) + b • V (t • y)
  rw [levelData_combo]
  exact h.convex.2 (hm x hx) (hm y hy) ha hb hab

private lemma levelData_zero_interior (h : BodyData K V) :
    (0 : Vec d × Vec k) ∈ interior K := by
  obtain ⟨z, hz⟩ := h.body.interior_nonempty
  have hh := h.body.convex.combo_interior_self_mem_interior hz
    (h.symm z (interior_subset hz))
    (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simpa only [smul_neg, add_neg_cancel] using hh

private lemma levelData_shrink_body (h : BodyData K V) (t : ℝ) :
    ConvexBody (shrink t K) := by
  have hc : IsCompact (cube d) := by
    rw [levelData_cube_eq]
    exact isCompact_closedBall _ _
  have hv : Convex ℝ (cube d) := by
    rw [levelData_cube_eq]
    exact convex_closedBall _ _
  let g : Vec d × Vec k → Vec d × Vec k := fun z => (t • z.1, z.2)
  have hg : Continuous g := by
    unfold g
    fun_prop
  refine ⟨?_, ?_, ⟨0, ?_⟩⟩
  · have hcl : IsClosed (shrink t K) := by
      change IsClosed ((Prod.fst ⁻¹' cube d) ∩ g ⁻¹' K)
      exact (hc.isClosed.preimage continuous_fst).inter
        (h.body.compact.isClosed.preimage hg)
    apply (hc.prod (h.body.compact.image continuous_snd)).of_isClosed_subset hcl
    intro z hz
    exact ⟨hz.1, g z, hz.2, rfl⟩
  · intro z hz w hw a b ha hb hab
    refine ⟨hv hz.1 hw.1 ha hb hab, ?_⟩
    change (t • (a • z.1 + b • w.1), a • z.2 + b • w.2) ∈ K
    rw [levelData_combo]
    exact h.body.convex hz.2 hw.2 ha hb hab
  · rw [mem_interior_iff_mem_nhds]
    change ((Prod.fst ⁻¹' cube d) ∩ g ⁻¹' K) ∈ 𝓝 (0 : Vec d × Vec k)
    apply Filter.inter_mem
    · apply continuous_fst.continuousAt.preimage_mem_nhds
      change cube d ∈ 𝓝 (0 : Vec d)
      rw [levelData_cube_eq]
      exact Metric.closedBall_mem_nhds _ zero_lt_one
    · apply hg.continuousAt.preimage_mem_nhds
      change K ∈ 𝓝 (t • (0 : Vec d), (0 : Vec k))
      rw [smul_zero]
      exact mem_interior_iff_mem_nhds.mp (levelData_zero_interior h)

private lemma levelData_body (h : BodyData K V) (ht : 0 < t) (ht' : t < 1) :
    BodyData (shrink t K) (fun x => V (t • x)) := by
  have hm : ∀ x ∈ openCube d, t • x ∈ openCube d :=
    fun _ hx => levelData_smul_open ht ht' hx
  refine ⟨levelData_shrink_body h t, ?_, ?_,
    levelData_potential h h.convex.1 hm, ?_, ?_⟩
  · intro z hz
    refine ⟨?_, ?_⟩
    · intro i
      change |-(z.1 i)| ≤ 1
      rw [abs_neg]
      exact hz.1 i
    · change (t • (-z.1), -z.2) ∈ K
      rw [smul_neg]
      exact h.symm (t • z.1, z.2) hz.2
  · apply Set.Subset.antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact hz.1
    · intro x hx
      have htx : t • x ∈ cube d :=
        fun i => (levelData_smul_cube ht ht' hx i).le
      rw [← h.projection] at htx
      obtain ⟨⟨y, z⟩, hyz, hy⟩ := htx
      change y = t • x at hy
      subst y
      exact ⟨(x, z), ⟨hx, hyz⟩, rfl⟩
  · intro x hx
    change V (t • (-x)) = V (t • x)
    rw [smul_neg]
    exact h.even _ (hm x hx)
  · obtain ⟨B, hB⟩ := h.bounded
    exact ⟨B, fun x hx => hB _ (hm x hx)⟩

private lemma levelData_fiber (K : Set (Vec d × Vec k)) (t : ℝ)
    {x : Vec d} (hx : x ∈ openCube d) :
    fiberSet (shrink t K) x = fiberSet K (t • x) := by
  ext y
  change (x ∈ cube d ∧ (t • x, y) ∈ K) ↔ (t • x, y) ∈ K
  exact ⟨fun h => h.2, fun h => ⟨fun i => (hx i).le, h⟩⟩

variable {ι : Type} {s : ι → ℕ} {E : Sum' s ≃ₗ[ℝ] Vec k}
  {F : (i : ι) → Vec d → Set (Vec (s i))}

private lemma levelData_sections (hP : ProductSections K s E F)
    (ht : 0 < t) (ht' : t < 1) :
    ProductSections (shrink t K) s E (fun i x => F i (t • x)) := by
  intro x hx
  rw [levelData_fiber K t hx]
  exact hP _ (levelData_smul_open ht ht' hx)

private lemma levelData_member (hP : ProductSections K s E F)
    {x : Vec d} (hx : x ∈ openCube d) (w : Sum' s) :
    (x, E w) ∈ K ↔ ∀ i, w i ∈ F i x := by
  change E w ∈ fiberSet K x ↔ _
  rw [hP x hx]
  exact E.injective.mem_set_image (s := {v : Sum' s | ∀ i, v i ∈ F i x}) (a := w)

private lemma levelData_lift (hP : ProductSections K s E F)
    (hF : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x))
    {x : Vec d} (hx : x ∈ openCube d) (i : ι)
    {y : Vec (s i)} (hy : y ∈ F i x) :
    ∃ w : Sum' s, (x, E w) ∈ K ∧ w i = y := by
  classical
  have hn : ∀ j, (F j x).Nonempty := fun j =>
    (hF x hx j).interior_nonempty.mono interior_subset
  let u : Sum' s := fun j => Classical.choose (hn j)
  have hu : ∀ j, u j ∈ F j x := fun j => Classical.choose_spec (hn j)
  refine ⟨Function.update u i y, (levelData_member hP hx _).mpr ?_, by simp⟩
  intro j
  by_cases hji : j = i
  · subst j
    simpa using hy
  · rw [Function.update_of_ne hji]
    exact hu j

private lemma levelData_factor_neg (h : BodyData K V) (hP : ProductSections K s E F)
    (hF : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x))
    {x : Vec d} (hx : x ∈ openCube d) (i : ι)
    {y : Vec (s i)} (hy : y ∈ F i x) :
    -y ∈ F i (-x) := by
  obtain ⟨w, hw, hwi⟩ := levelData_lift hP hF hx i hy
  have hn : (-x, E (-w)) ∈ K := by
    rw [map_neg]
    exact h.symm (x, E w) hw
  have hi := (levelData_member hP (levelData_neg_open hx) (-w)).mp hn i
  change -(w i) ∈ F i (-x) at hi
  rwa [hwi] at hi

private lemma levelData_factor_segment (h : BodyData K V)
    (hP : ProductSections K s E F)
    (hF : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x)) (i : ι)
    {a b : Vec d} (ha : a ∈ openCube d) (hb : b ∈ openCube d)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    {y z : Vec (s i)} (hy : y ∈ F i a) (hz : z ∈ F i b) :
    (1 - u) • y + u • z ∈ F i ((1 - u) • a + u • b) := by
  obtain ⟨v, hv, hvi⟩ := levelData_lift hP hF ha i hy
  obtain ⟨w, hw, hwi⟩ := levelData_lift hP hF hb i hz
  have hu' : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
  have hab : 1 - u + u = 1 := sub_add_cancel _ _
  have hc := h.convex.1 ha hb hu' hu.1 hab
  have hm : ((1 - u) • a + u • b, E ((1 - u) • v + u • w)) ∈ K := by
    rw [map_add, map_smul, map_smul]
    exact h.body.convex hv hw hu' hu.1 hab
  have hi := (levelData_member hP hc ((1 - u) • v + u • w)).mp hm i
  simpa only [Pi.add_apply, Pi.smul_apply, hvi, hwi] using hi

private lemma levelData_moving (h : BodyData K V) (hP : ProductSections K s E F)
    (hF : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x)) (ht : 0 < t) (i : ι) :
    MovingBody t⁻¹ (fun x => F i (t • x)) := by
  refine ⟨fun x hx => hF _ (levelData_smul_box ht hx) i, ?_, ?_⟩
  · intro a ha b hb u hu y hy z hz
    change (1 - u) • y + u • z ∈ F i (t • ((1 - u) • a + u • b))
    rw [levelData_combo]
    exact levelData_factor_segment h hP hF i (levelData_smul_box ht ha)
      (levelData_smul_box ht hb) hu hy hz
  · intro x hx y
    have htx := levelData_smul_box ht hx
    change y ∈ F i (t • x) ↔ -y ∈ F i (t • (-x))
    rw [smul_neg]
    constructor
    · exact fun hy => levelData_factor_neg h hP hF htx i hy
    · intro hy
      simpa only [neg_neg] using
        levelData_factor_neg h hP hF (levelData_neg_open htx) i hy

private lemma levelData_volume_pos {m : ℕ} {A : Set (Vec m)} (h : ConvexBody A) :
    0 < volume.real A := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior volume h.interior_nonempty).ne'
    h.compact.measure_ne_top

-- The pullback of volume through E is a fixed positive multiple of product volume.
set_option maxHeartbeats 800000 in
private lemma levelData_volume_image [Fintype ι] (E : Sum' s ≃ₗ[ℝ] Vec k) :
    ∃ c : ℝ, 0 < c ∧ ∀ S : Set (Sum' s), MeasurableSet S →
      volume.real (E '' S) = c * volume.real S := by
  classical
  let μ : Measure (Sum' s) := (volume : Measure (Vec k)).map E.symm
  haveI : Measure.IsAddHaarMeasure μ :=
    E.symm.toContinuousLinearEquiv.isAddHaarMeasure_map (volume : Measure (Vec k))
  let c := Measure.addHaarScalarFactor μ (volume : Measure (Sum' s))
  have hc : 0 < c :=
    Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ (volume : Measure (Sum' s))
  have hμ : μ = c • (volume : Measure (Sum' s)) :=
    Measure.isAddLeftInvariant_eq_smul μ (volume : Measure (Sum' s))
  have hm : Measurable (E.symm : Vec k → Sum' s) :=
    E.symm.toContinuousLinearEquiv.continuous.measurable
  refine ⟨(c : ℝ), NNReal.coe_pos.mpr hc, ?_⟩
  intro S hS
  calc
    volume.real (E '' S) = μ.real S := by
      rw [E.image_eq_preimage_symm]
      exact (map_measureReal_apply (μ := volume) hm hS).symm
    _ = (c : ℝ) * volume.real S := by
      rw [hμ, measureReal_nnreal_smul_apply]

private lemma levelData_log_product [Fintype ι] (E : Sum' s ≃ₗ[ℝ] Vec k) :
    ∃ C : ℝ, ∀ A : (i : ι) → Set (Vec (s i)), (∀ i, ConvexBody (A i)) →
      Real.log (volume.real (E '' {w | ∀ i, w i ∈ A i})) =
        C + ∑ i, Real.log (volume.real (A i)) := by
  classical
  obtain ⟨c, hc, hvol⟩ := levelData_volume_image E
  refine ⟨Real.log c, ?_⟩
  intro A hA
  have he : {w : Sum' s | ∀ i, w i ∈ A i} = Set.pi Set.univ A := by
    ext w
    simp only [Set.mem_setOf_eq, Set.mem_univ_pi]
  have hm : MeasurableSet (Set.pi Set.univ A) :=
    MeasurableSet.univ_pi fun i => (hA i).compact.measurableSet
  have hpi : volume.real (Set.pi Set.univ A) = ∏ i, volume.real (A i) := by
    simp only [measureReal_def, volume_pi_pi, ENNReal.toReal_prod]
  have hn : ∀ i, volume.real (A i) ≠ 0 :=
    fun i => (levelData_volume_pos (hA i)).ne'
  have hp : (∏ i, volume.real (A i)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => hn i
  rw [he, hvol _ hm, hpi, Real.log_mul hc.ne' hp,
    Real.log_prod (fun i _ => hn i)]

private lemma levelData_log_relative (hd : 1 ≤ d) (hk : 1 ≤ k) (h : BodyData K V) :
    ∃ c : ℝ, ∀ x ∈ openCube d,
      Real.log (relDensity (weighted K V) x) =
        -V x + Real.log (volume.real (fiberSet K x)) + c := by
  obtain ⟨_, _, hsec, a, ha, hm⟩ := weighted_spec hd hk h
  refine ⟨Real.log ((2 : ℝ) ^ d) + Real.log a, ?_⟩
  intro x hx
  have hv := levelData_volume_pos (hsec x hx).1
  have he := Real.exp_pos (-V x)
  rw [relDensity, hm x hx,
    Real.log_mul (by positivity : (2 : ℝ) ^ d ≠ 0) (mul_pos (mul_pos ha he) hv).ne',
    Real.log_mul (mul_pos ha he).ne' hv.ne',
    Real.log_mul ha.ne' he.ne', Real.log_exp]
  ring

-- The open cube has full uniform probability.
private lemma levelData_cube_measure (d : ℕ) :
    IsProbabilityMeasure (cubeProb d) ∧ ∀ᵐ x ∂cubeProb d, x ∈ openCube d := by
  have hclosed : cube d = Set.pi univ (fun _ : Fin d => Icc (-1 : ℝ) 1) := by
    ext x
    simp only [cube, Set.mem_setOf_eq, Set.mem_univ_pi, Set.mem_Icc, abs_le]
  have hopen : openCube d = Set.pi univ (fun _ : Fin d => Ioo (-1 : ℝ) 1) := by
    ext x
    simp [openCube, Set.mem_pi, abs_lt]
  have hm : MeasurableSet (openCube d) := by
    rw [hopen]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hsub : openCube d ⊆ cube d := fun _ hx i => (hx i).le
  have hc : volume (cube d) = (2 : ℝ≥0∞) ^ d := by
    simp only [hclosed, volume_pi_pi, Real.volume_Icc, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin,
      show (1 : ℝ) - -1 = 2 by norm_num, ENNReal.ofReal_ofNat]
  have ho : volume (openCube d) = volume (cube d) := by
    simp only [hopen, hclosed, volume_pi_pi, Real.volume_Ioo, Real.volume_Icc]
  have hcancel : ((2 : ℝ≥0∞) ^ d)⁻¹ * (2 : ℝ≥0∞) ^ d = 1 :=
    ENNReal.inv_mul_cancel (by positivity) (by finiteness)
  letI hp : IsProbabilityMeasure (cubeProb d) := by
    refine ⟨?_⟩
    rw [cubeProb, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ, hc]
    exact hcancel
  refine ⟨hp, ?_⟩
  change openCube d ∈ ae (cubeProb d)
  apply (mem_ae_iff_prob_eq_one hm).mpr
  rw [cubeProb, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hm,
    Set.inter_eq_self_of_subset_left hsub, ho, hc]
  exact hcancel

private lemma levelData_center {p q : Vec d × Vec k → ℝ} (hq : CubeBase q)
    (c : ℝ) (hc : ∀ x ∈ openCube d,
      Real.log (relDensity p x) = Real.log (relDensity q x) + c) :
    ∀ x ∈ openCube d, logRatio p x = logRatio q x := by
  letI : IsProbabilityMeasure (cubeProb d) := (levelData_cube_measure d).1
  have hae : (fun x => Real.log (relDensity p x)) =ᵐ[cubeProb d]
      (fun x => Real.log (relDensity q x) + c) :=
    (levelData_cube_measure d).2.mono hc
  have hi : (∫ x, Real.log (relDensity p x) ∂cubeProb d) =
      (∫ x, Real.log (relDensity q x) ∂cubeProb d) + c := by
    rw [integral_congr_ae hae, integral_add hq.logIntegrable (integrable_const _),
      integral_const, probReal_univ, one_smul]
  intro x hx
  rw [logRatio, logRatio, hi, hc x hx]
  ring

private lemma levelData_ratio_eq (hd : 1 ≤ d) (hk : 1 ≤ k) (h : BodyData K V)
    (ht : 0 < t) (ht' : t < 1)
    (hs : BodyData (shrink t K) (fun x => V (t • x))) :
    ∀ x ∈ openCube d,
      logRatio (fun z : Vec d × Vec k => weighted K V (t • z.1, z.2)) x =
        logRatio (weighted (shrink t K) fun x => V (t • x)) x := by
  obtain ⟨a, ha⟩ := levelData_log_relative hd hk h
  obtain ⟨b, hb⟩ := levelData_log_relative hd hk hs
  refine levelData_center (weighted_spec hd hk hs).2.1 (a - b) ?_
  intro x hx
  change Real.log (relDensity (weighted K V) (t • x)) = _
  rw [ha _ (levelData_smul_open ht ht' hx), hb x hx, levelData_fiber K t hx]
  ring

private lemma levelData_mean_delta {q : Vec d × Vec k → ℝ} (hq : CubeBase q)
    {u : Vec d → ℝ} (he : ∀ x ∈ openCube d, u x = logRatio q x) :
    (∫ x, u x ∂cubeProb d) = 0 ∧ deltaOf u = Delta q := by
  letI : IsProbabilityMeasure (cubeProb d) := (levelData_cube_measure d).1
  have hae : u =ᵐ[cubeProb d] logRatio q := (levelData_cube_measure d).2.mono he
  constructor
  · rw [integral_congr_ae hae]
    simp only [logRatio]
    rw [integral_sub hq.logIntegrable (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  · unfold deltaOf Delta
    refine congrArg (fun a : ℝ => -a) (integral_congr_ae ?_)
    filter_upwards [hae] with x hx
    exact congrArg (fun a : ℝ => score x * a) hx

-- After removing the factor logarithms, only the negative potential and a constant remain.
private lemma levelData_rest [Fintype ι] (hd : 1 ≤ d) (hk : 1 ≤ k)
    (h : BodyData K V) (hP : ProductSections K s E F)
    (hF : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x))
    (ht : 0 < t) (hc : Convex ℝ (box d t⁻¹)) :
    ConcaveOn ℝ (box d t⁻¹) (fun x =>
      logRatio (fun z : Vec d × Vec k => weighted K V (t • z.1, z.2)) x -
        ∑ i, volLog (fun x => F i (t • x)) x) := by
  obtain ⟨a, ha⟩ := levelData_log_relative hd hk h
  obtain ⟨b, hb⟩ := levelData_log_product E
  let p : Vec d × Vec k → ℝ := fun z => weighted K V (t • z.1, z.2)
  let M : ℝ := ∫ x, Real.log (relDensity p x) ∂cubeProb d
  have hv : ConvexOn ℝ (box d t⁻¹) (fun x => V (t • x)) :=
    levelData_potential h hc (fun _ hx => levelData_smul_box ht hx)
  refine (hv.neg.add_const (b + a - M)).congr ?_
  intro x hx
  have htx := levelData_smul_box ht hx
  change -V (t • x) + (b + a - M) =
    Real.log (relDensity (weighted K V) (t • x)) - M -
      ∑ i, Real.log (volume.real (F i (t • x)))
  rw [ha _ htx, hP _ htx, hb (fun i => F i (t • x)) (hF _ htx)]
  ring

end

/-- The body over `tQ`, rescaled to `Q`: all hypotheses, on a cube larger than `Q`. -/
theorem level_data {d k : ℕ} {K : Set (Vec d × Vec k)} {V : Vec d → ℝ} (hd : 1 ≤ d)
    (hk : 1 ≤ k) (h : BodyData K V) (hf : nearness (weighted K V) ≠ ⊤) {ι : Type} [Fintype ι]
    {s : ι → ℕ} {E : Sum' s ≃ₗ[ℝ] Vec k} {F : (i : ι) → Vec d → Set (Vec (s i))}
    (hP : ProductSections K s E F) (hF : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x)) :
    ∃ e : ℝ → ℝ, Tendsto e (𝓝[<] 1) (𝓝 (nearness (weighted K V)).toReal) ∧
      ∀ t : ℝ, 0 < t → t < 1 →
        BodyData (shrink t K) (fun x => V (t • x)) ∧
        ProductSections (shrink t K) s E (fun i x => F i (t • x)) ∧
        (∀ i, MovingBody t⁻¹ (fun x => F i (t • x))) ∧
        ∃ u : Vec d → ℝ, EvenProfile u (e t) t⁻¹ ∧
          ConcaveOn ℝ (box d t⁻¹) (fun x => u x - ∑ i, volLog (fun x => F i (t • x)) x) ∧
          (∀ x ∈ openCube d, u x = logRatio (weighted (shrink t K) fun x => V (t • x)) x) ∧
          deltaOf u = Delta (weighted (shrink t K) fun x => V (t • x)) := by
  obtain ⟨hp, hb, _⟩ := weighted_spec hd hk h
  obtain ⟨e, he, he'⟩ := (restrictBase_tendsto hd hk hp hb hf).2.2.2
  refine ⟨e, he, ?_⟩
  intro t ht ht'
  have hs := levelData_body h ht ht'
  refine ⟨hs, levelData_sections hP ht ht', levelData_moving h hP hF ht, ?_⟩
  let p : Vec d × Vec k → ℝ := fun z => weighted K V (t • z.1, z.2)
  have hr : Regular p t⁻¹ := (restrictBase_regular hd hk hp hb hf ht ht').1
  obtain ⟨he0, hl⟩ := he' t ht ht'
  have heq := levelData_ratio_eq hd hk h ht ht' hs
  obtain ⟨hm, hδ⟩ := levelData_mean_delta (weighted_spec hd hk hs).2.1 heq
  refine ⟨logRatio p, ?_, ?_, heq, hδ⟩
  · exact ⟨hr.one_lt, he0, hr.logRatio_concave, fun x _ => hr.symmetries.1 x, hm, hl⟩
  · exact levelData_rest hd hk h hP hF ht hr.logRatio_concave.1

end CubeMarginal
