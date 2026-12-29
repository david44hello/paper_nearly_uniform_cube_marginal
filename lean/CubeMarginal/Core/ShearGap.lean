-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.GapProduct
public import CubeMarginal.Core.BodiesLaw

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

private lemma shearGap_ae_openCube {d k : ℕ} (hc : IsCompact (cube d)) :
    ∀ᵐ z : Vec d × Vec k, z.1 ∈ cube d → z.1 ∈ openCube d := by
  have hclosed : cube d = Set.pi univ (fun _ : Fin d => Icc (-1 : ℝ) 1) := by
    apply Set.ext
    intro x
    rw [Set.mem_pi]
    constructor
    · intro hx i _
      exact abs_le.mp (hx i)
    · intro hx i
      exact abs_le.mpr (hx i (mem_univ i))
  have hopen : openCube d = Set.pi univ (fun _ : Fin d => Ioo (-1 : ℝ) 1) := by
    ext x
    simp [openCube, Set.mem_pi, abs_lt]
  have hm : MeasurableSet (openCube d) := by
    rw [hopen]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hsub : openCube d ⊆ cube d := by
    intro x hx i
    exact (hx i).le
  have hv : volume (cube d) = volume (openCube d) := by
    rw [hclosed, hopen]
    change Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) _ =
      Measure.pi (fun _ : Fin d => (volume : Measure ℝ)) _
    rw [Measure.pi_pi, Measure.pi_pi]
    simp only [Real.volume_Icc, Real.volume_Ioo]
  have hfin : volume (openCube d) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono hsub) hc.measure_lt_top).ne
  have hboundary : volume (cube d \ openCube d) = 0 := by
    rw [measure_diff hsub hm.nullMeasurableSet hfin, hv, tsub_self]
  have hnull : volume ((cube d \ openCube d) ×ˢ (univ : Set (Vec k))) = 0 := by
    change ((volume : Measure (Vec d)).prod (volume : Measure (Vec k))) _ = 0
    rw [Measure.prod_prod, hboundary, zero_mul]
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro z hz
  change ¬ (z.1 ∈ cube d → z.1 ∈ openCube d) at hz
  exact ⟨not_imp.mp hz, mem_univ _⟩

private lemma shearGap_weighted {d k : ℕ} {K : Set (Vec d × Vec k)}
    {V : Vec d → ℝ} (h : BodyData K V)
    (hV : ∃ c : ℝ, ∀ x ∈ openCube d, V x = c) :
    weighted K V =ᵐ[volume] unif K := by
  obtain ⟨c, hc⟩ := hV
  have hcompact : IsCompact (cube d) := by
    rw [← h.projection]
    exact h.body.compact.image continuous_fst
  have hr : rawWeight K V =ᵐ[volume] K.indicator (fun _ => Real.exp (-c)) := by
    filter_upwards [shearGap_ae_openCube (k := k) hcompact] with z hz
    by_cases hzk : z ∈ K
    · have hx : z.1 ∈ cube d := by
        rw [← h.projection]
        exact ⟨z, hzk, rfl⟩
      have hxo := hz hx
      simp [rawWeight, Set.indicator, hzk, hxo, hc z.1 hxo]
    · simp [rawWeight, Set.indicator, hzk]
  have hmass : (∫ z, rawWeight K V z) = volume.real K * Real.exp (-c) := by
    rw [integral_congr_ae hr, integral_indicator h.body.compact.measurableSet,
      setIntegral_const, smul_eq_mul]
  filter_upwards [hr] with z hz
  unfold weighted unif
  rw [hz, hmass]
  by_cases hzk : z ∈ K
  · rw [Set.indicator_of_mem hzk, Set.indicator_of_mem hzk, div_eq_mul_inv,
      mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _), one_mul]
  · simp [Set.indicator, hzk]

private lemma shearGap_congr {d k : ℕ} {p q : Vec d × Vec k → ℝ}
    (hpq : p =ᵐ[volume] q) : jointGap p = jointGap q := by
  have he : entropy p = entropy q := by
    unfold entropy
    congr 1
    apply integral_congr_ae
    filter_upwards [hpq] with z hz
    simp only [hz]
  have hm : jointMean p = jointMean q := by
    funext i
    unfold jointMean
    apply integral_congr_ae
    filter_upwards [hpq] with z hz
    simp only [hz]
  have hcov : jointCov p = jointCov q := by
    apply Matrix.ext
    intro i j
    simp only [jointCov, Matrix.of_apply, hm]
    apply integral_congr_ae
    filter_upwards [hpq] with z hz
    simp only [hz]
  unfold jointGap
  rw [he, hcov]

private def shearGap_equiv {d k : ℕ} {ι : Type} {s : ι → ℕ}
    (E : Sum' s ≃ₗ[ℝ] Vec k) (L : Vec d →ₗ[ℝ] Vec k) :
    (Vec d × Sum' s) ≃ₗ[ℝ] (Vec d × Vec k) where
  toFun z := (z.1, E z.2 + L z.1)
  invFun z := (z.1, E.symm (z.2 - L z.1))
  left_inv z := by
    change (z.1, E.symm (E z.2 + L z.1 - L z.1)) = z
    rw [add_sub_cancel_right, E.symm_apply_apply]
  right_inv z := by
    change (z.1, E (E.symm (z.2 - L z.1)) + L z.1) = z
    rw [E.apply_symm_apply, sub_add_cancel]
  map_add' a b := by
    apply Prod.ext
    · rfl
    · change E (a.2 + b.2) + L (a.1 + b.1) =
        (E a.2 + L a.1) + (E b.2 + L b.1)
      rw [map_add, map_add]
      abel
  map_smul' a z := by
    apply Prod.ext
    · rfl
    · change E (a • z.2) + L (a • z.1) = a • (E z.2 + L z.1)
      rw [map_smul, map_smul, smul_add]

private lemma shearGap_fill {ι : Type} {s : ι → ℕ}
    (A : (i : ι) → Set (Vec (s i))) (hne : ∀ i, (A i).Nonempty)
    (i : ι) {y : Vec (s i)} (hy : y ∈ A i) :
    ∃ w : Sum' s, (∀ j, w j ∈ A j) ∧ w i = y := by
  classical
  let u : Sum' s := fun j => Classical.choose (hne j)
  have hu : ∀ j, u j ∈ A j := fun j => Classical.choose_spec (hne j)
  refine ⟨Function.update u i y, ?_, by simp⟩
  intro j
  by_cases hji : j = i
  · subst j
    simpa using hy
  · rw [Function.update_of_ne hji]
    exact hu j

private lemma shearGap_translate {ι : Type} {s : ι → ℕ}
    (A B : (i : ι) → Set (Vec (s i))) (v : Sum' s)
    (ha : ∀ i, (A i).Nonempty) (hb : ∀ i, (B i).Nonempty)
    (hw : ∀ w : Sum' s, (∀ j, w j ∈ A j) ↔ ∀ j, (w - v) j ∈ B j)
    (i : ι) :
    A i = (fun y => y + v i) '' B i := by
  apply Set.ext
  intro y
  constructor
  · intro hy
    obtain ⟨w, hwA, hwi⟩ := shearGap_fill A ha i hy
    refine ⟨(w - v) i, (hw w).mp hwA i, ?_⟩
    change w i - v i + v i = y
    rw [sub_add_cancel, hwi]
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, hwB, hwi⟩ := shearGap_fill B hb i hz
    have hmem : ∀ j, (w + v) j ∈ A j := by
      apply (hw (w + v)).mpr
      rw [add_sub_cancel_right]
      exact hwB
    change z + v i ∈ A i
    rw [← hwi]
    exact hmem i

/-- The equality case: a constant potential and a product after a shear. -/
theorem shear_gap {d k : ℕ} {K : Set (Vec d × Vec k)} {V : Vec d → ℝ} (hd : 1 ≤ d)
    (hk : 1 ≤ k) (h : BodyData K V) {ι : Type} [Fintype ι] {s : ι → ℕ}
    {E : Sum' s ≃ₗ[ℝ] Vec k} {F : (i : ι) → Vec d → Set (Vec (s i))}
    (hP : ProductSections K s E F) (hF : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x))
    (hV : ∃ c : ℝ, ∀ x ∈ openCube d, V x = c) (hK : ShearProduct K) :
    jointGap (weighted K V) = ∑ i, bodyGap (F i 0) ∧
      ∀ x ∈ openCube d, ∀ i, ∃ c : Vec (s i), F i x = (fun y => y + c) '' F i 0 := by
  obtain ⟨L, B, hK⟩ := hK
  have h0 : (0 : Vec d) ∈ openCube d := by
    intro i
    simp
  have hsec : ∀ x ∈ openCube d, ∀ w : Sum' s,
      (∀ i, w i ∈ F i x) ↔ E w - L x ∈ B := by
    intro x hx w
    have hxc : x ∈ cube d := fun i => (hx i).le
    have hw : E w ∈ fiberSet K x ↔ ∀ i, w i ∈ F i x := by
      rw [hP x hx]
      constructor
      · rintro ⟨u, hu, he⟩
        have huw : u = w := E.injective he
        subst u
        exact hu
      · intro hu
        exact ⟨w, hu, rfl⟩
    rw [← hw]
    change (x, E w) ∈ K ↔ E w - L x ∈ B
    rw [hK]
    exact ⟨fun hy => hy.2, fun hy => ⟨hxc, hy⟩⟩
  have hzero (w : Sum' s) : (∀ i, w i ∈ F i 0) ↔ E w ∈ B := by
    simpa only [map_zero, sub_zero] using hsec 0 h0 w
  constructor
  · let T := shearGap_equiv E L
    have him : K = T '' {w | w.1 ∈ cube d ∧ ∀ i, w.2 i ∈ F i 0} := by
      rw [hK]
      apply Set.ext
      intro z
      constructor
      · intro hz
        refine ⟨T.symm z, ?_, T.apply_symm_apply z⟩
        change z.1 ∈ cube d ∧ ∀ i, E.symm (z.2 - L z.1) i ∈ F i 0
        refine ⟨hz.1, (hzero _).mpr ?_⟩
        rw [E.apply_symm_apply]
        exact hz.2
      · rintro ⟨w, hw, rfl⟩
        change w.1 ∈ cube d ∧ E w.2 + L w.1 - L w.1 ∈ B
        rw [add_sub_cancel_right]
        exact ⟨hw.1, (hzero w.2).mp hw.2⟩
    calc
      jointGap (weighted K V) = jointGap (unif K) :=
        shearGap_congr (shearGap_weighted h hV)
      _ = ∑ i, bodyGap (F i 0) := by
        rw [him]
        exact jointGap_image T (R := fun i => F i 0) (hF 0 h0)
  · intro x hx i
    refine ⟨E.symm (L x) i, ?_⟩
    refine shearGap_translate (fun j => F j x) (fun j => F j 0) (E.symm (L x))
      (fun j => (hF x hx j).interior_nonempty.mono interior_subset)
      (fun j => (hF 0 h0 j).interior_nonempty.mono interior_subset) ?_ i
    intro w
    rw [hsec x hx w, hzero (w - E.symm (L x)), map_sub, E.apply_symm_apply]

end CubeMarginal
