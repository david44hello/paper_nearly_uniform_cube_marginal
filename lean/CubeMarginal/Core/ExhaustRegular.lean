-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Core.ExhaustDefs
public import CubeMarginal.Core.LossFinite
public import CubeMarginal.Core.LossIdentity
public import CubeMarginal.Core.LossZero

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace CubeMarginal

variable {d k : ℕ}

open scoped ENNReal

private lemma exhaustRegular_subset (d : ℕ) : openCube d ⊆ cube d := by
  intro x hx i
  exact (hx i).le

private lemma exhaustRegular_cube_box {r : ℝ} (hr : 1 < r) :
    cube d ⊆ box d r := by
  intro x hx i
  exact lt_of_le_of_lt (hx i) hr

private lemma exhaustRegular_meas (d : ℕ) : MeasurableSet (openCube d) := by
  have he : openCube d = ⋂ i : Fin d, {x : Vec d | |x i| < 1} := by
    ext x
    simp [openCube]
  rw [he]
  apply MeasurableSet.iInter
  intro i
  exact (isOpen_lt (continuous_apply i).abs continuous_const).measurableSet

private lemma exhaustRegular_compact (d : ℕ) : IsCompact (cube d) := by
  change IsCompact (LogConcaveEntropy278.verticalCube d 1)
  rw [LogConcaveEntropy278.verticalCube_eq_Icc]
  exact isCompact_Icc

private lemma exhaustRegular_volume_cube (d : ℕ) :
    volume (cube d) = (2 : ℝ≥0∞) ^ d := by
  change volume (LogConcaveEntropy278.verticalCube d 1) = _
  rw [LogConcaveEntropy278.volume_verticalCube d (by norm_num : (0 : ℝ) ≤ 1)]
  norm_num [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2)]

private lemma exhaustRegular_volume_open (d : ℕ) :
    volume (openCube d) = (2 : ℝ≥0∞) ^ d := by
  have he : openCube d = Set.pi Set.univ (fun _ : Fin d => Ioo (-1 : ℝ) 1) := by
    ext x
    simp [openCube, Set.mem_pi, abs_lt]
  rw [he]
  change (Measure.pi (fun _ : Fin d => (volume : Measure ℝ)))
    (Set.pi Set.univ (fun _ : Fin d => Ioo (-1 : ℝ) 1)) = _
  rw [Measure.pi_pi]
  norm_num [Real.volume_Ioo]

private lemma exhaustRegular_prob (d : ℕ) : IsProbabilityMeasure (cubeProb d) := by
  constructor
  rw [cubeProb, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    univ_inter, exhaustRegular_volume_cube, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

private lemma exhaustRegular_ae (d : ℕ) : ∀ᵐ x ∂cubeProb d, x ∈ openCube d := by
  have hmeas : NullMeasurableSet (openCube d) (volume : Measure (Vec d)) :=
    (exhaustRegular_meas d).nullMeasurableSet
  have hfinOpen : volume (openCube d) ≠ ⊤ := by
    rw [exhaustRegular_volume_open]
    finiteness
  have hfinCube : volume (cube d) ≠ ⊤ := by
    rw [exhaustRegular_volume_cube]
    finiteness
  have hdiff : volume (cube d \ openCube d) = 0 := by
    rw [measure_sdiff (exhaustRegular_subset d) hmeas
      (by first | exact hfinOpen | exact hfinCube),
      exhaustRegular_volume_cube, exhaustRegular_volume_open, tsub_self]
  have hz : volume (cube d ∩ (openCube d)ᶜ) = 0 := hdiff
  rw [ae_iff]
  change cubeProb d (openCube d)ᶜ = 0
  rw [cubeProb, Measure.smul_apply,
    Measure.restrict_apply (exhaustRegular_meas d).compl, inter_comm, hz, smul_zero]

open LogConcaveEntropy278 in
private lemma exhaustRegular_integrable {p : Vec d × Vec k → ℝ} (hi : Integrable p)
    (L : (Vec d × Vec k) ≃ₗ[ℝ] (Vec d × Vec k)) :
    Integrable (p ∘ L) := by
  have hl (x : Vec (d + k)) (i : Fin d) :
      (split d k x).1 i = x (finSumFinEquiv (Sum.inl i)) :=
    split_coord x (Sum.inl i)
  have hr (x : Vec (d + k)) (i : Fin k) :
      (split d k x).2 i = x (finSumFinEquiv (Sum.inr i)) :=
    split_coord x (Sum.inr i)
  let e : Vec (d + k) ≃ₗ[ℝ] (Vec d × Vec k) :=
    { toFun := split d k
      invFun := (split d k).symm
      left_inv := (split d k).symm_apply_apply
      right_inv := (split d k).apply_symm_apply
      map_add' := by
        intro x y
        apply Prod.ext
        · funext i
          change (split d k (x + y)).1 i = (split d k x).1 i + (split d k y).1 i
          simp only [hl, Pi.add_apply]
        · funext i
          change (split d k (x + y)).2 i = (split d k x).2 i + (split d k y).2 i
          simp only [hr, Pi.add_apply]
      map_smul' := by
        intro a x
        apply Prod.ext
        · funext i
          change (split d k (a • x)).1 i = a • (split d k x).1 i
          simp only [hl, Pi.smul_apply]
        · funext i
          change (split d k (a • x)).2 i = a • (split d k x).2 i
          simp only [hr, Pi.smul_apply] }
  let A := (e.trans L).trans e.symm
  have hA (x : Vec (d + k)) : split d k (A x) = L (split d k x) :=
    e.apply_symm_apply (L (e x))
  have hi' := (integrable_split_iff p).2 hi
  have ht := (Affine.integrable_transform_iff A.symm 0 (p ∘ split d k)).2 hi'
  apply (integrable_split_iff (p ∘ L)).1
  refine (ht.mul_const |(A.symm : Vec (d + k) →ₗ[ℝ] Vec (d + k)).det|).congr ?_
  refine Eventually.of_forall fun x => ?_
  change p (split d k (A (x - 0))) /
      |(A.symm : Vec (d + k) →ₗ[ℝ] Vec (d + k)).det| *
      |(A.symm : Vec (d + k) →ₗ[ℝ] Vec (d + k)).det| =
    p (L (split d k x))
  rw [sub_zero, hA, div_mul_cancel₀ _ (Affine.abs_det_ne_zero A.symm)]

private lemma exhaustRegular_scaled {p : Vec d × Vec k → ℝ}
    (hp : EvenLogConcaveDensity p) (hb : CubeBase p) {s : ℝ}
    (h0 : 0 < s) (h1 : s < 1) :
    Regular (fun z : Vec d × Vec k => p (s • z.1, z.2)) s⁻¹ := by
  let L : (Vec d × Vec k) ≃ₗ[ℝ] (Vec d × Vec k) :=
    { toFun := fun z => (s • z.1, z.2)
      invFun := fun z => (s⁻¹ • z.1, z.2)
      left_inv := by
        intro z
        apply Prod.ext
        · change s⁻¹ • (s • z.1) = z.1
          rw [smul_smul, inv_mul_cancel₀ h0.ne', one_smul]
        · rfl
      right_inv := by
        intro z
        apply Prod.ext
        · change s • (s⁻¹ • z.1) = z.1
          rw [smul_smul, mul_inv_cancel₀ h0.ne', one_smul]
        · rfl
      map_add' := by
        intro x y
        exact Prod.ext (smul_add s x.1 y.1) rfl
      map_smul' := by
        intro a x
        exact Prod.ext (smul_comm s a x.1) rfl }
  have hi : Integrable p := by
    by_contra h
    have hm := hp.mass
    rw [integral_undef h] at hm
    exact zero_ne_one hm
  change Regular (p ∘ L) s⁻¹
  refine ⟨?_, fun z => hp.nonneg (L z), ?_, ?_, ?_,
    exhaustRegular_integrable hi L, ?_⟩
  · rw [← one_div]
    exact (lt_div_iff₀ h0).2 (by simpa using h1)
  · exact hp.measurable.comp L.toContinuousLinearEquiv.continuous.measurable
  · intro x y t ht ht'
    simp only [Function.comp_apply, map_add, map_smul]
    exact hp.logConcave (L x) (L y) t ht ht'
  · intro z
    simp only [Function.comp_apply, map_neg, hp.even]
  · intro x hx
    change 0 < marginal p (s • x)
    apply hb.positive
    intro i
    change |s * x i| < 1
    rw [abs_mul, abs_of_pos h0]
    calc
      s * |x i| < s * s⁻¹ := mul_lt_mul_of_pos_left (hx i) h0
      _ = 1 := mul_inv_cancel₀ h0.ne'

private lemma exhaustRegular_convex (d k : ℕ) :
    Convex ℝ (openCube d ×ˢ (univ : Set (Vec k))) := by
  intro x hx y hy a b ha hb hab
  refine ⟨?_, mem_univ _⟩
  intro i
  apply abs_lt.mpr
  have hc : Convex ℝ (Ioo (-1 : ℝ) 1) := convex_Ioo _ _
  exact hc (abs_lt.mp (hx.1 i)) (abs_lt.mp (hy.1 i)) ha hb hab

private lemma exhaustRegular_indicator {q : Vec d × Vec k → ℝ}
    {S : Set (Vec d × Vec k)} (hc : LogConcave q) (hS : Convex ℝ S)
    (hn : ∀ z, 0 ≤ S.indicator q z) : LogConcave (S.indicator q) := by
  intro x y t ht ht'
  by_cases hx : x ∈ S
  · by_cases hy : y ∈ S
    · have hm := hS hx hy (sub_nonneg.mpr ht'.le) ht.le (sub_add_cancel 1 t)
      rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hm]
      exact hc x y t ht ht'
    · rw [indicator_of_notMem hy, Real.zero_rpow ht.ne', mul_zero]
      exact hn _
  · rw [indicator_of_notMem hx, Real.zero_rpow (sub_pos.mpr ht').ne', zero_mul]
    exact hn _

private lemma exhaustRegular_mass {q g : Vec d × Vec k → ℝ} {r : ℝ}
    (hq : Regular q r) (hi : Integrable g (volume.prod volume))
    (hn : ∀ z, 0 ≤ g z)
    (he : ∀ x ∈ openCube d, ∀ y, g (x, y) = q (x, y)) :
    0 < ∫ z, g z := by
  have hmi : Integrable (marginal g) := by
    first
    | exact hi.integral_prod_left
    | exact hi.integral_prod_right
  have hmn : ∀ x, 0 ≤ marginal g x := by
    intro x
    exact integral_nonneg (fun y => hn (x, y))
  have hsub : openCube d ⊆ Function.support (marginal g) := by
    intro x hx
    have he' : marginal g x = marginal q x := by
      unfold marginal
      exact integral_congr_ae (Eventually.of_forall (he x hx))
    have hx' := exhaustRegular_cube_box hq.one_lt (exhaustRegular_subset d hx)
    change marginal g x ≠ 0
    rw [he']
    exact (hq.positive x hx').ne'
  change 0 < ∫ z, g z ∂volume.prod volume
  rw [integral_prod g hi]
  change 0 < ∫ x, marginal g x
  rw [integral_pos_iff_support_of_nonneg hmn hmi]
  refine lt_of_lt_of_le ?_ (measure_mono hsub)
  rw [exhaustRegular_volume_open]
  positivity

private lemma exhaustRegular_normalize {g : Vec d × Vec k → ℝ}
    (hn : ∀ z, 0 ≤ g z) (hg : Measurable g) (hc : LogConcave g)
    (he : ∀ z, g (-z) = g z) (hm : 0 < ∫ z, g z) :
    EvenLogConcaveDensity (fun z => g z / ∫ w, g w) := by
  refine ⟨fun z => div_nonneg (hn z) hm.le, hg.div measurable_const, ?_, ?_, ?_⟩
  · intro x y t ht ht'
    rw [Real.div_rpow (hn x) hm.le, Real.div_rpow (hn y) hm.le,
      div_mul_div_comm, ← Real.rpow_add hm, sub_add_cancel, Real.rpow_one]
    exact div_le_div_of_nonneg_right (hc x y t ht ht') hm.le
  · intro z
    rw [he z]
  · simp only [div_eq_mul_inv, integral_mul_const]
    exact mul_inv_cancel₀ hm.ne'

private lemma exhaustRegular_log_integrable {q : Vec d × Vec k → ℝ} {r : ℝ}
    (hq : Regular q r) :
    Integrable (fun x => Real.log (relDensity q x)) (cubeProb d) := by
  let m := ∫ x, Real.log (relDensity q x) ∂cubeProb d
  have he : (fun x => Real.log (relDensity q x)) =
      (fun x => logRatio q x + m) := by
    funext x
    exact (sub_add_cancel (Real.log (relDensity q x)) m).symm
  have hcont : ContinuousOn (fun x => Real.log (relDensity q x)) (cube d) := by
    rw [he]
    exact (hq.logRatio_continuous.mono
      (exhaustRegular_cube_box hq.one_lt)).add continuousOn_const
  have hi : Integrable (fun x => Real.log (relDensity q x))
      (volume.restrict (cube d)) :=
    hcont.integrableOn_compact (exhaustRegular_compact d)
  unfold cubeProb
  exact hi.smul_measure (by simp)

private lemma exhaustRegular_nearness {q f : Vec d × Vec k → ℝ} {r : ℝ}
    (hq : Regular q r)
    (he : ∀ x ∈ openCube d, logRatio f x = logRatio q x) :
    nearness f ≠ ⊤ := by
  have hcont : ContinuousOn (fun x => -logRatio q x) (cube d) :=
    (hq.logRatio_continuous.mono (exhaustRegular_cube_box hq.one_lt)).neg
  obtain ⟨C, hC⟩ :=
    ((exhaustRegular_compact d).image_of_continuousOn hcont).bddAbove
  apply ne_of_lt
  refine lt_of_le_of_lt (b := (C : EReal)) ?_ (by simp)
  unfold nearness
  refine iSup_le fun x => iSup_le fun hx => ?_
  rw [he x hx]
  have hle : -logRatio q x ≤ C :=
    hC ⟨x, exhaustRegular_subset d hx, rfl⟩
  exact_mod_cast hle

private lemma exhaustRegular_profiles {q f : Vec d × Vec k → ℝ} {r c : ℝ}
    (hq : Regular q r) (hc : 0 < c)
    (hval : ∀ x ∈ openCube d, ∀ y, f (x, y) = q (x, y) / c)
    (hs : ∀ x, x ∉ cube d → marginal f x = 0) :
    CubeBase f ∧ nearness f ≠ ⊤ ∧
      (∀ x ∈ openCube d, logRatio f x = logRatio q x) ∧
      ∀ x ∈ openCube d, fiber f x = fiber q x := by
  letI : IsProbabilityMeasure (cubeProb d) := exhaustRegular_prob d
  have hp (x : Vec d) (hx : x ∈ openCube d) : 0 < marginal q x :=
    hq.positive x (exhaustRegular_cube_box hq.one_lt (exhaustRegular_subset d hx))
  have hm (x : Vec d) (hx : x ∈ openCube d) :
      marginal f x = marginal q x / c := by
    unfold marginal
    calc
      (∫ y, f (x, y)) = ∫ y, q (x, y) / c :=
        integral_congr_ae (Eventually.of_forall (hval x hx))
      _ = (∫ y, q (x, y)) / c := by
        simp only [div_eq_mul_inv, integral_mul_const]
  have hpos (x : Vec d) (hx : x ∈ openCube d) : 0 < marginal f x := by
    rw [hm x hx]
    exact div_pos (hp x hx) hc
  have hlog (x : Vec d) (hx : x ∈ openCube d) :
      Real.log (relDensity f x) = Real.log (relDensity q x) - Real.log c := by
    have hne : (2 : ℝ) ^ d * marginal q x ≠ 0 :=
      (mul_pos (by positivity) (hp x hx)).ne'
    unfold relDensity
    rw [hm x hx, ← mul_div_assoc, Real.log_div hne hc.ne']
  have hae : (fun x => Real.log (relDensity f x)) =ᵐ[cubeProb d]
      (fun x => Real.log (relDensity q x) - Real.log c) :=
    (exhaustRegular_ae d).mono (fun x hx => hlog x hx)
  have hi := exhaustRegular_log_integrable hq
  have hi' : Integrable (fun x => Real.log (relDensity f x)) (cubeProb d) :=
    (hi.sub (integrable_const (Real.log c))).congr hae.symm
  have hr (x : Vec d) (hx : x ∈ openCube d) :
      logRatio f x = logRatio q x := by
    unfold logRatio
    rw [hlog x hx, integral_congr_ae hae,
      integral_sub hi (integrable_const (Real.log c))]
    simp [integral_const] <;> ring
  refine ⟨⟨Eventually.of_forall hs, hpos, hi'⟩,
    exhaustRegular_nearness hq hr, hr, ?_⟩
  intro x hx
  funext y
  rw [fiber, fiber, hval x hx y, hm x hx]
  field_simp [hc.ne', (hp x hx).ne'] <;> ring

/-- For `0 < s < 1` the unrestricted rescaled function is regular on the cube of half side
`1/s`, and it has the same `u` and the same sections as the restricted law. -/
theorem restrictBase_regular {p : Vec d × Vec k → ℝ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hp : EvenLogConcaveDensity p) (hb : CubeBase p) (hf : nearness p ≠ ⊤) {s : ℝ}
    (h0 : 0 < s) (h1 : s < 1) :
    Regular (fun z : Vec d × Vec k => p (s • z.1, z.2)) s⁻¹ ∧
      EvenLogConcaveDensity (restrictBase s p) ∧ CubeBase (restrictBase s p) ∧
      nearness (restrictBase s p) ≠ ⊤ ∧
      (∀ x ∈ openCube d, logRatio (restrictBase s p) x =
        logRatio (fun z : Vec d × Vec k => p (s • z.1, z.2)) x) ∧
      ∀ x ∈ openCube d, fiber (restrictBase s p) x =
        fiber (fun z : Vec d × Vec k => p (s • z.1, z.2)) x := by
  let q : Vec d × Vec k → ℝ := fun z => p (s • z.1, z.2)
  let S := openCube d ×ˢ (univ : Set (Vec k))
  let g := S.indicator q
  have hq : Regular q s⁻¹ := exhaustRegular_scaled hp hb h0 h1
  have hS : MeasurableSet S :=
    (exhaustRegular_meas d).prod MeasurableSet.univ
  have hi : Integrable g (volume.prod volume) :=
    hq.integrable.indicator hS
  have hn (z : Vec d × Vec k) : 0 ≤ g z := by
    by_cases hz : z ∈ S
    · change 0 ≤ S.indicator q z
      rw [indicator_of_mem hz]
      exact hq.nonneg z
    · change 0 ≤ S.indicator q z
      rw [indicator_of_notMem hz]
  have hg (x : Vec d) (hx : x ∈ openCube d) (y : Vec k) :
      g (x, y) = q (x, y) :=
    indicator_of_mem (show (x, y) ∈ S from ⟨hx, mem_univ _⟩) q
  have hm : 0 < ∫ z, g z := exhaustRegular_mass hq hi hn hg
  have hc : LogConcave g :=
    exhaustRegular_indicator hq.logConcave (exhaustRegular_convex d k) hn
  have heven (z : Vec d × Vec k) : g (-z) = g z := by
    have hneg : -z ∈ S ↔ z ∈ S := by
      change ((∀ i, |-(z.1 i)| < 1) ∧ -z.2 ∈ (univ : Set (Vec k))) ↔
        ((∀ i, |z.1 i| < 1) ∧ z.2 ∈ (univ : Set (Vec k)))
      simp only [abs_neg, mem_univ]
    change S.indicator q (-z) = S.indicator q z
    by_cases hz : z ∈ S
    · rw [indicator_of_mem (hneg.mpr hz), indicator_of_mem hz, hq.even]
    · rw [indicator_of_notMem (mt hneg.mp hz), indicator_of_notMem hz]
  have hnorm : restrictBase s p = (fun z => g z / ∫ w, g w) := by
    have he : (∫ w, g w) = ∫ w in S, q w := integral_indicator hS
    rw [he]
    rfl
  rw [hnorm]
  refine ⟨hq, exhaustRegular_normalize hn (hq.measurable.indicator hS) hc heven hm,
    exhaustRegular_profiles hq hm ?_ ?_⟩
  · intro x hx y
    rw [hg x hx y]
  · intro x hx
    have hz (y : Vec k) : g (x, y) = 0 := by
      have hnot : (x, y) ∉ S := fun h => hx (exhaustRegular_subset d h.1)
      exact indicator_of_notMem hnot q
    unfold marginal
    simp [hz]

end CubeMarginal
