-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Core.FiberMarginal
public import CubeMarginal.Core.FiberLaw
public import CubeMarginal.Core.FiberContinuity
public import LogConcaveEntropy278.LogConcave

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CubeMarginal

variable {d k : ℕ} {p : Vec d × Vec k → ℝ}

open LogConcaveEntropy278 (Law densityMeasure densityMeasure_ac gaussianEntropy)
open LogConcaveEntropy278.Affine (FiniteSecondMoments law_of_bounded_finiteSecondMoments
  law_prod_of_ae_bounded_finiteSecondMoments cov_posDef entropy_le_gaussian)
open ProbabilityTheory (variance variance_nonneg ae_eq_integral_of_variance_eq_zero
  variance_fun_sum covariance covariance_comm covariance_eq_sub
  covariance_const_mul_left covariance_const_mul_right)
open scoped Matrix

private lemma lossFinite_haar (d k : ℕ) :
    Measure.IsAddHaarMeasure (volume : Measure (Vec d × Vec k)) := by
  rw [Measure.volume_eq_prod]
  infer_instance

private lemma lossFinite_midpoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hc : LogConcave f) (x y : E) :
    Real.sqrt (f x) * Real.sqrt (f y) ≤ f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
  have h := hc x y (1 / 2) (by norm_num) (by norm_num)
  simpa only [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] using h

theorem lossFinite_peak {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hn : ∀ z, 0 ≤ f z) (hc : LogConcave f)
    (he : ∀ z, f (-z) = f z) (z : E) :
    f z ≤ f 0 := by
  have h := lossFinite_midpoint hc z (-z)
  rwa [he, smul_neg, add_neg_cancel, Real.mul_self_sqrt (hn z)] at h

theorem lossFinite_integrable (hp : EvenLogConcaveDensity p) :
    Integrable p :=
  Integrable.of_integral_ne_zero (hp.mass.trans_ne one_ne_zero)

private lemma lossFinite_support (hp : EvenLogConcaveDensity p) :
    0 < volume (Function.support p) := by
  rw [← integral_pos_iff_support_of_nonneg hp.nonneg (lossFinite_integrable hp), hp.mass]
  exact zero_lt_one

theorem lossFinite_zero_pos (hp : EvenLogConcaveDensity p) :
    0 < p 0 := by
  obtain ⟨z, hz⟩ := nonempty_of_measure_ne_zero (lossFinite_support hp).ne'
  have hz' : p z ≠ 0 := hz
  exact ((hp.nonneg z).lt_of_ne' hz').trans_le
    (lossFinite_peak hp.nonneg hp.logConcave hp.even z)

private lemma lossFinite_convex_level (hp : EvenLogConcaveDensity p)
    {s : ℝ} (hs : 0 < s) :
    Convex ℝ {z | s ≤ p z} := by
  intro x hx y hy a b ha hb hab
  change s ≤ p x at hx
  change s ≤ p y at hy
  change s ≤ p (a • x + b • y)
  rcases ha.eq_or_lt with h | ha
  · subst a
    rw [zero_add] at hab
    simpa only [hab, zero_smul, one_smul, zero_add] using hy
  rcases hb.eq_or_lt with h | hb
  · subst b
    rw [add_zero] at hab
    simpa only [hab, zero_smul, one_smul, add_zero] using hx
  have h := hp.logConcave x y b hb (by linarith)
  rw [show 1 - b = a by linarith] at h
  refine le_trans ?_ h
  calc
    s = s ^ a * s ^ b := by rw [← Real.rpow_add hs, hab, Real.rpow_one]
    _ ≤ p x ^ a * p y ^ b :=
      mul_le_mul (Real.rpow_le_rpow hs.le hx ha.le)
        (Real.rpow_le_rpow hs.le hy hb.le)
        (Real.rpow_nonneg hs.le _) (Real.rpow_nonneg (hp.nonneg x) _)

-- A positive superlevel of sufficiently small height has positive volume.
-- Its convexity and finite volume give the required bound on higher levels.
theorem lossFinite_level (hp : EvenLogConcaveDensity p)
    {t : ℝ} (ht : 0 < t) :
    ∃ C : ℝ, ∀ z, t ≤ p z → ‖z‖ ≤ C := by
  letI := lossFinite_haar d k
  have hsub : Function.support p ⊆
      ⋃ n : ℕ, {z | (1 : ℝ) / ((n : ℝ) + 1) ≤ p z} := by
    intro z hz
    have hz' : p z ≠ 0 := hz
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt ((hp.nonneg z).lt_of_ne' hz')
    exact mem_iUnion.mpr ⟨n, hn.le⟩
  have hU := (lossFinite_support hp).trans_le (measure_mono hsub)
  obtain ⟨n, hn⟩ := exists_measure_pos_of_not_measure_iUnion_null hU.ne'
  let s : ℝ := min t (1 / ((n : ℝ) + 1))
  have hs : 0 < s := lt_min ht (by positivity)
  have hv : 0 < volume {z | s ≤ p z} := by
    refine hn.trans_le (measure_mono ?_)
    intro z hz
    exact (min_le_right t _).trans hz
  have hc := lossFinite_convex_level hp hs
  have hint := (hc.addHaar_pos_iff_interior_nonempty (μ := volume)).mp hv
  have hb := (Measure.isBounded_iff_measure_ne_top_of_convex volume hc hint).mpr
    ((lossFinite_integrable hp).measure_ge_lt_top hs).ne
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  exact ⟨C, fun z hz => hC z ((min_le_left t _).trans hz)⟩

private lemma lossFinite_radial (hp : EvenLogConcaveDensity p)
    {z : Vec d × Vec k} (hz : 0 < p z) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    0 < p (r • z) ∧
      Real.log (p 0) - r * (Real.log (p 0) - Real.log (p z)) ≤
        Real.log (p (r • z)) := by
  have h0 := lossFinite_zero_pos hp
  have h := hp.logConcave 0 z r hr hr'
  rw [smul_zero, zero_add] at h
  have ha := Real.rpow_pos_of_pos h0 (1 - r)
  have hb := Real.rpow_pos_of_pos hz r
  refine ⟨(mul_pos ha hb).trans_le h, ?_⟩
  have hl := Real.log_le_log (mul_pos ha hb) h
  rw [Real.log_mul ha.ne' hb.ne', Real.log_rpow h0, Real.log_rpow hz] at hl
  linarith only [hl]

theorem lossFinite_norm_bound (hp : EvenLogConcaveDensity p)
    {C : ℝ} (hC : ∀ z, p 0 / Real.exp 1 ≤ p z → ‖z‖ ≤ C)
    {z : Vec d × Vec k} (hz : 0 < p z) :
    ‖z‖ ≤ C * (2 + (Real.log (p 0) - Real.log (p z))) := by
  let t := Real.log (p 0) - Real.log (p z)
  have ht : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log hz
    (lossFinite_peak hp.nonneg hp.logConcave hp.even z))
  have ht' : 0 < 2 + t := by positivity
  let r := (2 + t)⁻¹
  have hr : 0 < r := inv_pos.mpr ht'
  have hr' : r < 1 := inv_lt_one_of_one_lt₀ (by linarith only [ht])
  have hrt : r * t ≤ 1 := by
    change (2 + t)⁻¹ * t ≤ 1
    rw [← div_eq_inv_mul, div_le_one ht']
    linarith
  obtain ⟨hy, hlog⟩ := lossFinite_radial hp hz hr hr'
  have hlevel := Real.exp_le_exp.mpr
    ((sub_le_sub_left hrt (Real.log (p 0))).trans hlog)
  rw [Real.exp_sub, Real.exp_log (lossFinite_zero_pos hp), Real.exp_log hy] at hlevel
  have hnorm := hC (r • z) hlevel
  rw [norm_smul, Real.norm_of_nonneg hr.le] at hnorm
  apply (div_le_iff₀ ht').mp
  rw [div_eq_inv_mul]
  exact hnorm

private lemma lossFinite_drop_sq (hp : EvenLogConcaveDensity p)
    {z : Vec d × Vec k} (hz : 0 < p z) :
    (2 + (Real.log (p 0) - Real.log (p z))) ^ 2 * p z ≤
      4 ^ 2 * p ((1 / 2 : ℝ) • z) := by
  let t := Real.log (p 0) - Real.log (p z)
  have ht : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log hz
    (lossFinite_peak hp.nonneg hp.logConcave hp.even z))
  have hpoly : (2 + t) ^ 2 ≤ 4 ^ 2 * Real.exp (t / 2) := by
    have h : 2 + t ≤ 4 * Real.exp (t / 4) := by
      linarith only [Real.add_one_le_exp (t / 4)]
    have he : Real.exp (t / 4) ^ 2 = Real.exp (t / 2) := by
      rw [sq, ← Real.exp_add, show t / 4 + t / 4 = t / 2 by ring]
    rw [← he, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h 2
  obtain ⟨hy, hlog⟩ := lossFinite_radial hp hz
    (r := 1 / 2) (by norm_num) (by norm_num)
  have hmid : Real.exp (t / 2) * p z ≤ p ((1 / 2 : ℝ) • z) := by
    have he : t / 2 + Real.log (p z) ≤ Real.log (p ((1 / 2 : ℝ) • z)) := by
      dsimp only [t]
      linarith only [hlog]
    have h := Real.exp_le_exp.mpr he
    rwa [Real.exp_add, Real.exp_log hz, Real.exp_log hy] at h
  refine (mul_le_mul_of_nonneg_right hpoly hz.le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hmid (sq_nonneg _)

private lemma lossFinite_coord_continuous (i : Fin d ⊕ Fin k) :
    Continuous (fun z : Vec d × Vec k => jointCoord z i) := by
  cases i <;> simp only [jointCoord, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

private lemma lossFinite_coord_le (z : Vec d × Vec k) (i : Fin d ⊕ Fin k) :
    |jointCoord z i| ≤ ‖z‖ := by
  cases i with
  | inl i =>
    simpa only [jointCoord, Sum.elim_inl, Real.norm_eq_abs] using
      (norm_le_pi_norm z.1 i).trans (norm_fst_le z)
  | inr i =>
    simpa only [jointCoord, Sum.elim_inr, Real.norm_eq_abs] using
      (norm_le_pi_norm z.2 i).trans (norm_snd_le z)

-- The dilated density absorbs the polynomial factor in each second moment.
private lemma lossFinite_jointMoment (hp : EvenLogConcaveDensity p)
    (i : Fin d ⊕ Fin k) :
    Integrable (fun z => jointCoord z i ^ 2 * p z) (volume.prod volume) := by
  letI := lossFinite_haar d k
  have h0 := lossFinite_zero_pos hp
  obtain ⟨C, hC⟩ := lossFinite_level hp (t := p 0 / Real.exp 1) (by positivity)
  have hmid := (lossFinite_integrable hp).comp_smul (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hmeas : Measurable (fun z : Vec d × Vec k => jointCoord z i ^ 2 * p z) :=
    ((lossFinite_coord_continuous i).pow 2).measurable.mul hp.measurable
  refine (hmid.const_mul (C ^ 2 * 4 ^ 2)).mono' hmeas.aestronglyMeasurable ?_
  filter_upwards with z
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp.nonneg z))]
  rcases (hp.nonneg z).eq_or_lt with hz | hz
  · rw [← hz, mul_zero]
    exact mul_nonneg (by positivity) (hp.nonneg _)
  have hcoord := (lossFinite_coord_le z i).trans (lossFinite_norm_bound hp hC hz)
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcoord 2
  rw [sq_abs, mul_pow] at hsq
  refine (mul_le_mul_of_nonneg_right hsq hz.le).trans ?_
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (lossFinite_drop_sq hp hz) (sq_nonneg _)

private lemma lossFinite_jointLaw (hp : EvenLogConcaveDensity p) :
    Law (volume.prod volume) p := by
  exact law_prod_of_ae_bounded_finiteSecondMoments hp.nonneg hp.mass
    (Filter.Eventually.of_forall (lossFinite_peak hp.nonneg hp.logConcave hp.even))
    (fun i => lossFinite_jointMoment hp (.inl i))
    (fun j => lossFinite_jointMoment hp (.inr j))

-- Compare any nonzero section to a translate and dilation of the central section.
private lemma lossFinite_section (hp : EvenLogConcaveDensity p) (hb : CubeBase p)
    (x : Vec d) :
    Integrable (fun y => p (x, y)) := by
  have h0 : 0 < marginal p 0 := hb.positive 0 (by intro i; simp)
  have hi : Integrable (fun y => p (0, y)) :=
    Integrable.of_integral_ne_zero h0.ne'
  by_cases hex : ∃ w : Vec k, 0 < p (x, w)
  · obtain ⟨w, hw⟩ := hex
    have hw' : 0 < Real.sqrt (p (x, w)) := Real.sqrt_pos.mpr hw
    have hg := (hi.comp_add_right ((1 / 2 : ℝ) • -w)).comp_smul
      (by norm_num : (1 / 2 : ℝ) ≠ 0)
    have hpair : Measurable (fun y : Vec k => (x, y)) := by fun_prop
    refine ((hg.mul_const (Real.sqrt (p 0))).div_const
      (Real.sqrt (p (x, w)))).mono'
        (hp.measurable.comp hpair).aestronglyMeasurable ?_
    filter_upwards with y
    rw [Real.norm_of_nonneg (hp.nonneg _), le_div_iff₀ hw']
    have he : (1 / 2 : ℝ) • (x, y) + (1 / 2 : ℝ) • (-(x, w)) =
        (0, (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • -w) := by
      apply Prod.ext
      · change (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • -x = 0
        rw [smul_neg, add_neg_cancel]
      · rfl
    have hmid := lossFinite_midpoint hp.logConcave (x, y) (-(x, w))
    rw [hp.even, he] at hmid
    calc
      p (x, y) * Real.sqrt (p (x, w)) =
          (Real.sqrt (p (x, y)) * Real.sqrt (p (x, w))) * Real.sqrt (p (x, y)) := by
            rw [mul_right_comm, Real.mul_self_sqrt (hp.nonneg _)]
      _ ≤ _ := mul_le_mul hmid
        (Real.sqrt_le_sqrt (lossFinite_peak hp.nonneg hp.logConcave hp.even (x, y)))
        (Real.sqrt_nonneg _) (hp.nonneg _)
  · have hz : (fun y => p (x, y)) = 0 := by
      funext y
      exact le_antisymm (not_lt.mp fun h => hex ⟨y, h⟩) (hp.nonneg _)
    rw [hz]
    exact integrable_zero _ _ _

private lemma lossFinite_marginal_even (hp : EvenLogConcaveDensity p) (x : Vec d) :
    marginal p (-x) = marginal p x := by
  unfold marginal
  rw [← integral_neg_eq_self (fun y => p (-x, y)) volume]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => hp.even (x, y))

private lemma lossFinite_marginal_moments (hp : EvenLogConcaveDensity p) :
    FiniteSecondMoments (marginal p) := by
  intro i
  have hi : Integrable (fun z : Vec d × Vec k => z.1 i ^ 2 * p z)
      (volume.prod volume) := lossFinite_jointMoment hp (.inl i)
  refine hi.integral_prod_left.congr (Filter.Eventually.of_forall fun x => ?_)
  exact integral_const_mul (x i ^ 2) (fun y => p (x, y))

private lemma lossFinite_marginalLaw (hp : EvenLogConcaveDensity p) (hb : CubeBase p) :
    Law volume (marginal p) := by
  have hn : ∀ x, 0 ≤ marginal p x := fun x => integral_nonneg fun y => hp.nonneg (x, y)
  have hc := marginal_logConcave hp.nonneg hp.measurable hp.logConcave
    (lossFinite_section hp hb)
  have hmass : (∫ x, marginal p x) = 1 :=
    (integral_prod p (lossFinite_jointLaw hp).integrable).symm.trans hp.mass
  exact law_of_bounded_finiteSecondMoments hn hmass
    (lossFinite_peak hn hc (lossFinite_marginal_even hp))
    (lossFinite_marginal_moments hp)

private lemma lossFinite_jointLp (hp : EvenLogConcaveDensity p) (i : Fin d ⊕ Fin k) :
    MemLp (fun z : Vec d × Vec k => jointCoord z i) 2
      (densityMeasure (volume.prod volume) p) := by
  rw [memLp_two_iff_integrable_sq (lossFinite_coord_continuous i).aestronglyMeasurable,
    (lossFinite_jointLaw hp).integrable_iff]
  exact lossFinite_jointMoment hp i

-- An absolutely continuous probability gives zero mass to every translate
-- of the kernel of a nonzero linear functional.
private lemma lossFinite_variance_pos {μ : Measure (Vec d × Vec k)}
    [IsProbabilityMeasure μ] (hac : μ ≪ volume)
    (T : (Vec d × Vec k) →ₗ[ℝ] ℝ) (hne : ∃ z, T z ≠ 0)
    (hT : MemLp (fun z => T z) 2 μ) :
    0 < variance (fun z => T z) μ := by
  letI := lossFinite_haar d k
  refine (variance_nonneg _ _).lt_of_ne' fun hzero => ?_
  have he := ae_eq_integral_of_variance_eq_zero hT hzero
  obtain ⟨w, hw⟩ := he.exists
  have hker : LinearMap.ker T ≠ ⊤ := by
    obtain ⟨z, hz⟩ := hne
    intro htop
    apply hz
    change z ∈ LinearMap.ker T
    rw [htop]
    exact Submodule.mem_top
  have hnull :
      μ ((fun z => z + -w) ⁻¹' (LinearMap.ker T : Set (Vec d × Vec k))) = 0 := by
    apply hac
    rw [measure_preimage_add_right, Measure.addHaar_submodule volume _ hker]
  obtain ⟨z, hz, hz'⟩ := (he.and (measure_eq_zero_iff_ae_notMem.mp hnull)).exists
  apply hz'
  change T (z + -w) = 0
  rw [map_add, map_neg, hz, hw, add_neg_cancel]

private lemma lossFinite_projection_pos {ι : Type} [Fintype ι]
    {μ : Measure (Vec d × Vec k)} [IsProbabilityMeasure μ] (hac : μ ≪ volume)
    (L : (Vec d × Vec k) →ₗ[ℝ] (ι → ℝ)) (hs : Function.Surjective L)
    (h2 : ∀ i, MemLp (fun z => L z i) 2 μ) :
    (Matrix.of fun i j => covariance (fun z => L z i) (fun z => L z j) μ).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
    exact fun i j => covariance_comm (fun z => L z j) (fun z => L z i)
  intro v hv
  let T : (Vec d × Vec k) →ₗ[ℝ] ℝ := (dotProductBilin ℝ ℝ v).comp L
  have hne : ∃ z, T z ≠ 0 := by
    obtain ⟨z, hz⟩ := hs v
    refine ⟨z, ?_⟩
    change v ⬝ᵥ L z ≠ 0
    rw [hz]
    exact fun h => hv (dotProduct_self_eq_zero.mp h)
  have hvi (i : ι) : MemLp (fun z => v i * L z i) 2 μ :=
    (h2 i).const_mul (v i)
  have hsum : MemLp (fun z => ∑ i, v i * L z i) 2 μ :=
    memLp_finsetSum Finset.univ (f := fun i z => v i * L z i) fun i _ => hvi i
  have hvar : 0 < variance (fun z => ∑ i, v i * L z i) μ :=
    lossFinite_variance_pos hac T hne hsum
  rw [variance_fun_sum (X := fun i z => v i * L z i) hvi] at hvar
  simp only [covariance_const_mul_left, covariance_const_mul_right] at hvar
  simp only [star_trivial, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
  simpa only [mul_comm, mul_left_comm, mul_assoc] using hvar

private lemma lossFinite_linear_cov {ι : Type} [Fintype ι]
    (hj : Law (volume.prod volume) p)
    (L : (Vec d × Vec k) →ₗ[ℝ] (ι → ℝ)) (hs : Function.Surjective L)
    (h2 : ∀ i, MemLp (fun z => L z i) 2 (densityMeasure (volume.prod volume) p)) :
    (Matrix.of fun i j => ∫ z, (L z i - ∫ w, L w i * p w ∂volume.prod volume) *
      (L z j - ∫ w, L w j * p w ∂volume.prod volume) * p z ∂volume.prod volume).PosDef := by
  letI := hj.prob
  have h := lossFinite_projection_pos (densityMeasure_ac (volume.prod volume) p) L hs h2
  simpa only [covariance, hj.integral] using h

private lemma lossFinite_joint_pos (hp : EvenLogConcaveDensity p) :
    (jointCov p).PosDef := by
  let L : (Vec d × Vec k) →ₗ[ℝ] (Fin d ⊕ Fin k → ℝ) :=
    { toFun := jointCoord
      map_add' := by
        intro z w
        funext i
        cases i <;> rfl
      map_smul' := by
        intro a z
        funext i
        cases i <;> rfl }
  have hs : Function.Surjective L := by
    intro v
    refine ⟨(fun i => v (.inl i), fun j => v (.inr j)), ?_⟩
    funext i
    cases i <;> rfl
  exact lossFinite_linear_cov (lossFinite_jointLaw hp) L hs (lossFinite_jointLp hp)

private lemma lossFinite_residual_pos (hp : EvenLogConcaveDensity p) :
    (residualCov p).PosDef := by
  let R : (Vec d × Vec k) →ₗ[ℝ] Vec k :=
    LinearMap.snd ℝ (Vec d) (Vec k) -
      (regression p).mulVecLin.comp (LinearMap.fst ℝ (Vec d) (Vec k))
  have hs : Function.Surjective R := by
    intro y
    refine ⟨(0, y), ?_⟩
    change y - (regression p).mulVec 0 = y
    rw [Matrix.mulVec_zero, sub_zero]
  have hlin (i : Fin k) :
      MemLp (fun z : Vec d × Vec k => (regression p).mulVec z.1 i) 2
        (densityMeasure (volume.prod volume) p) := by
    change MemLp (fun z : Vec d × Vec k => ∑ j, regression p i j * z.1 j) 2
      (densityMeasure (volume.prod volume) p)
    exact memLp_finsetSum Finset.univ
      (f := fun j (z : Vec d × Vec k) => regression p i j * z.1 j)
      fun j _ => (lossFinite_jointLp hp (.inl j)).const_mul (regression p i j)
  have hR (i : Fin k) :
      MemLp (fun z => R z i) 2 (densityMeasure (volume.prod volume) p) :=
    (lossFinite_jointLp hp (.inr i)).sub (hlin i)
  exact lossFinite_linear_cov (lossFinite_jointLaw hp) R hs hR

private lemma lossFinite_base_ae (hm : Law volume (marginal p)) {P : Vec d → Prop} :
    (∀ᵐ x ∂baseLaw p, P x) ↔ ∀ᵐ x, 0 < marginal p x → P x := by
  rw [baseLaw, densityLaw, ae_withDensity_iff' hm.integrable.aemeasurable.ennreal_ofReal]
  simp only [ENNReal.ofReal_ne_zero_iff]

private lemma lossFinite_fiber_laws (hp : EvenLogConcaveDensity p)
    (hm : Law volume (marginal p)) :
    ∀ᵐ x ∂baseLaw p, Law volume (fiber p x) ∧ FiniteSecondMoments (fiber p x) := by
  rw [lossFinite_base_ae hm]
  have hsec : ∀ᵐ x, ∀ j : Fin k, Integrable (fun y : Vec k => y j ^ 2 * p (x, y)) :=
    ae_all_iff.mpr fun j => (lossFinite_jointMoment hp (.inr j)).prod_right_ae
  filter_upwards [hsec] with x hx hpos
  have h2 : FiniteSecondMoments (fiber p x) := by
    intro j
    simp only [fiber, ← mul_div_assoc]
    exact (hx j).div_const (marginal p x)
  have hn : ∀ y, 0 ≤ fiber p x y :=
    fun y => div_nonneg (hp.nonneg _) hpos.le
  have hmass : (∫ y, fiber p x y) = 1 := by
    unfold fiber
    rw [integral_div]
    exact div_self hpos.ne'
  have hb : ∀ y, fiber p x y ≤ p 0 / marginal p x := fun y =>
    div_le_div_of_nonneg_right
      (lossFinite_peak hp.nonneg hp.logConcave hp.even (x, y)) hpos.le
  exact ⟨law_of_bounded_finiteSecondMoments hn hmass hb h2, h2⟩

-- Division by the marginal is harmless after changing to the base law,
-- including on the zero set of the marginal.
private lemma lossFinite_ratio (hm : Law volume (marginal p))
    {u : Vec d → ℝ} (hu : Integrable u) :
    Integrable (fun x => u x / marginal p x) (baseLaw p) := by
  change Integrable (fun x => u x / marginal p x) (densityMeasure volume (marginal p))
  rw [hm.integrable_iff]
  have hmeas : AEMeasurable (fun x => u x / marginal p x * marginal p x) volume :=
    (hu.aemeasurable.div hm.integrable.aemeasurable).mul hm.integrable.aemeasurable
  refine hu.mono hmeas.aestronglyMeasurable ?_
  filter_upwards with x
  by_cases hx : marginal p x = 0
  · simp [hx]
  · simp only [div_mul_cancel₀ _ hx, le_refl]

private lemma lossFinite_fiber_avg (hj : Law (volume.prod volume) p)
    (hm : Law volume (marginal p)) (g : Vec k → ℝ)
    (hg : Integrable (fun z : Vec d × Vec k => g z.2)
      (densityMeasure (volume.prod volume) p)) :
    Integrable (fun x => ∫ y, g y * fiber p x y) (baseLaw p) := by
  have hu := hj.integrable_iff.mp hg
  simp only [fiber, ← mul_div_assoc, integral_div]
  exact lossFinite_ratio hm hu.integral_prod_left

private lemma lossFinite_entropy_eq {x : Vec d} (hx : 0 < marginal p x)
    (hl : Integrable (fun y => p (x, y) * Real.log (p (x, y)))) :
    entropy (fiber p x) = Real.log (marginal p x) -
      (∫ y, p (x, y) * Real.log (p (x, y))) / marginal p x := by
  have hi : Integrable (fun y => p (x, y)) := Integrable.of_integral_ne_zero hx.ne'
  have he (y : Vec k) :
      fiber p x y * Real.log (fiber p x y) =
        (p (x, y) * Real.log (p (x, y)) -
          p (x, y) * Real.log (marginal p x)) / marginal p x := by
    by_cases hy : p (x, y) = 0
    · simp [fiber, hy]
    · rw [fiber, Real.log_div hy hx.ne', div_mul_eq_mul_div, mul_sub]
  have hm : (∫ y, p (x, y)) = marginal p x := rfl
  unfold entropy
  simp_rw [he]
  rw [integral_div, integral_sub hl (hi.mul_const _), integral_mul_const, hm,
    sub_div, mul_div_cancel_left₀ _ hx.ne', neg_sub]

private lemma lossFinite_fiber_entropy (hj : Law (volume.prod volume) p)
    (hm : Law volume (marginal p)) :
    Integrable (fun x => entropy (fiber p x)) (baseLaw p) := by
  have hlog : Integrable (fun x => Real.log (marginal p x)) (baseLaw p) := by
    change Integrable (fun x => Real.log (marginal p x)) (densityMeasure volume (marginal p))
    rw [hm.integrable_iff]
    simpa only [mul_comm] using hm.logInt
  have hi := lossFinite_ratio hm hj.logInt.integral_prod_left
  refine (hlog.sub' hi).congr ?_
  rw [Filter.EventuallyEq, lossFinite_base_ae hm]
  filter_upwards [hj.logInt.prod_right_ae] with x hx hpos
  exact (lossFinite_entropy_eq hpos hx).symm

theorem lossFinite_cov_eq {f : Vec k → ℝ}
    (hf : Law volume f) (h2 : FiniteSecondMoments f) (i j : Fin k) :
    cov f i j = (∫ y, y i * y j * f y) - mean f i * mean f j := by
  letI := hf.prob
  have hv (l : Fin k) : MemLp (fun y : Vec k => y l) 2 (densityMeasure volume f) := by
    have hcoord : Continuous (fun y : Vec k => y l) := continuous_apply l
    rw [memLp_two_iff_integrable_sq hcoord.aestronglyMeasurable, hf.integrable_iff]
    exact h2 l
  simpa only [covariance, hf.integral, Pi.mul_apply, cov, Matrix.of_apply, mean] using
    covariance_eq_sub (hv i) (hv j)

private lemma lossFinite_raw_moment (hp : EvenLogConcaveDensity p)
    (hm : Law volume (marginal p)) (i j : Fin k) :
    Integrable (fun x => ∫ y, y i * y j * fiber p x y) (baseLaw p) := by
  apply lossFinite_fiber_avg (lossFinite_jointLaw hp) hm (fun y => y i * y j)
  exact (lossFinite_jointLp hp (.inr i)).integrable_mul (lossFinite_jointLp hp (.inr j))

private lemma lossFinite_meanLp (hp : EvenLogConcaveDensity p)
    (hm : Law volume (marginal p))
    (hF : ∀ᵐ x ∂baseLaw p, Law volume (fiber p x) ∧ FiniteSecondMoments (fiber p x))
    (i : Fin k) :
    MemLp (fun x => mean (fiber p x) i) 2 (baseLaw p) := by
  have hj := lossFinite_jointLaw hp
  letI := hj.prob
  have hi : Integrable (fun x => mean (fiber p x) i) (baseLaw p) :=
    lossFinite_fiber_avg hj hm (fun y => y i)
      ((lossFinite_jointLp hp (.inr i)).integrable one_le_two)
  have hraw := lossFinite_raw_moment hp hm i i
  apply (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr
  refine hraw.mono' (hi.aestronglyMeasurable.pow 2) ?_
  filter_upwards [hF] with x hx
  have hpd : (cov (fiber p x)).PosDef := cov_posDef hx.1 hx.2
  have hnn : 0 ≤ cov (fiber p x) i i := hpd.diag_pos.le
  rw [lossFinite_cov_eq hx.1 hx.2 i i] at hnn
  rw [Real.norm_of_nonneg (sq_nonneg _), sq]
  exact sub_nonneg.mp hnn

private lemma lossFinite_cov_integrable (hp : EvenLogConcaveDensity p)
    (hm : Law volume (marginal p))
    (hF : ∀ᵐ x ∂baseLaw p, Law volume (fiber p x) ∧ FiniteSecondMoments (fiber p x))
    (i j : Fin k) :
    Integrable (fun x => cov (fiber p x) i j) (baseLaw p) := by
  have hmean : Integrable
      (fun x => mean (fiber p x) i * mean (fiber p x) j) (baseLaw p) :=
    (lossFinite_meanLp hp hm hF i).integrable_mul (lossFinite_meanLp hp hm hF j)
  refine ((lossFinite_raw_moment hp hm i j).sub' hmean).congr ?_
  filter_upwards [hF] with x hx
  exact (lossFinite_cov_eq hx.1 hx.2 i j).symm

private lemma lossFinite_logdet_measurable
    (hc : ∀ i j, Integrable (fun x => cov (fiber p x) i j) (baseLaw p)) :
    AEStronglyMeasurable (fun x => Real.log (cov (fiber p x)).det) (baseLaw p) := by
  have hd : AEMeasurable (fun x => (cov (fiber p x)).det) (baseLaw p) := by
    simp only [Matrix.det_apply']
    refine Finset.aemeasurable_fun_sum _ fun σ _ => ?_
    apply AEMeasurable.const_mul
    exact Finset.aemeasurable_fun_prod _ fun i _ => (hc (σ i) i).aemeasurable
  exact hd.log.aestronglyMeasurable

theorem lossFinite_logdet_le_trace {M : Mat k} (hM : M.PosDef) :
    Real.log M.det ≤ M.trace := by
  rw [hM.isHermitian.det_eq_prod_eigenvalues, hM.isHermitian.trace_eq_sum_eigenvalues]
  change Real.log (∏ i, hM.isHermitian.eigenvalues i) ≤ ∑ i, hM.isHermitian.eigenvalues i
  rw [Real.log_prod (fun i _ => (hM.eigenvalues_pos i).ne')]
  exact Finset.sum_le_sum fun i _ => Real.log_le_self (hM.eigenvalues_pos i).le

-- Gaussian maximal entropy gives an integrable lower bound for the log determinant.
-- The trace gives an integrable upper bound. These estimates only require
-- integrability of the conditional entropy and the conditional second moments.
private lemma lossFinite_logdet_integrable (hm : Law volume (marginal p))
    (hF : ∀ᵐ x ∂baseLaw p, Law volume (fiber p x) ∧ FiniteSecondMoments (fiber p x))
    (he : Integrable (fun x => entropy (fiber p x)) (baseLaw p))
    (hc : ∀ i j, Integrable (fun x => cov (fiber p x) i j) (baseLaw p)) :
    Integrable (fun x => Real.log (cov (fiber p x)).det) (baseLaw p) := by
  letI : IsProbabilityMeasure (baseLaw p) := hm.prob
  have ht : Integrable (fun x => (cov (fiber p x)).trace) (baseLaw p) := by
    change Integrable (fun x => ∑ i, cov (fiber p x) i i) (baseLaw p)
    exact integrable_finsetSum _ fun i _ => hc i i
  have hl : Integrable (fun x => 2 * (entropy (fiber p x) - gaussianEntropy k))
      (baseLaw p) :=
    (he.sub' (integrable_const (gaussianEntropy k))).const_mul 2
  refine integrable_of_le_of_le (lossFinite_logdet_measurable hc) ?_ ?_ hl ht
  · filter_upwards [hF] with x hx
    have hgauss : entropy (fiber p x) ≤
        gaussianEntropy k + Real.log (cov (fiber p x)).det / 2 :=
      entropy_le_gaussian hx.1 hx.2
    change 2 * (entropy (fiber p x) - gaussianEntropy k) ≤ Real.log (cov (fiber p x)).det
    linarith only [hgauss]
  · filter_upwards [hF] with x hx
    exact lossFinite_logdet_le_trace (M := cov (fiber p x)) (cov_posDef hx.1 hx.2)

/-- The entropies of `(X,Y)` and `X`, the second moments and the averages over `X` in the loss
are finite integrals, and the covariances are positive definite, for the conditional laws almost
surely. -/
theorem finite_integrals (hd : 1 ≤ d) (hk : 1 ≤ k) (hp : EvenLogConcaveDensity p)
    (hb : CubeBase p) (hf : nearness p ≠ ⊤) :
    Integrable (fun z => p z * Real.log (p z)) ∧
      Integrable (fun x => marginal p x * Real.log (marginal p x)) ∧
      (∀ i, Integrable fun z => jointCoord z i ^ 2 * p z) ∧
      (jointCov p).PosDef ∧ (cov (marginal p)).PosDef ∧ (residualCov p).PosDef ∧
      (∀ᵐ x ∂baseLaw p, (cov (fiber p x)).PosDef) ∧
      Integrable (fun x => Real.log (cov (fiber p x)).det) (baseLaw p) ∧
      (∀ i j, Integrable (fun x => cov (fiber p x) i j) (baseLaw p)) ∧
      (∀ i j, Integrable (fun x => mean (fiber p x) i * mean (fiber p x) j) (baseLaw p)) ∧
      Integrable (fun x => gap (fiber p x)) (baseLaw p) := by
  have hj := lossFinite_jointLaw hp
  have hm := lossFinite_marginalLaw hp hb
  letI : IsProbabilityMeasure (baseLaw p) := hm.prob
  have hF := lossFinite_fiber_laws hp hm
  have hpd : ∀ᵐ x ∂baseLaw p, (cov (fiber p x)).PosDef :=
    hF.mono fun x hx => cov_posDef hx.1 hx.2
  have he := lossFinite_fiber_entropy hj hm
  have hc := lossFinite_cov_integrable hp hm hF
  have hl := lossFinite_logdet_integrable hm hF he hc
  refine ⟨hj.logInt, hm.logInt, lossFinite_jointMoment hp,
    lossFinite_joint_pos hp, cov_posDef hm (lossFinite_marginal_moments hp),
    lossFinite_residual_pos hp, hpd, hl, hc, ?_, ?_⟩
  · intro i j
    exact (lossFinite_meanLp hp hm hF i).integrable_mul (lossFinite_meanLp hp hm hF j)
  · unfold gap
    exact ((he.const_mul 2).sub' (integrable_const ((k : ℝ) * Real.log 12))).sub' hl

end CubeMarginal
