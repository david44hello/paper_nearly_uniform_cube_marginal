-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Chord
public import CubeMarginal.Core.CompareDefs
public import CubeMarginal.Core.CompareLogOnly
public import CubeMarginal.Core.MomentSup
public import CubeMarginal.Core.MomentWidth
public import CubeMarginal.Core.CompareTools
public import CubeMarginal.Core.MatrixLogFirst

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace CubeMarginal

/-- A supremum of positive concave functions with a common bound is measurable. -/
private theorem sup_integrable {d : ℕ} {ι : Type} [Nonempty ι] {w : ι → Vec d → ℝ} {r B : ℝ}
    (hr : 1 < r) (hc : ∀ i, ConcaveOn ℝ (box d r) (w i))
    (hb : ∀ i, ∀ x ∈ box d r, 0 < w i x ∧ w i x ≤ B) (n : ℕ) :
    Integrable (fun x => (⨆ i, w i x) ^ n) (cubeProb d) := by
  have hbdd {x : Vec d} (hx : x ∈ box d r) : BddAbove (range fun i => w i x) :=
    ⟨B, by rintro _ ⟨i, rfl⟩; exact (hb i x hx).2⟩
  have hpos {x : Vec d} (hx : x ∈ box d r) : 0 < ⨆ i, w i x :=
    (hb (Classical.arbitrary ι) x hx).1.trans_le (le_ciSup (hbdd hx) _)
  have hm : Measurable ((box d r).indicator fun x => ⨆ i, w i x) := by
    refine measurable_of_Ioi fun t => ?_
    rcases lt_or_ge t 0 with ht | ht
    · have : (box d r).indicator (fun x => ⨆ i, w i x) ⁻¹' Ioi t = univ := by
        refine eq_univ_of_forall fun x => ?_
        exact ht.trans_le (indicator_nonneg (fun x hx => (hpos hx).le) x)
      rw [this]; exact MeasurableSet.univ
    · have : (box d r).indicator (fun x => ⨆ i, w i x) ⁻¹' Ioi t =
          ⋃ i, (box d r ∩ w i ⁻¹' Ioi t) := by
        ext x
        simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_inter_iff]
        by_cases hx : x ∈ box d r
        · rw [indicator_of_mem hx, lt_ciSup_iff (hbdd hx)]; simp [hx]
        · rw [indicator_of_notMem hx]; simp [hx, ht]
      rw [this]
      exact (isOpen_iUnion fun i => ((hc i).continuousOn (isOpen_box d r)).isOpen_inter_preimage
        (isOpen_box d r) isOpen_Ioi).measurableSet
  refine Integrable.of_bound (C := B ^ n) ?_ ?_
  · refine ((hm.pow_const n).aestronglyMeasurable).congr ((ae_mem_cube d).mono fun x hx => ?_)
    simp only [indicator_of_mem (cube_subset_box hr hx)]
  · filter_upwards [ae_mem_cube d] with x hx
    have hx' := cube_subset_box hr hx
    rw [Real.norm_of_nonneg (pow_nonneg (hpos hx').le n)]
    exact pow_le_pow_left₀ (hpos hx').le (ciSup_le fun i => (hb i x hx').2) n

/-- Bounded moments of the largest conditional variance. -/
theorem topVar_moment (p₀ C₀ : ℝ) (q : ℕ) : ∃ ε₀ C : ℝ,
    0 < ε₀ ∧ 0 < C ∧ ∀ (d k : ℕ) (p : Vec d × Vec k → ℝ) (r ε : ℝ)
      (π : Measure (Vec d × Vec d)), Setup p₀ C₀ p r ε π → 0 < ε → ε ≤ ε₀ →
      (∫ x, topVar p x ^ q ∂cubeProb d) ≤ C := by
  obtain ⟨b, D, hb, hD, hsup⟩ := sup_concave_moment q
  obtain ⟨c, C', hc, hC', hwidth⟩ := exists_width
  obtain ⟨e₁, C₁, he₁, hC₁, hlogm⟩ := log_moment p₀ C₀
  obtain ⟨e₂, C₂, he₂, hC₂, hfirst⟩ := base_first
  have hsmall : ∀ᶠ e in 𝓝[>] (0 : ℝ), 2 * C₁ * Lam e + 2 * C₂ * e < b := by
    have h1 : Tendsto (fun e : ℝ => 2 * C₁ * Lam e + 2 * C₂ * e) (𝓝[>] 0)
        (𝓝 (2 * C₁ * Lam 0 + 2 * C₂ * 0)) :=
      ((Lam_tendsto le_rfl).const_mul _).add ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _)
    rw [Lam_zero, mul_zero, mul_zero, add_zero] at h1
    exact h1.eventually_lt_const hb
  obtain ⟨δ, hδ, hδ'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hsmall
  set K : ℝ := C' * 3 * Real.sqrt (Real.exp 1) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min (min e₁ e₂) (min δ (1 / 4)), c⁻¹ ^ (2 * q) * (D * K ^ (2 * q)) + 1,
    lt_min (lt_min he₁ he₂) (lt_min hδ (by norm_num)), by positivity,
    fun d k p r ε π h h0 hle => ?_⟩
  have l1 : ε ≤ e₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have l2 : ε ≤ e₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have l3 : ε ≤ δ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have l4 : ε ≤ 1 / 4 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrest : 0 ≤ c⁻¹ ^ (2 * q) * (D * K ^ (2 * q)) := by positivity
  rcases isEmpty_or_nonempty {v : Vec k // sqNorm v = 1} with hι | hι
  · have h1 : ∀ x, topVar p x = 0 := fun x => Real.iSup_of_isEmpty _
    simp only [h1, integral_const, probReal_univ, one_smul]
    linarith [pow_le_one₀ (n := q) (le_refl (0 : ℝ)) zero_le_one]
  choose w hw using fun v : {v : Vec k // sqNorm v = 1} =>
    hwidth d k p r ε h.regular h.nonneg l4 h.lower v v.2
  have h1r := h.regular.one_lt
  have hr1 : 1 < (1 + r) / 2 := by linarith
  have hr2 : (1 + r) / 2 < r := by linarith
  have hsub : box d ((1 + r) / 2) ⊆ box d r := fun x hx i => (hx i).trans hr2
  have hprof := h.profile
  -- one bound for all widths on the smaller box
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Vec d) ((1 + r) / 2)).exists_bound_of_continuousOn
    ((topEig_continuousOn h.regular.cov_continuous).mono fun x hx i =>
      (((norm_le_pi_norm x i).trans (by simpa using hx)).trans_lt hr2 : |x i| < r))
  have hquad (v : {v : Vec k // sqNorm v = 1}) (x : Vec d) :
      quad (cov (fiber p x)) v ≤ topVar p x := quad_le_topEig _ v.2
  set B : ℝ := C' * (1 + logRatio p 0 + ε) * Real.sqrt |M| with hB
  have hwB (v : {v : Vec k // sqNorm v = 1}) (x : Vec d) (hx : x ∈ box d ((1 + r) / 2)) :
      0 < w v x ∧ w v x ≤ B := by
    obtain ⟨-, hwv⟩ := hw v
    obtain ⟨a0, -, a2⟩ := hwv x (hsub hx)
    refine ⟨a0, a2.trans ?_⟩
    have b1 := h.lower x (hsub hx)
    have b2 := hprof.le_zero (hsub hx)
    have b3 : quad (cov (fiber p x)) v ≤ |M| := by
      refine (hquad v x).trans ((le_abs_self _).trans ((hM x ?_).trans (le_abs_self _)))
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by linarith)]
      exact fun i => (hx i).le
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC'.le) (Real.sqrt_le_sqrt b3)
      (Real.sqrt_nonneg _) (mul_nonneg hC'.le (by linarith))
  have hcon (v : {v : Vec k // sqNorm v = 1}) : ConcaveOn ℝ (box d ((1 + r) / 2)) (w v) := by
    refine (hw v).1.subset hsub ?_
    have : box d ((1 + r) / 2) = Metric.ball (0 : Vec d) ((1 + r) / 2) := by
      ext x
      rw [mem_ball_zero_iff, pi_norm_lt_iff (by linarith)]
      rfl
    rw [this]; exact convex_ball _ _
  have hbdd {x : Vec d} (hx : x ∈ cube d) : BddAbove (range fun v => w v x) :=
    ⟨B, by rintro _ ⟨v, rfl⟩; exact (hwB v x (cube_subset_box hr1 hx)).2⟩
  -- the exceptional set is small
  set F : Vec d → ℝ := fun x => frobSq (matLog (cov (fiber p x))) with hF
  have hF0 (x : Vec d) : 0 ≤ F x := frobSq_nonneg _
  have huc := hprof.continuousOn_cube
  have hFc : ContinuousOn F (cube d) := by
    simp only [hF, frobSq]
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (continuousOn_pi.mp (continuousOn_pi.mp h.log_continuous i) j).pow 2
  have iF := integrable_cube hFc
  have iu := integrable_cube huc.abs
  have hbadsmall : (cubeProb d).real {x | K < ⨆ v, w v x} ≤ b := by
    have hsubset : ∀ᵐ x ∂cubeProb d, x ∈ {x | K < ⨆ v, w v x} → x ∈ {x | 1 ≤ F x + |logRatio p x|} := by
      filter_upwards [ae_mem_cube d] with x hx hKx
      by_contra hcontra
      simp only [mem_setOf_eq, not_le] at hcontra hKx
      have c1 : F x ≤ 1 ^ 2 := by linarith [abs_nonneg (logRatio p x)]
      have c2 : logRatio p x ≤ 1 := by linarith [le_abs_self (logRatio p x), hF0 x]
      have hxr := h.cube_box hx
      have c3 := quad_le_exp (h.posDef hxr) zero_le_one c1
      refine absurd hKx (not_lt.mpr (ciSup_le fun v => ((hw v).2 x hxr).2.2.trans ?_))
      have c4 := c3 v
      rw [v.2, mul_one] at c4
      have c6 := h.lower x hxr
      exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hC'.le) (Real.sqrt_le_sqrt c4)
        (Real.sqrt_nonneg _) (by positivity)
    have h2 : (cubeProb d).real {x | K < ⨆ v, w v x} ≤
        (cubeProb d).real {x | 1 ≤ F x + |logRatio p x|} :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsubset)
    have h3 := mul_meas_ge_le_integral_of_nonneg (μ := cubeProb d)
      (f := fun x => F x + |logRatio p x|)
      (Eventually.of_forall fun x => add_nonneg (hF0 x) (abs_nonneg _)) (iF.add iu) 1
    rw [one_mul, integral_add iF iu] at h3
    obtain ⟨d0, d1, d2⟩ := hfirst d _ ε r hprof l2
    have d3 := hlogm d k p r ε π h h0 l1 2 (Or.inl rfl)
    simp only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at d3
    rw [show (2 : ℝ) - 1 = 1 by norm_num, show 2 * (2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_one, Real.rpow_natCast] at d3
    have d4 : (∫ x, F x ∂cubeProb d) ≤ C₁ * Lam ε * Delta p := by
      refine d3.trans (le_of_eq ?_); rw [Lam]; ring
    have d5 : C₁ * Lam ε * Delta p ≤ 2 * C₁ * Lam ε := by
      have : Delta p ≤ 2 := by
        have : deltaOf (logRatio p) ≤ 2 := by linarith
        exact this
      have := mul_le_mul_of_nonneg_left this (mul_nonneg hC₁.le (Lam_nonneg h0.le))
      linarith
    have d6 : C₂ * deltaOf (logRatio p) ≤ 2 * C₂ * ε := by nlinarith
    have d7 : 2 * C₁ * Lam ε + 2 * C₂ * ε < b := hδ' ⟨h0, l3⟩
    linarith
  have hmain := hsup d _ w ((1 + r) / 2) B K hι hr1 hK0 hcon hwB hbadsmall
  have iW := sup_integrable hr1 hcon hwB (2 * q)
  have hpt : ∀ᵐ x ∂cubeProb d, topVar p x ^ q ≤ c⁻¹ ^ (2 * q) * (⨆ v, w v x) ^ (2 * q) := by
    filter_upwards [ae_mem_cube d] with x hx
    have h1 : topVar p x ≤ (c⁻¹ * ⨆ v, w v x) ^ 2 := by
      refine topEig_le (sq_nonneg _) fun v hv => ?_
      have hq := quad_nonneg (h.posDef (h.cube_box hx)) v
      have a1 := ((hw ⟨v, hv⟩).2 x (h.cube_box hx)).2.1
      have a2 : Real.sqrt (quad (cov (fiber p x)) v) ≤ c⁻¹ * ⨆ v, w v x := by
        rw [← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]
        exact a1.trans (le_ciSup (hbdd hx) _)
      calc _ = Real.sqrt (quad (cov (fiber p x)) v) ^ 2 := (Real.sq_sqrt hq).symm
        _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _) a2 2
    calc _ ≤ ((c⁻¹ * ⨆ v, w v x) ^ 2) ^ q := pow_le_pow_left₀ (h.topVar_nonneg hx) h1 q
      _ = _ := by rw [← pow_mul, mul_pow]
  have := integral_mono_ae (integrable_cube (h.topVar_continuous.pow q)) (iW.const_mul _) hpt
  rw [integral_const_mul] at this
  have h5 := mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ c⁻¹ ^ (2 * q))
  exact (this.trans h5).trans (le_add_of_nonneg_right zero_le_one)

end CubeMarginal
