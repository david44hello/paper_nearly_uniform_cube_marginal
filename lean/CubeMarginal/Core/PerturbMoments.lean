-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Core.PerturbDefs
public import CubeMarginal.Core.PoincareCov

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CubeMarginal

private def perturbMoments_geomSum : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 + (1 / 4 : ℝ) * perturbMoments_geomSum n

private lemma perturbMoments_geomSum_bounds (n : ℕ) :
    0 ≤ perturbMoments_geomSum n ∧ perturbMoments_geomSum n ≤ 4 / 3 := by
  induction n with
  | zero =>
    simp only [perturbMoments_geomSum]
    constructor <;> norm_num
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    simp only [perturbMoments_geomSum]
    constructor <;> linarith

private lemma perturbMoments_nat_le_two_mul_pow (n : ℕ) :
    (1 : ℝ) ≤ (2 : ℝ) ^ n ∧ (n : ℝ) ≤ 2 * (2 : ℝ) ^ n := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero]
    constructor <;> norm_num
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith

private lemma perturbMoments_sum_mul_single {k : ℕ} (g : Fin k → ℝ) (i : Fin k) :
    (∑ j : Fin k, g j * (Pi.single i (1 : ℝ) : Vec k) j) = g i := by
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, mul_one]
  · intro j _ hji
    rw [Pi.single_eq_of_ne hji, mul_zero]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma perturbMoments_tendsto_bdd {u : ℕ → ℝ} {L : ℝ}
    (hu : Filter.Tendsto u Filter.atTop (nhds L)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n, |u n| ≤ B := by
  rw [Metric.tendsto_atTop] at hu
  obtain ⟨N, hN⟩ := hu 1 zero_lt_one
  refine ⟨(|L| + 1) + ∑ m ∈ Finset.range N, |u m|, ?_, ?_⟩
  · have hsum : 0 ≤ ∑ m ∈ Finset.range N, |u m| :=
      Finset.sum_nonneg fun m _ => abs_nonneg _
    have hL : 0 ≤ |L| := abs_nonneg L
    linarith
  · intro n
    have hsum : 0 ≤ ∑ m ∈ Finset.range N, |u m| :=
      Finset.sum_nonneg fun m _ => abs_nonneg _
    by_cases hn : N ≤ n
    · have hd : |u n - L| < 1 := by simpa only [Real.dist_eq] using hN n hn
      have htri : |u n| ≤ |u n - L| + |L| := by
        simpa only [sub_add_cancel] using abs_add_le (u n - L) L
      linarith
    · push_neg at hn
      have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hn
      have hle : |u n| ≤ ∑ m ∈ Finset.range N, |u m| :=
        Finset.single_le_sum (f := fun m => |u m|) (fun m _ => abs_nonneg (u m)) hmem
      linarith [abs_nonneg L]

private lemma perturbMoments_integrable_of_fiberDensity {k : ℕ} {f : Vec k → ℝ}
    (hf : FiberDensity f) : Integrable f := by
  by_contra h
  have h0 : (∫ y, f y) = 0 := integral_undef h
  linarith [hf.mass]

private lemma perturbMoments_integrable_bdd_mul {k : ℕ} {f : Vec k → ℝ} (hf : FiberDensity f)
    {g : Vec k → ℝ} (hg : AEStronglyMeasurable g) {B : ℝ} (hB : ∀ y, |g y| ≤ B) :
    Integrable (fun y => g y * f y) := by
  exact (perturbMoments_integrable_of_fiberDensity hf).bdd_mul (c := B) hg
    (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hB y)

private lemma perturbMoments_isProbabilityMeasure {k : ℕ} {f : Vec k → ℝ}
    (hf : FiberDensity f) : IsProbabilityMeasure (densityLaw f) := by
  refine ⟨?_⟩
  rw [densityLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (perturbMoments_integrable_of_fiberDensity hf)
      (Filter.Eventually.of_forall hf.nonneg),
    hf.mass, ENNReal.ofReal_one]

private lemma perturbMoments_lintegral_ofReal_densityLaw {k : ℕ} {f : Vec k → ℝ}
    (hf : FiberDensity f) {g : Vec k → ℝ} (hg : Measurable g) (hgnn : ∀ y, 0 ≤ g y) :
    (∫⁻ y, ENNReal.ofReal (g y) ∂densityLaw f) = ∫⁻ y, ENNReal.ofReal (g y * f y) := by
  rw [densityLaw, lintegral_withDensity_eq_lintegral_mul volume hf.measurable.ennreal_ofReal
    hg.ennreal_ofReal]
  refine lintegral_congr fun y => ?_
  change ENNReal.ofReal (f y) * ENNReal.ofReal (g y) = ENNReal.ofReal (g y * f y)
  rw [mul_comm, ← ENNReal.ofReal_mul (hgnn y)]

private lemma perturbMoments_lintegral_bdd_cont_eq {k : ℕ} {f : Vec k → ℝ} (hf : FiberDensity f)
    {g : Vec k → ℝ} (hg_cont : Continuous g) (hg_nn : ∀ y, 0 ≤ g y)
    {B : ℝ} (hg_bdd : ∀ y, g y ≤ B) :
    (∫⁻ y, ENNReal.ofReal (g y) ∂densityLaw f) = ENNReal.ofReal (∫ y, g y * f y) := by
  have hg_abs : ∀ y, |g y| ≤ B := fun y => by
    rw [abs_of_nonneg (hg_nn y)]
    exact hg_bdd y
  have hint : Integrable (fun y => g y * f y) :=
    perturbMoments_integrable_bdd_mul hf hg_cont.measurable.aestronglyMeasurable hg_abs
  rw [perturbMoments_lintegral_ofReal_densityLaw hf hg_cont.measurable hg_nn,
    ← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun y => mul_nonneg (hg_nn y) (hf.nonneg y))]

private lemma perturbMoments_integral_le_of_lintegral_le {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {g : α → ℝ} {B : ℝ} (hgnn : ∀ y, 0 ≤ g y) (hB : 0 ≤ B)
    (h : (∫⁻ y, ENNReal.ofReal (g y) ∂μ) ≤ ENNReal.ofReal B) :
    (∫ y, g y ∂μ) ≤ B := by
  by_cases hg : Integrable g μ
  · rw [← ofReal_integral_eq_lintegral_ofReal hg (Filter.Eventually.of_forall hgnn)] at h
    exact (ENNReal.ofReal_le_ofReal_iff hB).mp h
  · rw [integral_undef hg]
    exact hB

private lemma perturbMoments_fatou_lintegral {k : ℕ} {f : Vec k → ℝ} (hf : FiberDensity f)
    {F : ℕ → Vec k → ℝ} {g : Vec k → ℝ} {B : ℝ}
    (hF_meas : ∀ n, Measurable (F n))
    (hF_int : ∀ n, Integrable (fun y => F n y * f y))
    (hF_nn : ∀ n y, 0 ≤ F n y)
    (hF_bound : ∀ n, (∫ y, F n y * f y) ≤ B)
    (h_lim : ∀ y, Filter.Tendsto (fun n => F n y) Filter.atTop (nhds (g y))) :
    (∫⁻ y, ENNReal.ofReal (g y * f y)) ≤ ENNReal.ofReal B := by
  calc (∫⁻ y, ENNReal.ofReal (g y * f y))
      = ∫⁻ y, Filter.liminf (fun n => ENNReal.ofReal (F n y * f y)) Filter.atTop := by
        refine lintegral_congr fun y => ?_
        exact (((ENNReal.continuous_ofReal.tendsto (g y * f y)).comp
          ((h_lim y).mul tendsto_const_nhds)).liminf_eq).symm
    _ ≤ Filter.liminf (fun n => ∫⁻ y, ENNReal.ofReal (F n y * f y)) Filter.atTop :=
        lintegral_liminf_le fun n => ((hF_meas n).fun_mul hf.measurable).ennreal_ofReal
    _ ≤ ENNReal.ofReal B := by
        refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n => ?_)
        rw [← ofReal_integral_eq_lintegral_ofReal (hF_int n)
          (Filter.Eventually.of_forall fun y => mul_nonneg (hF_nn n y) (hf.nonneg y))]
        exact ENNReal.ofReal_le_ofReal (hF_bound n)

private lemma perturbMoments_var_eq {k : ℕ} {f : Vec k → ℝ} (hf : FiberDensity f)
    {g : Vec k → ℝ} (hg_cont : Continuous g) {B : ℝ} (hg_bdd : ∀ y, |g y| ≤ B) :
    (∫ y, (g y - ∫ z, g z * f z) ^ 2 * f y) =
      (∫ y, (g y) ^ 2 * f y) - (∫ z, g z * f z) ^ 2 := by
  have hf_int : Integrable f := perturbMoments_integrable_of_fiberDensity hf
  have hg_int : Integrable (fun y => g y * f y) :=
    perturbMoments_integrable_bdd_mul hf hg_cont.measurable.aestronglyMeasurable hg_bdd
  have hg2_bdd : ∀ y, |(g y) ^ 2| ≤ B ^ 2 := fun y => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg_bdd y) 2
  have hg2_int : Integrable (fun y => (g y) ^ 2 * f y) :=
    perturbMoments_integrable_bdd_mul hf (hg_cont.pow 2).measurable.aestronglyMeasurable hg2_bdd
  set μg : ℝ := ∫ z, g z * f z
  have h_eq : (fun y => (g y - μg) ^ 2 * f y) =
      fun y => ((g y) ^ 2 * f y - (2 * μg) * (g y * f y)) + μg ^ 2 * f y := by
    ext y; ring
  rw [h_eq, integral_add (hg2_int.sub' (hg_int.const_mul (2 * μg))) (hf_int.const_mul (μg ^ 2)),
    integral_sub hg2_int (hg_int.const_mul (2 * μg)),
    integral_const_mul, integral_const_mul, hf.mass]
  dsimp only [μg]
  ring

private lemma perturbMoments_lp_mono {k : ℕ} {f : Vec k → ℝ} (hf : FiberDensity f)
    {w : Vec k → ℝ} (hw_cont : Continuous w) (hw_nn : ∀ y, 0 ≤ w y)
    {B : ℝ} (hw_bdd : ∀ y, w y ≤ B) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) :
    (∫ y, (w y) ^ s₁ * f y) ^ (1 / s₁) ≤ (∫ y, (w y) ^ s₂ * f y) ^ (1 / s₂) := by
  have hs₂ : 0 < s₂ := hs₁.trans_le hs₁₂
  set μ : Measure (Vec k) := densityLaw f
  haveI : IsProbabilityMeasure μ := perturbMoments_isProbabilityMeasure hf
  have hr₁ : 0 ≤ s₁ / s₂ := div_nonneg hs₁.le hs₂.le
  have hr₂ : 0 ≤ 1 - s₁ / s₂ := sub_nonneg.mpr ((div_le_one hs₂).mpr hs₁₂)
  have hr₁₂ : s₁ / s₂ + (1 - s₁ / s₂) = 1 := add_sub_cancel _ _
  have hw₁_cont : Continuous (fun y => (w y) ^ s₁) :=
    (Real.continuous_rpow_const hs₁.le).comp hw_cont
  have hw₂_cont : Continuous (fun y => (w y) ^ s₂) :=
    (Real.continuous_rpow_const hs₂.le).comp hw_cont
  have hw₁_nn : ∀ y, 0 ≤ (w y) ^ s₁ := fun y => Real.rpow_nonneg (hw_nn y) s₁
  have hw₂_nn : ∀ y, 0 ≤ (w y) ^ s₂ := fun y => Real.rpow_nonneg (hw_nn y) s₂
  have hw₁_bdd : ∀ y, (w y) ^ s₁ ≤ (max B 0) ^ s₁ := fun y =>
    Real.rpow_le_rpow (hw_nn y) ((hw_bdd y).trans (le_max_left B 0)) hs₁.le
  have hw₂_bdd : ∀ y, (w y) ^ s₂ ≤ (max B 0) ^ s₂ := fun y =>
    Real.rpow_le_rpow (hw_nn y) ((hw_bdd y).trans (le_max_left B 0)) hs₂.le
  have h_holder := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
    (f := fun y => ENNReal.ofReal ((w y) ^ s₂)) (g := fun _ => (1 : ℝ≥0∞))
    hw₂_cont.measurable.ennreal_ofReal.aemeasurable aemeasurable_const hr₁ hr₂ hr₁₂
  have h_lhs : (∫⁻ y, (ENNReal.ofReal ((w y) ^ s₂)) ^ (s₁ / s₂) *
      (1 : ℝ≥0∞) ^ (1 - s₁ / s₂) ∂μ) = ENNReal.ofReal (∫ y, (w y) ^ s₁ * f y) := by
    rw [← perturbMoments_lintegral_bdd_cont_eq hf hw₁_cont hw₁_nn hw₁_bdd]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.one_rpow, mul_one, ENNReal.ofReal_rpow_of_nonneg (hw₂_nn y) hr₁,
      ← Real.rpow_mul (hw_nn y), mul_div_cancel₀ _ hs₂.ne']
  have h_rhs : (∫⁻ y, ENNReal.ofReal ((w y) ^ s₂) ∂μ) ^ (s₁ / s₂) *
      (∫⁻ _ : Vec k, (1 : ℝ≥0∞) ∂μ) ^ (1 - s₁ / s₂) =
      ENNReal.ofReal ((∫ y, (w y) ^ s₂ * f y) ^ (s₁ / s₂)) := by
    rw [lintegral_const, one_mul, measure_univ, ENNReal.one_rpow, mul_one,
      perturbMoments_lintegral_bdd_cont_eq hf hw₂_cont hw₂_nn hw₂_bdd,
      ← ENNReal.ofReal_rpow_of_nonneg
        (integral_nonneg fun y => mul_nonneg (hw₂_nn y) (hf.nonneg y)) hr₁]
  rw [h_lhs, h_rhs] at h_holder
  have hI₂_nn : 0 ≤ ∫ y, (w y) ^ s₂ * f y :=
    integral_nonneg fun y => mul_nonneg (hw₂_nn y) (hf.nonneg y)
  have hI₁_nn : 0 ≤ ∫ y, (w y) ^ s₁ * f y :=
    integral_nonneg fun y => mul_nonneg (hw₁_nn y) (hf.nonneg y)
  have h_real : (∫ y, (w y) ^ s₁ * f y) ≤ (∫ y, (w y) ^ s₂ * f y) ^ (s₁ / s₂) :=
    (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hI₂_nn _)).mp h_holder
  calc (∫ y, (w y) ^ s₁ * f y) ^ (1 / s₁)
      ≤ ((∫ y, (w y) ^ s₂ * f y) ^ (s₁ / s₂)) ^ (1 / s₁) :=
        Real.rpow_le_rpow hI₁_nn h_real (by positivity)
    _ = (∫ y, (w y) ^ s₂ * f y) ^ (1 / s₂) := by
        rw [← Real.rpow_mul hI₂_nn]
        congr 1
        have h1 : s₁ ≠ 0 := hs₁.ne'
        have h2 : s₂ ≠ 0 := hs₂.ne'
        field_simp

private lemma perturbMoments_holder_step {k : ℕ} {f : Vec k → ℝ} (hf : FiberDensity f)
    {u v : Vec k → ℝ} (hu_cont : Continuous u) (hv_cont : Continuous v)
    (hu_nn : ∀ y, 0 ≤ u y) (hv_nn : ∀ y, 0 ≤ v y)
    {B : ℝ} (hu_bdd : ∀ y, u y ≤ B) (hv_bdd : ∀ y, v y ≤ B)
    {p : ℝ} (hp : 2 < p) :
    (∫ y, (u y) ^ (p - 2) * v y * f y) ≤
      (∫ y, (u y) ^ p * f y) ^ ((p - 2) / p) * (∫ y, (v y) ^ (p / 2) * f y) ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  set μ : Measure (Vec k) := densityLaw f
  have hr₁ : 0 ≤ (p - 2) / p := div_nonneg (by linarith) hp0.le
  have hr₂ : 0 ≤ 2 / p := div_nonneg zero_le_two hp0.le
  have hr₁₂ : (p - 2) / p + 2 / p = 1 := by
    have hp_ne : p ≠ 0 := hp0.ne'
    field_simp
    ring
  have hu_p_cont : Continuous (fun y => (u y) ^ p) :=
    (Real.continuous_rpow_const hp0.le).comp hu_cont
  have hv_p_cont : Continuous (fun y => (v y) ^ (p / 2)) :=
    (Real.continuous_rpow_const (by linarith)).comp hv_cont
  have huv_cont : Continuous (fun y => (u y) ^ (p - 2) * v y) :=
    ((Real.continuous_rpow_const (by linarith)).comp hu_cont).mul hv_cont
  have hu_p_nn : ∀ y, 0 ≤ (u y) ^ p := fun y => Real.rpow_nonneg (hu_nn y) _
  have hv_p_nn : ∀ y, 0 ≤ (v y) ^ (p / 2) := fun y => Real.rpow_nonneg (hv_nn y) _
  have huv_nn : ∀ y, 0 ≤ (u y) ^ (p - 2) * v y :=
    fun y => mul_nonneg (Real.rpow_nonneg (hu_nn y) _) (hv_nn y)
  have hu_p_bdd : ∀ y, (u y) ^ p ≤ (max B 0) ^ p := fun y =>
    Real.rpow_le_rpow (hu_nn y) ((hu_bdd y).trans (le_max_left B 0)) hp0.le
  have hv_p_bdd : ∀ y, (v y) ^ (p / 2) ≤ (max B 0) ^ (p / 2) := fun y =>
    Real.rpow_le_rpow (hv_nn y) ((hv_bdd y).trans (le_max_left B 0)) (by linarith)
  have huv_bdd : ∀ y, (u y) ^ (p - 2) * v y ≤ (max B 0) ^ (p - 2) * max B 0 := fun y =>
    mul_le_mul (Real.rpow_le_rpow (hu_nn y) ((hu_bdd y).trans (le_max_left B 0)) (by linarith))
      ((hv_bdd y).trans (le_max_left B 0)) (hv_nn y) (Real.rpow_nonneg (le_max_right B 0) _)
  have h_holder := ENNReal.lintegral_mul_norm_pow_le (μ := μ)
    (f := fun y => ENNReal.ofReal ((u y) ^ p))
    (g := fun y => ENNReal.ofReal ((v y) ^ (p / 2)))
    hu_p_cont.measurable.ennreal_ofReal.aemeasurable
    hv_p_cont.measurable.ennreal_ofReal.aemeasurable hr₁ hr₂ hr₁₂
  have h_lhs : (∫⁻ y, (ENNReal.ofReal ((u y) ^ p)) ^ ((p - 2) / p) *
      (ENNReal.ofReal ((v y) ^ (p / 2))) ^ (2 / p) ∂μ) =
      ENNReal.ofReal (∫ y, (u y) ^ (p - 2) * v y * f y) := by
    rw [← perturbMoments_lintegral_bdd_cont_eq hf huv_cont huv_nn huv_bdd]
    refine lintegral_congr fun y => ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (hu_p_nn y) hr₁,
      ENNReal.ofReal_rpow_of_nonneg (hv_p_nn y) hr₂,
      ← Real.rpow_mul (hu_nn y), ← Real.rpow_mul (hv_nn y)]
    have he1 : p * ((p - 2) / p) = p - 2 := mul_div_cancel₀ _ hp0.ne'
    have he2 : p / 2 * (2 / p) = 1 := by
      have hp_ne : p ≠ 0 := hp0.ne'
      field_simp
    rw [he1, he2, Real.rpow_one, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hu_nn y) _)]
  have hI_u_nn : 0 ≤ ∫ y, (u y) ^ p * f y :=
    integral_nonneg fun y => mul_nonneg (hu_p_nn y) (hf.nonneg y)
  have hI_v_nn : 0 ≤ ∫ y, (v y) ^ (p / 2) * f y :=
    integral_nonneg fun y => mul_nonneg (hv_p_nn y) (hf.nonneg y)
  have h_rhs : (∫⁻ y, ENNReal.ofReal ((u y) ^ p) ∂μ) ^ ((p - 2) / p) *
      (∫⁻ y, ENNReal.ofReal ((v y) ^ (p / 2)) ∂μ) ^ (2 / p) =
      ENNReal.ofReal ((∫ y, (u y) ^ p * f y) ^ ((p - 2) / p) *
        (∫ y, (v y) ^ (p / 2) * f y) ^ (2 / p)) := by
    rw [perturbMoments_lintegral_bdd_cont_eq hf hu_p_cont hu_p_nn hu_p_bdd,
      perturbMoments_lintegral_bdd_cont_eq hf hv_p_cont hv_p_nn hv_p_bdd,
      ENNReal.ofReal_rpow_of_nonneg hI_u_nn hr₁,
      ENNReal.ofReal_rpow_of_nonneg hI_v_nn hr₂,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hI_u_nn _)]
  rw [h_lhs, h_rhs] at h_holder
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (Real.rpow_nonneg hI_u_nn _) (Real.rpow_nonneg hI_v_nn _))).mp h_holder

private lemma perturbMoments_minkowski_sum {k : ℕ} {f : Vec k → ℝ} (hf : FiberDensity f)
    {u : Fin k → Vec k → ℝ} (hu_cont : ∀ i, Continuous (u i))
    (hu_nn : ∀ i y, 0 ≤ u i y) {B : ℝ} (hu_bdd : ∀ i y, u i y ≤ B)
    {r : ℝ} (hr : 1 ≤ r) :
    (∫ y, (∑ i, u i y) ^ r * f y) ^ (1 / r) ≤
      ∑ i, (∫ y, (u i y) ^ r * f y) ^ (1 / r) := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hr_inv : 0 ≤ 1 / r := by positivity
  set μ : Measure (Vec k) := densityLaw f
  have h_el : ∀ (w : Vec k → ℝ) (Bw : ℝ), Continuous w → (∀ y, 0 ≤ w y) → (∀ y, w y ≤ Bw) →
      eLpNorm' w r μ = ENNReal.ofReal ((∫ y, (w y) ^ r * f y) ^ (1 / r)) := by
    intro w Bw hw_c hw_n hw_b
    have hwr_c : Continuous (fun y => (w y) ^ r) := (Real.continuous_rpow_const hr0.le).comp hw_c
    have hwr_n : ∀ y, 0 ≤ (w y) ^ r := fun y => Real.rpow_nonneg (hw_n y) r
    have hwr_b : ∀ y, (w y) ^ r ≤ (max Bw 0) ^ r := fun y =>
      Real.rpow_le_rpow (hw_n y) ((hw_b y).trans (le_max_left Bw 0)) hr0.le
    rw [eLpNorm'_eq_lintegral_enorm]
    have h_congr : (∫⁻ y, ‖w y‖ₑ ^ r ∂μ) = ∫⁻ y, ENNReal.ofReal ((w y) ^ r) ∂μ := by
      refine lintegral_congr fun y => ?_
      rw [Real.enorm_eq_ofReal (hw_n y), ← ENNReal.ofReal_rpow_of_nonneg (hw_n y) hr0.le]
    rw [h_congr, perturbMoments_lintegral_bdd_cont_eq hf hwr_c hwr_n hwr_b,
      ← ENNReal.ofReal_rpow_of_nonneg
        (integral_nonneg fun y => mul_nonneg (hwr_n y) (hf.nonneg y)) hr_inv]
  have h_tri : eLpNorm' (∑ i : Fin k, u i) r μ ≤ ∑ i : Fin k, eLpNorm' (u i) r μ :=
    eLpNorm'_sum_le (fun i _ => (hu_cont i).measurable.aestronglyMeasurable) hr
  have h_sum_eq : (∑ i : Fin k, u i) = (fun y => ∑ i : Fin k, u i y) := by
    ext y; simp
  rw [h_sum_eq,
    h_el (fun y => ∑ i : Fin k, u i y) (∑ _i : Fin k, max B 0)
      (continuous_finsetSum _ fun i _ => hu_cont i)
      (fun y => Finset.sum_nonneg fun i _ => hu_nn i y)
      (fun y => Finset.sum_le_sum fun i _ => (hu_bdd i y).trans (le_max_left B 0))] at h_tri
  have h_rhs : (∑ i : Fin k, eLpNorm' (u i) r μ) =
      ENNReal.ofReal (∑ i : Fin k, (∫ y, (u i y) ^ r * f y) ^ (1 / r)) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ =>
      Real.rpow_nonneg (integral_nonneg fun y =>
        mul_nonneg (Real.rpow_nonneg (hu_nn i y) r) (hf.nonneg y)) _]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact h_el (u i) B (hu_cont i) (hu_nn i) (hu_bdd i)
  rw [h_rhs] at h_tri
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun i _ =>
    Real.rpow_nonneg (integral_nonneg fun y =>
      mul_nonneg (Real.rpow_nonneg (hu_nn i y) r) (hf.nonneg y)) _)).mp h_tri

private lemma perturbMoments_step_algebra {p A Bh D : ℝ} (hp : 2 < p)
    (hA : 0 ≤ A) (hBh : 0 ≤ Bh) (hD : 0 ≤ D)
    (h : A - Bh ^ 2 ≤ D * A ^ ((p - 2) / p)) :
    A ^ (2 / p) ≤ Bh ^ (4 / p) + D := by
  have hp0 : 0 < p := by linarith
  have hp_ne : p ≠ 0 := hp0.ne'
  set u : ℝ := A ^ (2 / p)
  set v : ℝ := Bh ^ (4 / p)
  have hu0 : 0 ≤ u := Real.rpow_nonneg hA _
  have hv0 : 0 ≤ v := Real.rpow_nonneg hBh _
  by_cases huv : u ≤ v
  · linarith
  · push_neg at huv
    have hu_pos : 0 < u := hv0.trans_lt huv
    have hu_pow : u ^ (p / 2) = A := by
      dsimp [u]
      rw [← Real.rpow_mul hA]
      have : (2 / p) * (p / 2) = 1 := by field_simp
      rw [this, Real.rpow_one]
    have hu_pow1 : u ^ (p / 2 - 1) = A ^ ((p - 2) / p) := by
      dsimp [u]
      rw [← Real.rpow_mul hA]
      congr 1
      field_simp
    have hv_pow : v ^ (p / 2) = Bh ^ 2 := by
      dsimp [v]
      rw [← Real.rpow_mul hBh]
      have : (4 / p) * (p / 2) = ((2 : ℕ) : ℝ) := by
        push_cast
        field_simp
        ring
      rw [this, Real.rpow_natCast]
    have hv_le : v ^ (p / 2) ≤ v * u ^ (p / 2 - 1) := by
      rcases hv0.eq_or_lt with hveq | hv_pos
      · rw [← hveq, Real.zero_rpow (by linarith), zero_mul]
      · have hv_split : v ^ (p / 2) = v * v ^ (p / 2 - 1) := by
          calc v ^ (p / 2) = v ^ ((p / 2 - 1) + 1) := by congr 1; ring
            _ = v ^ (p / 2 - 1) * v := Real.rpow_add_one hv_pos.ne' (p / 2 - 1)
            _ = v * v ^ (p / 2 - 1) := mul_comm _ _
        rw [hv_split]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow hv0 huv.le (by linarith)) hv0
    have hu_split : u ^ (p / 2) = u * u ^ (p / 2 - 1) := by
      calc u ^ (p / 2) = u ^ ((p / 2 - 1) + 1) := by congr 1; ring
        _ = u ^ (p / 2 - 1) * u := Real.rpow_add_one hu_pos.ne' (p / 2 - 1)
        _ = u * u ^ (p / 2 - 1) := mul_comm _ _
    have h_comb : u * u ^ (p / 2 - 1) ≤ (v + D) * u ^ (p / 2 - 1) := by
      calc u * u ^ (p / 2 - 1)
          = A := by rw [← hu_split, hu_pow]
        _ ≤ Bh ^ 2 + D * A ^ ((p - 2) / p) := by linarith
        _ = v ^ (p / 2) + D * u ^ (p / 2 - 1) := by rw [hv_pow, hu_pow1]
        _ ≤ v * u ^ (p / 2 - 1) + D * u ^ (p / 2 - 1) := by linarith
        _ = (v + D) * u ^ (p / 2 - 1) := by ring
    exact le_of_mul_le_mul_right h_comb (Real.rpow_pos_of_pos hu_pos _)

open scoped ContDiff in
private lemma perturbMoments_smooth_power_step {k : ℕ} {β : Vec k → ℝ}
    (hβ : ContDiff ℝ ∞ β) {B : ℝ} (hB0 : 0 ≤ B)
    (hβ_bdd : ∀ x, |β x| ≤ B) (hβ_grad : ∀ x, Inputs.gradSq β x ≤ B)
    {p ε : ℝ} (hp : 2 < p) (hε : 0 < ε) :
    let g : Vec k → ℝ := fun y => ((β y) ^ 2 + ε ^ 2) ^ (p / 4)
    ContDiff ℝ ∞ g ∧
    (∃ Bg : ℝ, ∀ x, |g x| ≤ Bg ∧ Inputs.gradSq g x ≤ Bg) ∧
    (∀ x, Inputs.gradSq g x ≤
      (p ^ 2 / 4) * ((β x) ^ 2 + ε ^ 2) ^ (p / 2 - 1) * Inputs.gradSq β x) := by
  intro g
  have hpos : ∀ x, 0 < (β x) ^ 2 + ε ^ 2 := fun x => by positivity
  have hg_smooth : ContDiff ℝ ∞ g :=
    ((hβ.pow 2).add contDiff_const).rpow_const_of_ne fun x => (hpos x).ne'
  have hβ_diff : Differentiable ℝ β := hβ.differentiable (by simp)
  have hg_grad_le : ∀ x, Inputs.gradSq g x ≤
      (p ^ 2 / 4) * ((β x) ^ 2 + ε ^ 2) ^ (p / 2 - 1) * Inputs.gradSq β x := by
    intro x
    have h1 : HasFDerivAt β (fderiv ℝ β x) x := (hβ_diff x).hasFDerivAt
    have h2 : HasFDerivAt (fun y => (β y) ^ 2 + ε ^ 2)
        (β x • fderiv ℝ β x + β x • fderiv ℝ β x) x := by
      simpa only [← sq, add_zero] using (h1.fun_mul h1).fun_add (hasFDerivAt_const (ε ^ 2) x)
    have h3 : HasFDerivAt g
        (((p / 4) * ((β x) ^ 2 + ε ^ 2) ^ (p / 4 - 1)) •
          (β x • fderiv ℝ β x + β x • fderiv ℝ β x)) x :=
      h2.rpow_const (Or.inl (hpos x).ne')
    have hfd : ∀ i : Fin k, fderiv ℝ g x (Pi.single i 1) =
        ((p / 2) * ((β x) ^ 2 + ε ^ 2) ^ (p / 4 - 1) * β x) *
          fderiv ℝ β x (Pi.single i 1) := by
      intro i
      rw [h3.fderiv]
      simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul]
      ring
    have hgsq : Inputs.gradSq g x =
        ((p / 2) * ((β x) ^ 2 + ε ^ 2) ^ (p / 4 - 1) * β x) ^ 2 * Inputs.gradSq β x := by
      unfold Inputs.gradSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hfd i, mul_pow]
    rw [hgsq]
    have hgrad_nn : 0 ≤ Inputs.gradSq β x :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    refine mul_le_mul_of_nonneg_right ?_ hgrad_nn
    set a : ℝ := (β x) ^ 2 + ε ^ 2
    have ha_pos : 0 < a := hpos x
    have hpow_sq : (a ^ (p / 4 - 1)) ^ 2 = a ^ (p / 2 - 2) := by
      rw [← Real.rpow_natCast (a ^ (p / 4 - 1)) 2, ← Real.rpow_mul ha_pos.le]
      congr 1
      push_cast
      ring
    have hfac : ((p / 2) * a ^ (p / 4 - 1) * β x) ^ 2 =
        (p ^ 2 / 4) * (a ^ (p / 2 - 2) * (β x) ^ 2) := by
      calc ((p / 2) * a ^ (p / 4 - 1) * β x) ^ 2
          = (p ^ 2 / 4) * ((a ^ (p / 4 - 1)) ^ 2 * (β x) ^ 2) := by ring
        _ = (p ^ 2 / 4) * (a ^ (p / 2 - 2) * (β x) ^ 2) := by rw [hpow_sq]
    rw [hfac]
    have hβ_le_a : (β x) ^ 2 ≤ a := by dsimp [a]; linarith [sq_nonneg ε]
    have ha_step : a ^ (p / 2 - 2) * (β x) ^ 2 ≤ a ^ (p / 2 - 1) := by
      calc a ^ (p / 2 - 2) * (β x) ^ 2
          ≤ a ^ (p / 2 - 2) * a :=
            mul_le_mul_of_nonneg_left hβ_le_a (Real.rpow_nonneg ha_pos.le _)
        _ = a ^ ((p / 2 - 2) + 1) := (Real.rpow_add_one ha_pos.ne' (p / 2 - 2)).symm
        _ = a ^ (p / 2 - 1) := by congr 1; ring
    exact mul_le_mul_of_nonneg_left ha_step (by positivity)
  refine ⟨hg_smooth, ⟨max ((B ^ 2 + ε ^ 2) ^ (p / 4))
    ((p ^ 2 / 4) * (B ^ 2 + ε ^ 2) ^ (p / 2 - 1) * B), fun x => ⟨?_, ?_⟩⟩, hg_grad_le⟩
  · have h_a_le : (β x) ^ 2 + ε ^ 2 ≤ B ^ 2 + ε ^ 2 := by
      have : (β x) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs (β x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hβ_bdd x) 2
      linarith
    have hg_nn : 0 ≤ g x := Real.rpow_nonneg (hpos x).le _
    rw [abs_of_nonneg hg_nn]
    exact (Real.rpow_le_rpow (hpos x).le h_a_le (by linarith)).trans (le_max_left _ _)
  · have h_a_le : (β x) ^ 2 + ε ^ 2 ≤ B ^ 2 + ε ^ 2 := by
      have : (β x) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs (β x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hβ_bdd x) 2
      linarith
    have hgrad_nn : 0 ≤ Inputs.gradSq β x := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h1 : (p ^ 2 / 4) * ((β x) ^ 2 + ε ^ 2) ^ (p / 2 - 1) ≤
        (p ^ 2 / 4) * (B ^ 2 + ε ^ 2) ^ (p / 2 - 1) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (hpos x).le h_a_le (by linarith)) (by positivity)
    have h2 : (p ^ 2 / 4) * ((β x) ^ 2 + ε ^ 2) ^ (p / 2 - 1) * Inputs.gradSq β x ≤
        (p ^ 2 / 4) * (B ^ 2 + ε ^ 2) ^ (p / 2 - 1) * B :=
      mul_le_mul h1 (hβ_grad x) hgrad_nn (by positivity)
    exact (hg_grad_le x).trans (h2.trans (le_max_right _ _))

open scoped ContDiff in
private lemma perturbMoments_poincare_power {k : ℕ} {f : Vec k → ℝ} (hf : FiberDensity f)
    {C₀ R : ℝ} (hC₀ : 0 < C₀) (hR : 0 ≤ R)
    (hP : ∀ b : Vec k → ℝ, ContDiff ℝ ∞ b →
      (∃ B : ℝ, ∀ x, |b x| ≤ B ∧ Inputs.gradSq b x ≤ B) →
        (∫ y, (b y - ∫ z, b z * f z) ^ 2 * f y) ≤ C₀ * R * ∫ y, Inputs.gradSq b y * f y)
    {β : Vec k → ℝ} (hβ : ContDiff ℝ ∞ β) {B : ℝ} (hB0 : 0 ≤ B)
    (hβ_bdd : ∀ x, |β x| ≤ B) (hβ_grad : ∀ x, Inputs.gradSq β x ≤ B)
    {p : ℝ} (hp : 2 < p) :
    (∫ y, |β y| ^ p * f y) - (∫ z, |β z| ^ (p / 2) * f z) ^ 2 ≤
      (C₀ * R * p ^ 2 / 4) * ∫ y, |β y| ^ (p - 2) * Inputs.gradSq β y * f y := by
  have hf_int : Integrable f := perturbMoments_integrable_of_fiberDensity hf
  have hβ_cont : Continuous β := hβ.continuous
  have hgrad_cont : Continuous (Inputs.gradSq β) :=
    continuous_finsetSum _ fun i _ =>
      (((hβ.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2)
  have hgrad_nn : ∀ y, 0 ≤ Inputs.gradSq β y :=
    fun y => Finset.sum_nonneg fun i _ => sq_nonneg _
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp [ε]; positivity
  have hε_le : ∀ n, (ε n) ^ 2 ≤ 1 := fun n => by
    have h1 : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have h2 : ε n ≤ 1 := (div_le_one (by positivity)).mpr h1
    have h3 : 0 ≤ ε n := (hε_pos n).le
    nlinarith
  have hε_sq_tendsto : Filter.Tendsto (fun n => (ε n) ^ 2) Filter.atTop (nhds 0) := by
    simpa only [ε, sq, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have h_pow_lim : ∀ (y : Vec k) (s : ℝ), 0 ≤ s →
      Filter.Tendsto (fun n => ((β y) ^ 2 + (ε n) ^ 2) ^ s) Filter.atTop
        (nhds (|β y| ^ (2 * s))) := by
    intro y s hs
    have hbase : Filter.Tendsto (fun n => (β y) ^ 2 + (ε n) ^ 2) Filter.atTop
        (nhds ((β y) ^ 2)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hε_sq_tendsto
    have hrpow := ((Real.continuous_rpow_const hs).tendsto ((β y) ^ 2)).comp hbase
    have htarget : ((β y) ^ 2) ^ s = |β y| ^ (2 * s) := by
      rw [← sq_abs (β y), ← Real.rpow_natCast |β y| 2, ← Real.rpow_mul (abs_nonneg _)]
      push_cast
      rfl
    simpa only [Function.comp_def, htarget] using hrpow
  have ha_le_all : ∀ n y, (β y) ^ 2 + (ε n) ^ 2 ≤ B ^ 2 + 1 := fun n y => by
    have : (β y) ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (β y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hβ_bdd y) 2
    linarith [hε_le n]
  have h_step_n : ∀ n : ℕ,
      (∫ y, ((β y) ^ 2 + (ε n) ^ 2) ^ (p / 2) * f y) -
        (∫ z, ((β z) ^ 2 + (ε n) ^ 2) ^ (p / 4) * f z) ^ 2 ≤
      (C₀ * R * p ^ 2 / 4) *
        ∫ y, ((β y) ^ 2 + (ε n) ^ 2) ^ (p / 2 - 1) * Inputs.gradSq β y * f y := by
    intro n
    obtain ⟨hg_smooth, hg_bdd_ex, hg_grad_le⟩ :=
      perturbMoments_smooth_power_step hβ hB0 hβ_bdd hβ_grad hp (hε_pos n)
    let g : Vec k → ℝ := fun y => ((β y) ^ 2 + (ε n) ^ 2) ^ (p / 4)
    have hPn := hP g hg_smooth hg_bdd_ex
    obtain ⟨Bg, hBg⟩ := hg_bdd_ex
    rw [perturbMoments_var_eq hf hg_smooth.continuous (fun y => (hBg y).1)] at hPn
    have hg_sq : (fun y => (g y) ^ 2 * f y) =
        fun y => ((β y) ^ 2 + (ε n) ^ 2) ^ (p / 2) * f y := by
      ext y
      dsimp [g]
      have ha : 0 ≤ (β y) ^ 2 + (ε n) ^ 2 := by positivity
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha]
      congr 1
      push_cast
      ring
    rw [hg_sq] at hPn
    have h_int_lhs : Integrable (fun y => Inputs.gradSq g y * f y) := by
      refine perturbMoments_integrable_bdd_mul (B := Bg) hf ?_ (fun y => ?_)
      · exact (continuous_finsetSum _ fun i _ =>
          (((hg_smooth.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2)
          ).measurable.aestronglyMeasurable
      · have hgrad_g_nn : 0 ≤ Inputs.gradSq g y := Finset.sum_nonneg fun i _ => sq_nonneg _
        rw [abs_of_nonneg hgrad_g_nn]
        exact (hBg y).2
    have h_rhs_cont : Continuous (fun y => ((β y) ^ 2 + (ε n) ^ 2) ^ (p / 2 - 1) *
        Inputs.gradSq β y) :=
      (((Real.continuous_rpow_const (by linarith)).comp
        ((hβ_cont.pow 2).add continuous_const)).mul hgrad_cont)
    have h_rhs_bdd : ∀ y, |((β y) ^ 2 + (ε n) ^ 2) ^ (p / 2 - 1) * Inputs.gradSq β y| ≤
        (B ^ 2 + 1) ^ (p / 2 - 1) * B := by
      intro y
      have h1 : 0 ≤ ((β y) ^ 2 + (ε n) ^ 2) ^ (p / 2 - 1) :=
        Real.rpow_nonneg (by positivity) _
      rw [abs_of_nonneg (mul_nonneg h1 (hgrad_nn y))]
      exact mul_le_mul (Real.rpow_le_rpow (by positivity) (ha_le_all n y) (by linarith))
        (hβ_grad y) (hgrad_nn y) (Real.rpow_nonneg (by positivity) _)
    have h_int_rhs : Integrable (fun y => (p ^ 2 / 4) *
        (((β y) ^ 2 + (ε n) ^ 2) ^ (p / 2 - 1) * Inputs.gradSq β y * f y)) :=
      (perturbMoments_integrable_bdd_mul hf h_rhs_cont.measurable.aestronglyMeasurable
        h_rhs_bdd).const_mul (p ^ 2 / 4)
    have h_mono : (∫ y, Inputs.gradSq g y * f y) ≤
        (p ^ 2 / 4) * ∫ y, ((β y) ^ 2 + (ε n) ^ 2) ^ (p / 2 - 1) * Inputs.gradSq β y * f y := by
      rw [← integral_const_mul]
      refine integral_mono h_int_lhs h_int_rhs fun y => ?_
      have := mul_le_mul_of_nonneg_right (hg_grad_le y) (hf.nonneg y)
      linarith
    calc (∫ y, ((β y) ^ 2 + (ε n) ^ 2) ^ (p / 2) * f y) -
            (∫ z, ((β z) ^ 2 + (ε n) ^ 2) ^ (p / 4) * f z) ^ 2
        ≤ C₀ * R * ∫ y, Inputs.gradSq g y * f y := hPn
      _ ≤ C₀ * R * ((p ^ 2 / 4) *
            ∫ y, ((β y) ^ 2 + (ε n) ^ 2) ^ (p / 2 - 1) * Inputs.gradSq β y * f y) :=
          mul_le_mul_of_nonneg_left h_mono (mul_nonneg hC₀.le hR)
      _ = (C₀ * R * p ^ 2 / 4) *
            ∫ y, ((β y) ^ 2 + (ε n) ^ 2) ^ (p / 2 - 1) * Inputs.gradSq β y * f y := by ring
  have hT1 : Filter.Tendsto
      (fun n => ∫ y, ((β y) ^ 2 + (ε n) ^ 2) ^ (p / 2) * f y)
      Filter.atTop (nhds (∫ y, |β y| ^ p * f y)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => (B ^ 2 + 1) ^ (p / 2) * f y) ?_ (hf_int.const_mul _) ?_ ?_
    · intro n
      exact ((((Real.continuous_rpow_const (by linarith)).comp
        ((hβ_cont.pow 2).add continuous_const)).measurable.fun_mul
        hf.measurable)).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (hf.nonneg y))]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (ha_le_all n y) (by linarith)) (hf.nonneg y)
    · refine Filter.Eventually.of_forall fun y => ?_
      have hl := (h_pow_lim y (p / 2) (by linarith)).mul (tendsto_const_nhds (x := f y))
      have hexp : 2 * (p / 2) = p := by ring
      simpa only [hexp] using hl
  have hT2 : Filter.Tendsto
      (fun n => ∫ z, ((β z) ^ 2 + (ε n) ^ 2) ^ (p / 4) * f z)
      Filter.atTop (nhds (∫ z, |β z| ^ (p / 2) * f z)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun z => (B ^ 2 + 1) ^ (p / 4) * f z) ?_ (hf_int.const_mul _) ?_ ?_
    · intro n
      exact ((((Real.continuous_rpow_const (by linarith)).comp
        ((hβ_cont.pow 2).add continuous_const)).measurable.fun_mul
        hf.measurable)).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun z => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
        (hf.nonneg z))]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (by positivity) (ha_le_all n z) (by linarith)) (hf.nonneg z)
    · refine Filter.Eventually.of_forall fun z => ?_
      have hl := (h_pow_lim z (p / 4) (by linarith)).mul (tendsto_const_nhds (x := f z))
      have hexp : 2 * (p / 4) = p / 2 := by ring
      simpa only [hexp] using hl
  have hT3 : Filter.Tendsto
      (fun n => ∫ y, ((β y) ^ 2 + (ε n) ^ 2) ^ (p / 2 - 1) * Inputs.gradSq β y * f y)
      Filter.atTop (nhds (∫ y, |β y| ^ (p - 2) * Inputs.gradSq β y * f y)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => ((B ^ 2 + 1) ^ (p / 2 - 1) * B) * f y) ?_ (hf_int.const_mul _) ?_ ?_
    · intro n
      exact (((((Real.continuous_rpow_const (by linarith)).comp
        ((hβ_cont.pow 2).add continuous_const)).mul hgrad_cont).measurable.fun_mul
        hf.measurable)).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun y => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg
        (Real.rpow_nonneg (by positivity) _) (hgrad_nn y)) (hf.nonneg y))]
      refine mul_le_mul_of_nonneg_right ?_ (hf.nonneg y)
      exact mul_le_mul (Real.rpow_le_rpow (by positivity) (ha_le_all n y) (by linarith))
        (hβ_grad y) (hgrad_nn y) (Real.rpow_nonneg (by positivity) _)
    · refine Filter.Eventually.of_forall fun y => ?_
      have hl := ((h_pow_lim y (p / 2 - 1) (by linarith)).mul
        (tendsto_const_nhds (x := Inputs.gradSq β y))).mul (tendsto_const_nhds (x := f y))
      have hexp : 2 * (p / 2 - 1) = p - 2 := by ring
      simpa only [hexp] using hl
  have h_lhs_lim : Filter.Tendsto
      (fun n => (∫ y, ((β y) ^ 2 + (ε n) ^ 2) ^ (p / 2) * f y) -
        (∫ z, ((β z) ^ 2 + (ε n) ^ 2) ^ (p / 4) * f z) ^ 2)
      Filter.atTop (nhds ((∫ y, |β y| ^ p * f y) - (∫ z, |β z| ^ (p / 2) * f z) ^ 2)) := by
    simpa only [sq] using hT1.sub (hT2.mul hT2)
  have h_rhs_lim : Filter.Tendsto
      (fun n => (C₀ * R * p ^ 2 / 4) *
        ∫ y, ((β y) ^ 2 + (ε n) ^ 2) ^ (p / 2 - 1) * Inputs.gradSq β y * f y)
      Filter.atTop
      (nhds ((C₀ * R * p ^ 2 / 4) * ∫ y, |β y| ^ (p - 2) * Inputs.gradSq β y * f y)) :=
    tendsto_const_nhds.mul hT3
  exact le_of_tendsto_of_tendsto' h_lhs_lim h_rhs_lim h_step_n

open scoped ContDiff in
private lemma perturbMoments_bootstrap_bounded {k : ℕ} {f : Vec k → ℝ} (hf : FiberDensity f)
    {C₀ R : ℝ} (hC₀ : 0 < C₀) (hR : 0 ≤ R)
    (hP : ∀ b : Vec k → ℝ, ContDiff ℝ ∞ b →
      (∃ B : ℝ, ∀ x, |b x| ≤ B ∧ Inputs.gradSq b x ≤ B) →
        (∫ y, (b y - ∫ z, b z * f z) ^ 2 * f y) ≤ C₀ * R * ∫ y, Inputs.gradSq b y * f y)
    {β : Vec k → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hβ_bound : ∃ B : ℝ, ∀ x, |β x| ≤ B ∧ Inputs.gradSq β x ≤ B)
    (hβ_mean : (∫ z, β z * f z) = 0)
    {q : ℝ} (hq : 2 ≤ q) :
    (∫ y, |β y| ^ q * f y) ≤
      (Real.sqrt C₀ * q * Real.sqrt R) ^ q * ∫ y, (Inputs.gradSq β y) ^ (q / 2) * f y := by
  obtain ⟨B₀, hB₀⟩ := hβ_bound
  let B : ℝ := max B₀ 0
  have hB0 : 0 ≤ B := le_max_right B₀ 0
  have hβ_bdd : ∀ x, |β x| ≤ B := fun x => (hB₀ x).1.trans (le_max_left B₀ 0)
  have hβ_grad : ∀ x, Inputs.gradSq β x ≤ B := fun x => (hB₀ x).2.trans (le_max_left B₀ 0)
  have hβ_cont : Continuous β := hβ.continuous
  have habs_cont : Continuous (fun y => |β y|) := hβ_cont.abs
  have hgrad_cont : Continuous (Inputs.gradSq β) :=
    continuous_finsetSum _ fun i _ =>
      (((hβ.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2)
  have hgrad_nn : ∀ y, 0 ≤ Inputs.gradSq β y :=
    fun y => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hI_grad_nn : 0 ≤ ∫ y, (Inputs.gradSq β y) ^ (q / 2) * f y :=
    integral_nonneg fun y =>
      mul_nonneg (Real.rpow_nonneg (hgrad_nn y) _) (hf.nonneg y)
  set G₂ : ℝ := (∫ y, (Inputs.gradSq β y) ^ (q / 2) * f y) ^ (2 / q)
  have hG₂_nn : 0 ≤ G₂ := Real.rpow_nonneg hI_grad_nn _
  have hG_one : (∫ y, Inputs.gradSq β y * f y) ≤ G₂ := by
    have hm := perturbMoments_lp_mono hf hgrad_cont hgrad_nn hβ_grad zero_lt_one
      (by linarith : (1 : ℝ) ≤ q / 2)
    have hq_div : (1 : ℝ) / (q / 2) = 2 / q := by ring
    simpa only [div_one, Real.rpow_one, hq_div] using hm
  have hG_p : ∀ p : ℝ, 2 < p → p ≤ q →
      (∫ y, (Inputs.gradSq β y) ^ (p / 2) * f y) ^ (2 / p) ≤ G₂ := by
    intro p hp hpq
    have hm := perturbMoments_lp_mono hf hgrad_cont hgrad_nn hβ_grad
      (by linarith : (0 : ℝ) < p / 2) (by linarith : p / 2 ≤ q / 2)
    have hp_div : (1 : ℝ) / (p / 2) = 2 / p := by ring
    have hq_div : (1 : ℝ) / (q / 2) = 2 / q := by ring
    rwa [hp_div, hq_div] at hm
  have h_base2 : ∀ p : ℝ, 1 ≤ p → p ≤ 2 →
      (∫ y, |β y| ^ p * f y) ^ (2 / p) ≤ C₀ * R * G₂ := by
    intro p hp1 hp2
    have hm := perturbMoments_lp_mono hf habs_cont (fun y => abs_nonneg _) hβ_bdd
      (zero_lt_one.trans_le hp1) hp2
    have hIp_nn : 0 ≤ ∫ y, |β y| ^ p * f y :=
      integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hf.nonneg y)
    have hI2_nn : 0 ≤ ∫ y, |β y| ^ (2 : ℝ) * f y :=
      integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hf.nonneg y)
    have hm_sq := Real.rpow_le_rpow (Real.rpow_nonneg hIp_nn _) hm zero_le_two
    have hlhs : ((∫ y, |β y| ^ p * f y) ^ (1 / p)) ^ (2 : ℝ) =
        (∫ y, |β y| ^ p * f y) ^ (2 / p) := by
      rw [← Real.rpow_mul hIp_nn]
      congr 1; ring
    have hrhs : ((∫ y, |β y| ^ (2 : ℝ) * f y) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) =
        ∫ y, (β y - ∫ z, β z * f z) ^ 2 * f y := by
      rw [← Real.rpow_mul hI2_nn]
      have h12 : (1 / (2 : ℝ)) * 2 = 1 := by norm_num
      rw [h12, Real.rpow_one]
      refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
      dsimp only
      rw [hβ_mean, sub_zero, Real.rpow_two, sq_abs]
    rw [hlhs, hrhs] at hm_sq
    exact hm_sq.trans ((hP β hβ ⟨B₀, hB₀⟩).trans
      (mul_le_mul_of_nonneg_left hG_one (mul_nonneg hC₀.le hR)))
  have h_ind : ∀ (n : ℕ) (p : ℝ), 1 ≤ p → p ≤ q → p ≤ 2 * (2 : ℝ) ^ n →
      (∫ y, |β y| ^ p * f y) ^ (2 / p) ≤
        C₀ * R * G₂ * (1 + perturbMoments_geomSum n * (p ^ 2 / 4)) := by
    intro n
    induction n with
    | zero =>
      intro p hp1 _ hpn
      simp only [pow_zero, mul_one] at hpn
      simpa only [perturbMoments_geomSum, zero_mul, add_zero, mul_one] using h_base2 p hp1 hpn
    | succ n ih =>
      intro p hp1 hpq hpn
      by_cases hp2 : p ≤ 2
      · have h_nonneg : 0 ≤ C₀ * R * G₂ *
            (perturbMoments_geomSum (n + 1) * (p ^ 2 / 4)) :=
          mul_nonneg (mul_nonneg (mul_nonneg hC₀.le hR) hG₂_nn)
            (mul_nonneg (perturbMoments_geomSum_bounds (n + 1)).1 (by positivity))
        linarith [h_base2 p hp1 hp2]
      · push_neg at hp2
        have h_half := ih (p / 2) (by linarith) (by linarith) (by rw [pow_succ] at hpn; linarith)
        have h_exp4 : 2 / (p / 2) = 4 / p := by ring
        rw [h_exp4] at h_half
        have h_pp := perturbMoments_poincare_power hf hC₀ hR hP hβ hB0 hβ_bdd hβ_grad hp2
        have h_hold := perturbMoments_holder_step hf habs_cont hgrad_cont
          (fun y => abs_nonneg _) hgrad_nn hβ_bdd hβ_grad hp2
        have hAp_nn : 0 ≤ ∫ y, |β y| ^ p * f y :=
          integral_nonneg fun y =>
            mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hf.nonneg y)
        have hBh_nn : 0 ≤ ∫ z, |β z| ^ (p / 2) * f z :=
          integral_nonneg fun z =>
            mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hf.nonneg z)
        have h_comb : (∫ y, |β y| ^ p * f y) - (∫ z, |β z| ^ (p / 2) * f z) ^ 2 ≤
            ((C₀ * R * p ^ 2 / 4) * G₂) * (∫ y, |β y| ^ p * f y) ^ ((p - 2) / p) := by
          calc (∫ y, |β y| ^ p * f y) - (∫ z, |β z| ^ (p / 2) * f z) ^ 2
              ≤ (C₀ * R * p ^ 2 / 4) *
                  ∫ y, |β y| ^ (p - 2) * Inputs.gradSq β y * f y := h_pp
            _ ≤ (C₀ * R * p ^ 2 / 4) *
                  ((∫ y, |β y| ^ p * f y) ^ ((p - 2) / p) *
                    (∫ y, (Inputs.gradSq β y) ^ (p / 2) * f y) ^ (2 / p)) :=
                mul_le_mul_of_nonneg_left h_hold (by positivity)
            _ ≤ (C₀ * R * p ^ 2 / 4) *
                  ((∫ y, |β y| ^ p * f y) ^ ((p - 2) / p) * G₂) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hG_p p hp2 hpq) (Real.rpow_nonneg hAp_nn _))
                  (by positivity)
            _ = ((C₀ * R * p ^ 2 / 4) * G₂) *
                  (∫ y, |β y| ^ p * f y) ^ ((p - 2) / p) := by ring
        have h_alg := perturbMoments_step_algebra hp2 hAp_nn hBh_nn
          (mul_nonneg (by positivity) hG₂_nn) h_comb
        calc (∫ y, |β y| ^ p * f y) ^ (2 / p)
            ≤ (∫ z, |β z| ^ (p / 2) * f z) ^ (4 / p) + (C₀ * R * p ^ 2 / 4) * G₂ := h_alg
          _ ≤ C₀ * R * G₂ * (1 + perturbMoments_geomSum n * ((p / 2) ^ 2 / 4)) +
                (C₀ * R * p ^ 2 / 4) * G₂ := by linarith
          _ = C₀ * R * G₂ * (1 + perturbMoments_geomSum (n + 1) * (p ^ 2 / 4)) := by
              simp only [perturbMoments_geomSum]
              ring
  have hq_pos : 0 < q := by linarith
  have h_at_q := h_ind (Nat.ceil q) q (by linarith) le_rfl
    ((Nat.le_ceil q).trans (perturbMoments_nat_le_two_mul_pow (Nat.ceil q)).2)
  have h_factor_le : 1 + perturbMoments_geomSum (Nat.ceil q) * (q ^ 2 / 4) ≤ q ^ 2 := by
    have hgs := (perturbMoments_geomSum_bounds (Nat.ceil q)).2
    nlinarith
  have h_sq_bound : (∫ y, |β y| ^ q * f y) ^ (2 / q) ≤ (C₀ * q ^ 2 * R) * G₂ := by
    calc (∫ y, |β y| ^ q * f y) ^ (2 / q)
        ≤ C₀ * R * G₂ * (1 + perturbMoments_geomSum (Nat.ceil q) * (q ^ 2 / 4)) := h_at_q
      _ ≤ C₀ * R * G₂ * q ^ 2 :=
          mul_le_mul_of_nonneg_left h_factor_le (mul_nonneg (mul_nonneg hC₀.le hR) hG₂_nn)
      _ = (C₀ * q ^ 2 * R) * G₂ := by ring
  have hIq_nn : 0 ≤ ∫ y, |β y| ^ q * f y :=
    integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hf.nonneg y)
  have h_pow_q := Real.rpow_le_rpow (Real.rpow_nonneg hIq_nn _) h_sq_bound (by positivity : 0 ≤ q / 2)
  have hlhs : ((∫ y, |β y| ^ q * f y) ^ (2 / q)) ^ (q / 2) = ∫ y, |β y| ^ q * f y := by
    rw [← Real.rpow_mul hIq_nn]
    have hq_ne : q ≠ 0 := hq_pos.ne'
    have : (2 / q) * (q / 2) = 1 := by field_simp
    rw [this, Real.rpow_one]
  have hrhs : ((C₀ * q ^ 2 * R) * G₂) ^ (q / 2) =
      (Real.sqrt C₀ * q * Real.sqrt R) ^ q * ∫ y, (Inputs.gradSq β y) ^ (q / 2) * f y := by
    rw [Real.mul_rpow (by positivity) hG₂_nn]
    have hG_back : G₂ ^ (q / 2) = ∫ y, (Inputs.gradSq β y) ^ (q / 2) * f y := by
      dsimp [G₂]
      rw [← Real.rpow_mul hI_grad_nn]
      have hq_ne : q ≠ 0 := hq_pos.ne'
      have : (2 / q) * (q / 2) = 1 := by field_simp
      rw [this, Real.rpow_one]
    have hC_back : (C₀ * q ^ 2 * R) ^ (q / 2) = (Real.sqrt C₀ * q * Real.sqrt R) ^ q := by
      have hsq : C₀ * q ^ 2 * R = (Real.sqrt C₀ * q * Real.sqrt R) ^ 2 := by
        calc C₀ * q ^ 2 * R
            = (Real.sqrt C₀) ^ 2 * q ^ 2 * (Real.sqrt R) ^ 2 := by
              rw [Real.sq_sqrt hC₀.le, Real.sq_sqrt hR]
          _ = (Real.sqrt C₀ * q * Real.sqrt R) ^ 2 := by ring
      rw [hsq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    rw [hG_back, hC_back]
  rwa [hlhs, hrhs] at h_pow_q

private def perturbMoments_psi (M t : ℝ) : ℝ :=
  t * (1 + (t / M) ^ 2) ^ (-(1 / 2 : ℝ))

private def perturbMoments_psiDeriv (M t : ℝ) : ℝ :=
  (1 + (t / M) ^ 2) ^ (-(3 / 2 : ℝ))

private def perturbMoments_phi {k : ℕ} (M : ℝ) (y : Vec k) : Vec k :=
  fun i => perturbMoments_psi M (y i)

open scoped ContDiff in
private lemma perturbMoments_psi_contDiff (M : ℝ) : ContDiff ℝ ∞ (perturbMoments_psi M) := by
  unfold perturbMoments_psi
  refine contDiff_id.mul
    ((contDiff_const.add ((contDiff_id.div_const M).pow 2)).rpow_const_of_ne ?_)
  intro t
  have : 0 ≤ (id t / M) ^ 2 := sq_nonneg _
  linarith

private lemma perturbMoments_psi_abs_le_self (M t : ℝ) : |perturbMoments_psi M t| ≤ |t| := by
  unfold perturbMoments_psi
  have hu1 : 1 ≤ 1 + (t / M) ^ 2 := by linarith [sq_nonneg (t / M)]
  have hr0 : 0 ≤ (1 + (t / M) ^ 2) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hr1 : (1 + (t / M) ^ 2) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)
  rw [abs_mul, abs_of_nonneg hr0]
  nlinarith [abs_nonneg t]

private lemma perturbMoments_psi_abs_le_M {M : ℝ} (hM : 0 < M) (t : ℝ) :
    |perturbMoments_psi M t| ≤ M := by
  have hu_pos : 0 < 1 + (t / M) ^ 2 := by positivity
  have hsq : (perturbMoments_psi M t) ^ 2 ≤ M ^ 2 := by
    unfold perturbMoments_psi
    rw [mul_pow, ← Real.rpow_natCast ((1 + (t / M) ^ 2) ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul hu_pos.le]
    have hexp : -(1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 := by norm_num
    rw [hexp, Real.rpow_neg_one]
    have hle : t ^ 2 ≤ M ^ 2 * (1 + (t / M) ^ 2) := by
      have hM0 : M ≠ 0 := hM.ne'
      have : M ^ 2 * (t / M) ^ 2 = t ^ 2 := by field_simp
      nlinarith [sq_nonneg M]
    calc t ^ 2 * (1 + (t / M) ^ 2)⁻¹
        ≤ (M ^ 2 * (1 + (t / M) ^ 2)) * (1 + (t / M) ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hu_pos.le)
      _ = M ^ 2 := mul_inv_cancel_right₀ hu_pos.ne' (M ^ 2)
  calc |perturbMoments_psi M t|
      = Real.sqrt ((perturbMoments_psi M t) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt hsq
    _ = M := Real.sqrt_sq hM.le

private lemma perturbMoments_psiDeriv_bounds (M t : ℝ) :
    0 ≤ perturbMoments_psiDeriv M t ∧ perturbMoments_psiDeriv M t ≤ 1 := by
  unfold perturbMoments_psiDeriv
  have hu1 : 1 ≤ 1 + (t / M) ^ 2 := by linarith [sq_nonneg (t / M)]
  exact ⟨Real.rpow_nonneg (by linarith) _,
    Real.rpow_le_one_of_one_le_of_nonpos hu1 (by norm_num)⟩

private lemma perturbMoments_hasDerivAt_psi {M : ℝ} (hM : 0 < M) (t : ℝ) :
    HasDerivAt (perturbMoments_psi M) (perturbMoments_psiDeriv M t) t := by
  have hu_pos : 0 < 1 + (t / M) ^ 2 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => x / M) (1 / M) t := (hasDerivAt_id' t).div_const M
  have h2 : HasDerivAt (fun x : ℝ => 1 + (x / M) ^ 2)
      (0 + ((1 / M) * (t / M) + (t / M) * (1 / M))) t := by
    simpa only [← sq] using (hasDerivAt_const t (1 : ℝ)).fun_add (h1.fun_mul h1)
  have h3 : HasDerivAt (fun x : ℝ => (1 + (x / M) ^ 2) ^ (-(1 / 2 : ℝ)))
      ((0 + ((1 / M) * (t / M) + (t / M) * (1 / M))) * (-(1 / 2 : ℝ)) *
        (1 + (t / M) ^ 2) ^ (-(1 / 2 : ℝ) - 1)) t :=
    h2.rpow_const (Or.inl hu_pos.ne')
  have h4 : HasDerivAt (perturbMoments_psi M)
      (1 * (1 + (t / M) ^ 2) ^ (-(1 / 2 : ℝ)) +
        t * ((0 + ((1 / M) * (t / M) + (t / M) * (1 / M))) * (-(1 / 2 : ℝ)) *
          (1 + (t / M) ^ 2) ^ (-(1 / 2 : ℝ) - 1))) t :=
    (hasDerivAt_id' t).fun_mul h3
  refine h4.congr_deriv ?_
  unfold perturbMoments_psiDeriv
  have hexp1 : (-(1 / 2 : ℝ) - 1) = -(3 / 2 : ℝ) := by norm_num
  have hexp2 : (1 + (t / M) ^ 2) ^ (-(1 / 2 : ℝ)) =
      (1 + (t / M) ^ 2) ^ (-(3 / 2 : ℝ)) * (1 + (t / M) ^ 2) := by
    have : (-(1 / 2 : ℝ)) = -(3 / 2 : ℝ) + 1 := by norm_num
    rw [this, Real.rpow_add_one hu_pos.ne']
  have hM0 : M ≠ 0 := hM.ne'
  rw [hexp1, hexp2]
  field_simp
  ring

private lemma perturbMoments_tendsto_psi (t : ℝ) :
    Filter.Tendsto (fun n : ℕ => perturbMoments_psi ((n : ℝ) + 1) t) Filter.atTop (nhds t) := by
  have hdiv : Filter.Tendsto (fun n : ℕ => t / ((n : ℝ) + 1)) Filter.atTop (nhds 0) := by
    have h_eq : (fun n : ℕ => t / ((n : ℝ) + 1)) = fun n : ℕ => t * (1 / ((n : ℝ) + 1)) := by
      ext n; ring
    rw [h_eq, ← mul_zero t]
    exact (tendsto_const_nhds (x := t)).mul (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hdiv_sq : Filter.Tendsto (fun n : ℕ => (t / ((n : ℝ) + 1)) ^ 2) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto
        (fun n : ℕ => (t / ((n : ℝ) + 1)) * (t / ((n : ℝ) + 1))) Filter.atTop (nhds (0 * 0)) :=
      hdiv.mul hdiv
    have h_eq : (fun n : ℕ => (t / ((n : ℝ) + 1)) * (t / ((n : ℝ) + 1))) =
        fun n : ℕ => (t / ((n : ℝ) + 1)) ^ 2 := by ext n; ring
    have h0 : (0 : ℝ) * 0 = 0 := mul_zero 0
    rwa [h_eq, h0] at h1
  have hu : Filter.Tendsto (fun n : ℕ => 1 + (t / ((n : ℝ) + 1)) ^ 2) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto
        (fun n : ℕ => 1 + (t / ((n : ℝ) + 1)) ^ 2) Filter.atTop (nhds (1 + 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add hdiv_sq
    rwa [add_zero] at h1
  have hr : Filter.Tendsto
      (fun n : ℕ => (1 + (t / ((n : ℝ) + 1)) ^ 2) ^ (-(1 / 2 : ℝ))) Filter.atTop (nhds 1) := by
    have hc := (Real.continuousAt_rpow_const 1 (-(1 / 2 : ℝ)) (Or.inl one_ne_zero)).tendsto
    rw [Real.one_rpow] at hc
    exact hc.comp hu
  simpa only [perturbMoments_psi, mul_one] using (tendsto_const_nhds (x := t)).mul hr

private lemma perturbMoments_hasFDerivAt_phi_coord {k : ℕ} {M : ℝ} (hM : 0 < M)
    (y : Vec k) (j : Fin k) :
    HasFDerivAt (fun x : Vec k => perturbMoments_psi M (x j))
      (perturbMoments_psiDeriv M (y j) • (ContinuousLinearMap.proj j : Vec k →L[ℝ] ℝ)) y := by
  have h1 : HasDerivAt (perturbMoments_psi M) (perturbMoments_psiDeriv M (y j)) (y j) :=
    perturbMoments_hasDerivAt_psi hM (y j)
  have h2 : HasFDerivAt (fun x : Vec k => x j) (ContinuousLinearMap.proj j : Vec k →L[ℝ] ℝ) y :=
    hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin k => ℝ) j y
  exact HasDerivAt.comp_hasFDerivAt (f := fun x : Vec k => x j) y h1 h2

private def perturbMoments_truncMean {k : ℕ} (f : Vec k → ℝ) (M : ℝ) : Vec k :=
  fun i => ∫ z, perturbMoments_psi M (z i) * f z

private def perturbMoments_truncLin {k : ℕ} (f : Vec k → ℝ) (M : ℝ) (v : Vec k) (y : Vec k) : ℝ :=
  ∑ i, v i * (perturbMoments_psi M (y i) - perturbMoments_truncMean f M i)

private def perturbMoments_truncQuadRaw {k : ℕ} (f : Vec k → ℝ) (M : ℝ) (H : Mat k) (y : Vec k) : ℝ :=
  quad H (perturbMoments_phi M y - perturbMoments_truncMean f M)

private def perturbMoments_truncQuad {k : ℕ} (f : Vec k → ℝ) (M : ℝ) (H : Mat k) (y : Vec k) : ℝ :=
  perturbMoments_truncQuadRaw f M H y - ∫ z, perturbMoments_truncQuadRaw f M H z * f z

open scoped ContDiff in
private lemma perturbMoments_truncLin_props {k : ℕ} {f : Vec k → ℝ} (hf : FiberDensity f)
    {M : ℝ} (hM : 0 < M) (v : Vec k) :
    ContDiff ℝ ∞ (perturbMoments_truncLin f M v) ∧
    (∀ x, |perturbMoments_truncLin f M v x| ≤
      ∑ i : Fin k, |v i| * (M + |perturbMoments_truncMean f M i|)) ∧
    (∀ x, Inputs.gradSq (perturbMoments_truncLin f M v) x ≤ sqNorm v) ∧
    (∫ y, perturbMoments_truncLin f M v y * f y) = 0 := by
  have h_cd : ContDiff ℝ ∞ (perturbMoments_truncLin f M v) := by
    unfold perturbMoments_truncLin
    refine ContDiff.sum fun i _ => ?_
    exact contDiff_const.mul
      (((perturbMoments_psi_contDiff M).comp (contDiff_pi.mp contDiff_id i)).sub contDiff_const)
  have h_bdd : ∀ x, |perturbMoments_truncLin f M v x| ≤
      ∑ i : Fin k, |v i| * (M + |perturbMoments_truncMean f M i|) := by
    intro x
    unfold perturbMoments_truncLin
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    calc |perturbMoments_psi M (x i) - perturbMoments_truncMean f M i|
        = |perturbMoments_psi M (x i) + (-perturbMoments_truncMean f M i)| := by rw [sub_eq_add_neg]
      _ ≤ |perturbMoments_psi M (x i)| + |-perturbMoments_truncMean f M i| := abs_add_le _ _
      _ ≤ M + |perturbMoments_truncMean f M i| := by
          rw [abs_neg]
          exact add_le_add (perturbMoments_psi_abs_le_M hM (x i)) le_rfl
  have h_grad : ∀ x, Inputs.gradSq (perturbMoments_truncLin f M v) x ≤ sqNorm v := by
    intro x
    have h_fderiv : HasFDerivAt (perturbMoments_truncLin f M v)
        (∑ j : Fin k, v j • (perturbMoments_psiDeriv M (x j) •
          (ContinuousLinearMap.proj j : Vec k →L[ℝ] ℝ))) x := by
      unfold perturbMoments_truncLin
      refine HasFDerivAt.fun_sum fun j _ => ?_
      have hcoord : HasFDerivAt
          (fun y : Vec k => perturbMoments_psi M (y j) - perturbMoments_truncMean f M j)
          (perturbMoments_psiDeriv M (x j) • (ContinuousLinearMap.proj j : Vec k →L[ℝ] ℝ)) x := by
        simpa only [sub_zero] using
          (perturbMoments_hasFDerivAt_phi_coord hM x j).fun_sub
            (hasFDerivAt_const (perturbMoments_truncMean f M j) x)
      exact hcoord.const_mul (v j)
    unfold Inputs.gradSq sqNorm
    refine Finset.sum_le_sum fun i _ => ?_
    rw [h_fderiv.fderiv]
    simp only [_root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    have h_collapse : (∑ j : Fin k, v j * (perturbMoments_psiDeriv M (x j) *
        (Pi.single i (1 : ℝ) : Vec k) j)) = v i * perturbMoments_psiDeriv M (x i) := by
      have h_assoc : (∑ j : Fin k, v j * (perturbMoments_psiDeriv M (x j) *
          (Pi.single i (1 : ℝ) : Vec k) j)) =
          ∑ j : Fin k, (v j * perturbMoments_psiDeriv M (x j)) * (Pi.single i (1 : ℝ) : Vec k) j :=
        Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
      rw [h_assoc, perturbMoments_sum_mul_single]
    rw [h_collapse, mul_pow]
    have hb := perturbMoments_psiDeriv_bounds M (x i)
    have hd_sq : (perturbMoments_psiDeriv M (x i)) ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
    nlinarith [sq_nonneg (v i), hd_sq]
  have h_mean : (∫ y, perturbMoments_truncLin f M v y * f y) = 0 := by
    have hf_int : Integrable f := perturbMoments_integrable_of_fiberDensity hf
    have h_coord_int : ∀ i : Fin k, Integrable (fun y => perturbMoments_psi M (y i) * f y) := by
      intro i
      exact perturbMoments_integrable_bdd_mul hf
        (((perturbMoments_psi_contDiff M).continuous.comp
          (continuous_apply i)).measurable.aestronglyMeasurable)
        (fun y => perturbMoments_psi_abs_le_M hM (y i))
    have h_term_int : ∀ i : Fin k, Integrable
        (fun y => v i * (perturbMoments_psi M (y i) - perturbMoments_truncMean f M i) * f y) := by
      intro i
      have h_eq : (fun y => v i * (perturbMoments_psi M (y i) -
          perturbMoments_truncMean f M i) * f y) =
          fun y => v i * (perturbMoments_psi M (y i) * f y -
            perturbMoments_truncMean f M i * f y) := by
        ext y; ring
      rw [h_eq]
      exact ((h_coord_int i).sub
        (hf_int.const_mul (perturbMoments_truncMean f M i))).const_mul (v i)
    have h_expand : (fun y => perturbMoments_truncLin f M v y * f y) =
        fun y => ∑ i : Fin k, v i *
          (perturbMoments_psi M (y i) - perturbMoments_truncMean f M i) * f y := by
      ext y
      unfold perturbMoments_truncLin
      rw [Finset.sum_mul]
    rw [h_expand, integral_finsetSum Finset.univ (fun i _ => h_term_int i)]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h_eq : (fun y => v i * (perturbMoments_psi M (y i) -
        perturbMoments_truncMean f M i) * f y) =
        fun y => v i * (perturbMoments_psi M (y i) * f y -
          perturbMoments_truncMean f M i * f y) := by
      ext y; ring
    rw [h_eq, integral_const_mul,
      integral_sub (h_coord_int i) (hf_int.const_mul (perturbMoments_truncMean f M i)),
      integral_const_mul, hf.mass]
    unfold perturbMoments_truncMean
    ring
  exact ⟨h_cd, h_bdd, h_grad, h_mean⟩

open scoped ContDiff in
private lemma perturbMoments_truncLin_moment {k : ℕ} {f : Vec k → ℝ} (hf : FiberDensity f)
    {C₀ R : ℝ} (hC₀ : 0 < C₀) (hR : 0 ≤ R)
    (hP : ∀ b : Vec k → ℝ, ContDiff ℝ ∞ b →
      (∃ B : ℝ, ∀ x, |b x| ≤ B ∧ Inputs.gradSq b x ≤ B) →
        (∫ y, (b y - ∫ z, b z * f z) ^ 2 * f y) ≤ C₀ * R * ∫ y, Inputs.gradSq b y * f y)
    {M : ℝ} (hM : 0 < M) {q : ℝ} (hq : 2 ≤ q) (v : Vec k) :
    (∫ y, |perturbMoments_truncLin f M v y| ^ q * f y) ≤
      (Real.sqrt C₀ * q * Real.sqrt R) ^ q * (sqNorm v) ^ (q / 2) := by
  obtain ⟨h_cd, h_bdd, h_grad, h_mean⟩ := perturbMoments_truncLin_props hf hM v
  have h_bound_ex : ∃ B : ℝ, ∀ x, |perturbMoments_truncLin f M v x| ≤ B ∧
      Inputs.gradSq (perturbMoments_truncLin f M v) x ≤ B :=
    ⟨max (∑ i : Fin k, |v i| * (M + |perturbMoments_truncMean f M i|)) (sqNorm v),
      fun x => ⟨(h_bdd x).trans (le_max_left _ _), (h_grad x).trans (le_max_right _ _)⟩⟩
  have h_boot := perturbMoments_bootstrap_bounded hf hC₀ hR hP h_cd h_bound_ex h_mean hq
  have hgrad_cont : Continuous (Inputs.gradSq (perturbMoments_truncLin f M v)) :=
    continuous_finsetSum _ fun i _ =>
      (((h_cd.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2)
  have hgrad_nn : ∀ y, 0 ≤ Inputs.gradSq (perturbMoments_truncLin f M v) y :=
    fun y => Finset.sum_nonneg fun i _ => sq_nonneg _
  have hsq_nn : 0 ≤ sqNorm v := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h_int_lhs : Integrable
      (fun y => (Inputs.gradSq (perturbMoments_truncLin f M v) y) ^ (q / 2) * f y) := by
    refine perturbMoments_integrable_bdd_mul (B := (sqNorm v) ^ (q / 2)) hf
      (((Real.continuous_rpow_const (by positivity)).comp hgrad_cont).measurable.aestronglyMeasurable)
      (fun y => ?_)
    rw [abs_of_nonneg (Real.rpow_nonneg (hgrad_nn y) _)]
    exact Real.rpow_le_rpow (hgrad_nn y) (h_grad y) (by positivity)
  have h_int_rhs : Integrable (fun y => (sqNorm v) ^ (q / 2) * f y) :=
    (perturbMoments_integrable_of_fiberDensity hf).const_mul _
  have h_int_le : (∫ y, (Inputs.gradSq (perturbMoments_truncLin f M v) y) ^ (q / 2) * f y) ≤
      (sqNorm v) ^ (q / 2) := by
    calc (∫ y, (Inputs.gradSq (perturbMoments_truncLin f M v) y) ^ (q / 2) * f y)
        ≤ ∫ y, (sqNorm v) ^ (q / 2) * f y :=
          integral_mono h_int_lhs h_int_rhs fun y =>
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (hgrad_nn y) (h_grad y) (by positivity)) (hf.nonneg y)
      _ = (sqNorm v) ^ (q / 2) := by rw [integral_const_mul, hf.mass, mul_one]
  exact h_boot.trans (mul_le_mul_of_nonneg_left h_int_le (by positivity))

open scoped ContDiff in
private lemma perturbMoments_truncQuad_props {k : ℕ} {f : Vec k → ℝ} (hf : FiberDensity f)
    {M : ℝ} (hM : 0 < M) (H : Mat k) (hH : H.IsSymm) :
    ContDiff ℝ ∞ (perturbMoments_truncQuad f M H) ∧
    (∃ B : ℝ, ∀ x, |perturbMoments_truncQuad f M H x| ≤ B ∧
      Inputs.gradSq (perturbMoments_truncQuad f M H) x ≤ B) ∧
    (∀ x, Inputs.gradSq (perturbMoments_truncQuad f M H) x ≤
      4 * ∑ i : Fin k, (perturbMoments_truncLin f M (fun s => H i s) x) ^ 2) ∧
    (∫ y, perturbMoments_truncQuad f M H y * f y) = 0 := by
  let m : Vec k := perturbMoments_truncMean f M
  let w : Vec k → Fin k → ℝ := fun y r => perturbMoments_psi M (y r) - m r
  have hw_cd : ∀ r : Fin k, ContDiff ℝ ∞ (fun y : Vec k => w y r) := fun r =>
    ((perturbMoments_psi_contDiff M).comp (contDiff_pi.mp contDiff_id r)).sub contDiff_const
  have h_raw_eq : perturbMoments_truncQuadRaw f M H =
      fun y => ∑ r : Fin k, ∑ s : Fin k, (w y r * H r s) * w y s := by
    ext y
    simp [perturbMoments_truncQuadRaw, quad, perturbMoments_phi, w, m]
  have h_raw_cd : ContDiff ℝ ∞ (perturbMoments_truncQuadRaw f M H) := by
    rw [h_raw_eq]
    exact ContDiff.sum fun r _ => ContDiff.sum fun s _ =>
      ((hw_cd r).mul contDiff_const).mul (hw_cd s)
  have h_cd : ContDiff ℝ ∞ (perturbMoments_truncQuad f M H) :=
    h_raw_cd.sub contDiff_const
  have hw_bdd : ∀ (y : Vec k) (r : Fin k), |w y r| ≤ M + |m r| := by
    intro y r
    calc |perturbMoments_psi M (y r) - m r|
        = |perturbMoments_psi M (y r) + (-m r)| := by rw [sub_eq_add_neg]
      _ ≤ |perturbMoments_psi M (y r)| + |-m r| := abs_add_le _ _
      _ ≤ M + |m r| := by
          rw [abs_neg]
          exact add_le_add (perturbMoments_psi_abs_le_M hM (y r)) le_rfl
  let K : ℝ := ∑ r : Fin k, ∑ s : Fin k, ((M + |m r|) * |H r s|) * (M + |m s|)
  have h_raw_bdd : ∀ y, |perturbMoments_truncQuadRaw f M H y| ≤ K := by
    intro y
    rw [h_raw_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    rw [abs_mul, abs_mul]
    have h1 : |w y r| * |H r s| ≤ (M + |m r|) * |H r s| :=
      mul_le_mul_of_nonneg_right (hw_bdd y r) (abs_nonneg _)
    exact mul_le_mul h1 (hw_bdd y s) (abs_nonneg _) (by positivity)
  have h_grad : ∀ x, Inputs.gradSq (perturbMoments_truncQuad f M H) x ≤
      4 * ∑ i : Fin k, (perturbMoments_truncLin f M (fun s => H i s) x) ^ 2 := by
    intro x
    let L : Fin k → (Vec k →L[ℝ] ℝ) := fun r =>
      perturbMoments_psiDeriv M (x r) • (ContinuousLinearMap.proj r : Vec k →L[ℝ] ℝ)
    have hw_fd : ∀ r : Fin k, HasFDerivAt (fun y : Vec k => w y r) (L r) x := fun r => by
      simpa only [sub_zero] using
        (perturbMoments_hasFDerivAt_phi_coord hM x r).fun_sub (hasFDerivAt_const (m r) x)
    have h_raw_fd : HasFDerivAt (perturbMoments_truncQuadRaw f M H)
        (∑ r : Fin k, ∑ s : Fin k, ((w x r * H r s) • L s + w x s • (H r s • L r))) x := by
      rw [h_raw_eq]
      refine HasFDerivAt.fun_sum fun r _ => HasFDerivAt.fun_sum fun s _ => ?_
      have h1 : HasFDerivAt (fun y : Vec k => w y r * H r s) (H r s • L r) x := by
        simpa only [smul_zero, zero_add] using
          (hw_fd r).fun_mul (hasFDerivAt_const (H r s) x)
      exact h1.fun_mul (hw_fd s)
    have h_fd : HasFDerivAt (perturbMoments_truncQuad f M H)
        (∑ r : Fin k, ∑ s : Fin k, ((w x r * H r s) • L s + w x s • (H r s • L r))) x := by
      unfold perturbMoments_truncQuad
      simpa only [sub_zero] using h_raw_fd.fun_sub (hasFDerivAt_const _ x)
    unfold Inputs.gradSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [h_fd.fderiv]
    simp only [_root_.sum_apply, _root_.add_apply,
      _root_.smul_apply, ContinuousLinearMap.proj_apply, L, smul_eq_mul]
    simp_rw [Finset.sum_add_distrib]
    have h_sum1 : (∑ r : Fin k, ∑ s : Fin k,
        (w x r * H r s) * (perturbMoments_psiDeriv M (x s) * (Pi.single i (1 : ℝ) : Vec k) s)) =
        perturbMoments_psiDeriv M (x i) * perturbMoments_truncLin f M (fun r => H i r) x := by
      have h_inner : ∀ r : Fin k, (∑ s : Fin k,
          (w x r * H r s) * (perturbMoments_psiDeriv M (x s) * (Pi.single i (1 : ℝ) : Vec k) s)) =
          (w x r * H r i) * perturbMoments_psiDeriv M (x i) := by
        intro r
        have h_assoc : (∑ s : Fin k,
            (w x r * H r s) * (perturbMoments_psiDeriv M (x s) *
              (Pi.single i (1 : ℝ) : Vec k) s)) =
            ∑ s : Fin k, ((w x r * H r s) * perturbMoments_psiDeriv M (x s)) *
              (Pi.single i (1 : ℝ) : Vec k) s :=
          Finset.sum_congr rfl fun s _ => (mul_assoc _ _ _).symm
        rw [h_assoc, perturbMoments_sum_mul_single]
      simp_rw [h_inner]
      unfold perturbMoments_truncLin
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [hH.apply i r]
      dsimp [w, m]
      ring
    have h_sum2 : (∑ r : Fin k, ∑ s : Fin k,
        w x s * (H r s * (perturbMoments_psiDeriv M (x r) * (Pi.single i (1 : ℝ) : Vec k) r))) =
        perturbMoments_psiDeriv M (x i) * perturbMoments_truncLin f M (fun s => H i s) x := by
      rw [Finset.sum_comm]
      have h_inner : ∀ s : Fin k, (∑ r : Fin k,
          w x s * (H r s * (perturbMoments_psiDeriv M (x r) * (Pi.single i (1 : ℝ) : Vec k) r))) =
          (w x s * H i s) * perturbMoments_psiDeriv M (x i) := by
        intro s
        have h_assoc : (∑ r : Fin k,
            w x s * (H r s * (perturbMoments_psiDeriv M (x r) *
              (Pi.single i (1 : ℝ) : Vec k) r))) =
            ∑ r : Fin k, ((w x s * H r s) * perturbMoments_psiDeriv M (x r)) *
              (Pi.single i (1 : ℝ) : Vec k) r :=
          Finset.sum_congr rfl fun r _ => by ring
        rw [h_assoc, perturbMoments_sum_mul_single]
      simp_rw [h_inner]
      unfold perturbMoments_truncLin
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp [w, m]
      ring
    rw [h_sum1, h_sum2]
    have hb := perturbMoments_psiDeriv_bounds M (x i)
    have hd_sq : (perturbMoments_psiDeriv M (x i)) ^ 2 ≤ 1 := by nlinarith [hb.1, hb.2]
    set Li : ℝ := perturbMoments_truncLin f M (fun s => H i s) x
    have h_eq2 : (perturbMoments_psiDeriv M (x i) * Li +
        perturbMoments_psiDeriv M (x i) * Li) ^ 2 =
        4 * (perturbMoments_psiDeriv M (x i)) ^ 2 * Li ^ 2 := by ring
    rw [h_eq2]
    nlinarith [sq_nonneg Li, hd_sq]
  let cM : ℝ := ∫ z, perturbMoments_truncQuadRaw f M H z * f z
  let Bg_grad : ℝ := 4 * ∑ i : Fin k,
    (∑ s : Fin k, |H i s| * (M + |perturbMoments_truncMean f M s|)) ^ 2
  have h_bdd_ex : ∃ B : ℝ, ∀ x, |perturbMoments_truncQuad f M H x| ≤ B ∧
      Inputs.gradSq (perturbMoments_truncQuad f M H) x ≤ B := by
    refine ⟨max (K + |cM|) Bg_grad, fun x => ⟨?_, ?_⟩⟩
    · have h1 : |perturbMoments_truncQuad f M H x| ≤ K + |cM| := by
        unfold perturbMoments_truncQuad
        calc |perturbMoments_truncQuadRaw f M H x - cM|
            = |perturbMoments_truncQuadRaw f M H x + (-cM)| := by rw [sub_eq_add_neg]
          _ ≤ |perturbMoments_truncQuadRaw f M H x| + |-cM| := abs_add_le _ _
          _ ≤ K + |cM| := by rw [abs_neg]; exact add_le_add (h_raw_bdd x) le_rfl
      exact h1.trans (le_max_left _ _)
    · have h2 : Inputs.gradSq (perturbMoments_truncQuad f M H) x ≤ Bg_grad := by
        refine (h_grad x).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
          (by norm_num))
        have hLi_bdd := (perturbMoments_truncLin_props hf hM (fun s => H i s)).2.1 x
        rw [← sq_abs (perturbMoments_truncLin f M (fun s => H i s) x)]
        exact pow_le_pow_left₀ (abs_nonneg _) hLi_bdd 2
      exact h2.trans (le_max_right _ _)
  have h_mean : (∫ y, perturbMoments_truncQuad f M H y * f y) = 0 := by
    have hf_int : Integrable f := perturbMoments_integrable_of_fiberDensity hf
    have h_raw_int : Integrable (fun y => perturbMoments_truncQuadRaw f M H y * f y) :=
      perturbMoments_integrable_bdd_mul hf h_raw_cd.continuous.measurable.aestronglyMeasurable
        h_raw_bdd
    have h_eq : (fun y => perturbMoments_truncQuad f M H y * f y) =
        fun y => perturbMoments_truncQuadRaw f M H y * f y - cM * f y := by
      ext y; unfold perturbMoments_truncQuad; ring
    rw [h_eq, integral_sub h_raw_int (hf_int.const_mul cM), integral_const_mul, hf.mass,
      mul_one]
    exact sub_self _
  exact ⟨h_cd, h_bdd_ex, h_grad, h_mean⟩

open scoped ContDiff in
private lemma perturbMoments_truncQuad_moment {k : ℕ} {f : Vec k → ℝ} (hf : FiberDensity f)
    {C₀ R : ℝ} (hC₀ : 0 < C₀) (hR : 0 ≤ R)
    (hP : ∀ b : Vec k → ℝ, ContDiff ℝ ∞ b →
      (∃ B : ℝ, ∀ x, |b x| ≤ B ∧ Inputs.gradSq b x ≤ B) →
        (∫ y, (b y - ∫ z, b z * f z) ^ 2 * f y) ≤ C₀ * R * ∫ y, Inputs.gradSq b y * f y)
    {M : ℝ} (hM : 0 < M) {q : ℝ} (hq : 2 ≤ q) (H : Mat k) (hH : H.IsSymm)
    (hfrob : frobSq H = 1) :
    (∫ y, |perturbMoments_truncQuad f M H y| ^ q * f y) ≤
      (2 * C₀ * q ^ 2 * R) ^ q := by
  have hq_pos : 0 < q := by linarith
  have hq_ne : q ≠ 0 := hq_pos.ne'
  obtain ⟨h_cd, h_bdd_ex, h_grad, h_mean⟩ := perturbMoments_truncQuad_props hf hM H hH
  have h_boot := perturbMoments_bootstrap_bounded hf hC₀ hR hP h_cd h_bdd_ex h_mean hq
  let L : Fin k → Vec k → ℝ := fun i => perturbMoments_truncLin f M (fun s => H i s)
  let u : Fin k → Vec k → ℝ := fun i y => (L i y) ^ 2
  have hL_props := fun i => perturbMoments_truncLin_props hf hM (fun s => H i s)
  have hu_cont : ∀ i, Continuous (u i) := fun i => ((hL_props i).1.continuous).pow 2
  have hu_nn : ∀ i y, 0 ≤ u i y := fun i y => sq_nonneg _
  let Bu : ℝ := ∑ i : Fin k, (∑ s : Fin k, |H i s| * (M + |perturbMoments_truncMean f M s|)) ^ 2
  have hu_bdd : ∀ i y, u i y ≤ Bu := by
    intro i y
    have h1 : u i y ≤ (∑ s : Fin k, |H i s| * (M + |perturbMoments_truncMean f M s|)) ^ 2 := by
      dsimp [u]
      rw [← sq_abs (L i y)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((hL_props i).2.1 y) 2
    exact h1.trans (Finset.single_le_sum
      (f := fun j : Fin k => (∑ s : Fin k, |H j s| * (M + |perturbMoments_truncMean f M s|)) ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have h_mink := perturbMoments_minkowski_sum hf hu_cont hu_nn hu_bdd (by linarith : (1 : ℝ) ≤ q / 2)
  have h_div_q : (1 : ℝ) / (q / 2) = 2 / q := by ring
  rw [h_div_q] at h_mink
  have h_row_bound : ∀ i : Fin k,
      (∫ y, (u i y) ^ (q / 2) * f y) ^ (2 / q) ≤
        (C₀ * q ^ 2 * R) * sqNorm (fun s => H i s) := by
    intro i
    have h_u_eq : (fun y => (u i y) ^ (q / 2) * f y) = fun y => |L i y| ^ q * f y := by
      ext y
      dsimp [u]
      rw [← sq_abs (L i y), ← Real.rpow_natCast |L i y| 2, ← Real.rpow_mul (abs_nonneg _)]
      have : ((2 : ℕ) : ℝ) * (q / 2) = q := by push_cast; ring
      rw [this]
    rw [h_u_eq]
    have h_lin := perturbMoments_truncLin_moment hf hC₀ hR hP hM hq (fun s => H i s)
    have hIL_nn : 0 ≤ ∫ y, |L i y| ^ q * f y :=
      integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hf.nonneg y)
    have h_pow2 := Real.rpow_le_rpow hIL_nn h_lin (by positivity : 0 ≤ 2 / q)
    have hsq_nn : 0 ≤ sqNorm (fun s => H i s) := Finset.sum_nonneg fun s _ => sq_nonneg _
    have ha_nn : 0 ≤ Real.sqrt C₀ * q * Real.sqrt R := by positivity
    rw [Real.mul_rpow (Real.rpow_nonneg ha_nn _) (Real.rpow_nonneg hsq_nn _),
      ← Real.rpow_mul ha_nn, ← Real.rpow_mul hsq_nn] at h_pow2
    have he1 : q * (2 / q) = ((2 : ℕ) : ℝ) := by push_cast; field_simp
    have he2 : (q / 2) * (2 / q) = 1 := by field_simp
    rw [he1, he2, Real.rpow_natCast, Real.rpow_one] at h_pow2
    have ha_sq : (Real.sqrt C₀ * q * Real.sqrt R) ^ 2 = C₀ * q ^ 2 * R := by
      calc (Real.sqrt C₀ * q * Real.sqrt R) ^ 2
          = (Real.sqrt C₀) ^ 2 * q ^ 2 * (Real.sqrt R) ^ 2 := by ring
        _ = C₀ * q ^ 2 * R := by rw [Real.sq_sqrt hC₀.le, Real.sq_sqrt hR]
    rwa [ha_sq] at h_pow2
  have h_sum_le : (∫ y, (∑ i : Fin k, u i y) ^ (q / 2) * f y) ^ (2 / q) ≤ C₀ * q ^ 2 * R := by
    calc (∫ y, (∑ i : Fin k, u i y) ^ (q / 2) * f y) ^ (2 / q)
        ≤ ∑ i : Fin k, (∫ y, (u i y) ^ (q / 2) * f y) ^ (2 / q) := h_mink
      _ ≤ ∑ i : Fin k, (C₀ * q ^ 2 * R) * sqNorm (fun s => H i s) :=
          Finset.sum_le_sum fun i _ => h_row_bound i
      _ = (C₀ * q ^ 2 * R) * frobSq H := by
          rw [← Finset.mul_sum]
          rfl
      _ = C₀ * q ^ 2 * R := by rw [hfrob, mul_one]
  have hI_sum_nn : 0 ≤ ∫ y, (∑ i : Fin k, u i y) ^ (q / 2) * f y :=
    integral_nonneg fun y =>
      mul_nonneg (Real.rpow_nonneg (Finset.sum_nonneg fun i _ => hu_nn i y) _) (hf.nonneg y)
  have h_sum_pow := Real.rpow_le_rpow (Real.rpow_nonneg hI_sum_nn _) h_sum_le
    (by positivity : 0 ≤ q / 2)
  have hlhs_sum : ((∫ y, (∑ i : Fin k, u i y) ^ (q / 2) * f y) ^ (2 / q)) ^ (q / 2) =
      ∫ y, (∑ i : Fin k, u i y) ^ (q / 2) * f y := by
    rw [← Real.rpow_mul hI_sum_nn]
    have : (2 / q) * (q / 2) = 1 := by field_simp
    rw [this, Real.rpow_one]
  rw [hlhs_sum] at h_sum_pow
  have hgradQ_cont : Continuous (Inputs.gradSq (perturbMoments_truncQuad f M H)) :=
    continuous_finsetSum _ fun i _ =>
      (((h_cd.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2)
  have hgradQ_nn : ∀ y, 0 ≤ Inputs.gradSq (perturbMoments_truncQuad f M H) y :=
    fun y => Finset.sum_nonneg fun i _ => sq_nonneg _
  obtain ⟨BQ, hBQ⟩ := h_bdd_ex
  have h_int_gradQ : Integrable
      (fun y => (Inputs.gradSq (perturbMoments_truncQuad f M H) y) ^ (q / 2) * f y) := by
    refine perturbMoments_integrable_bdd_mul (B := (max BQ 0) ^ (q / 2)) hf
      (((Real.continuous_rpow_const (by positivity)).comp
        hgradQ_cont).measurable.aestronglyMeasurable) (fun y => ?_)
    rw [abs_of_nonneg (Real.rpow_nonneg (hgradQ_nn y) _)]
    exact Real.rpow_le_rpow (hgradQ_nn y) ((hBQ y).2.trans (le_max_left BQ 0)) (by positivity)
  have h_sum_u_cont : Continuous (fun y => ∑ i : Fin k, u i y) :=
    continuous_finsetSum _ fun i _ => hu_cont i
  have h_int_sum_u : Integrable
      (fun y => (2 : ℝ) ^ q * ((∑ i : Fin k, u i y) ^ (q / 2) * f y)) := by
    refine (perturbMoments_integrable_bdd_mul (B := (∑ _i : Fin k, max Bu 0) ^ (q / 2)) hf
      (((Real.continuous_rpow_const (by positivity)).comp
        h_sum_u_cont).measurable.aestronglyMeasurable) (fun y => ?_)).const_mul ((2 : ℝ) ^ q)
    have hsum_nn : 0 ≤ ∑ i : Fin k, u i y := Finset.sum_nonneg fun i _ => hu_nn i y
    change |(∑ i : Fin k, u i y) ^ (q / 2)| ≤ _
    rw [abs_of_nonneg (Real.rpow_nonneg hsum_nn _)]
    have hsum_bdd : ∑ i : Fin k, u i y ≤ ∑ _i : Fin k, max Bu 0 :=
      Finset.sum_le_sum fun i _ => (hu_bdd i y).trans (le_max_left Bu 0)
    exact Real.rpow_le_rpow hsum_nn hsum_bdd (by positivity)
  have h_grad_int_le :
      (∫ y, (Inputs.gradSq (perturbMoments_truncQuad f M H) y) ^ (q / 2) * f y) ≤
        (2 : ℝ) ^ q * (C₀ * q ^ 2 * R) ^ (q / 2) := by
    have h4_eq : (4 : ℝ) ^ (q / 2) = (2 : ℝ) ^ q := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
      rw [this, ← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul zero_le_two]
      congr 1; push_cast; ring
    have h_mono : (∫ y, (Inputs.gradSq (perturbMoments_truncQuad f M H) y) ^ (q / 2) * f y) ≤
        (2 : ℝ) ^ q * ∫ y, (∑ i : Fin k, u i y) ^ (q / 2) * f y := by
      rw [← integral_const_mul]
      refine integral_mono h_int_gradQ h_int_sum_u fun y => ?_
      have hsum_nn : 0 ≤ ∑ i : Fin k, u i y := Finset.sum_nonneg fun i _ => hu_nn i y
      have h_pt : (Inputs.gradSq (perturbMoments_truncQuad f M H) y) ^ (q / 2) ≤
          (2 : ℝ) ^ q * (∑ i : Fin k, u i y) ^ (q / 2) := by
        calc (Inputs.gradSq (perturbMoments_truncQuad f M H) y) ^ (q / 2)
            ≤ (4 * ∑ i : Fin k, u i y) ^ (q / 2) :=
              Real.rpow_le_rpow (hgradQ_nn y) (h_grad y) (by positivity)
          _ = (4 : ℝ) ^ (q / 2) * (∑ i : Fin k, u i y) ^ (q / 2) :=
              Real.mul_rpow (by norm_num) hsum_nn
          _ = (2 : ℝ) ^ q * (∑ i : Fin k, u i y) ^ (q / 2) := by rw [h4_eq]
      have := mul_le_mul_of_nonneg_right h_pt (hf.nonneg y)
      linarith
    exact h_mono.trans (mul_le_mul_of_nonneg_left h_sum_pow (by positivity))
  have hC_eq : (C₀ * q ^ 2 * R) ^ (q / 2) = (Real.sqrt C₀ * q * Real.sqrt R) ^ q := by
    have hsq : C₀ * q ^ 2 * R = (Real.sqrt C₀ * q * Real.sqrt R) ^ 2 := by
      calc C₀ * q ^ 2 * R
          = (Real.sqrt C₀) ^ 2 * q ^ 2 * (Real.sqrt R) ^ 2 := by
            rw [Real.sq_sqrt hC₀.le, Real.sq_sqrt hR]
        _ = (Real.sqrt C₀ * q * Real.sqrt R) ^ 2 := by ring
    rw [hsq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity)]
    congr 1; push_cast; ring
  rw [hC_eq] at h_grad_int_le
  calc (∫ y, |perturbMoments_truncQuad f M H y| ^ q * f y)
      ≤ (Real.sqrt C₀ * q * Real.sqrt R) ^ q *
          ∫ y, (Inputs.gradSq (perturbMoments_truncQuad f M H) y) ^ (q / 2) * f y := h_boot
    _ ≤ (Real.sqrt C₀ * q * Real.sqrt R) ^ q *
          ((2 : ℝ) ^ q * (Real.sqrt C₀ * q * Real.sqrt R) ^ q) :=
        mul_le_mul_of_nonneg_left h_grad_int_le (by positivity)
    _ = (2 * C₀ * q ^ 2 * R) ^ q := by
        have ha : 0 ≤ Real.sqrt C₀ * q * Real.sqrt R := by positivity
        rw [← Real.mul_rpow zero_le_two ha, ← Real.mul_rpow ha (by positivity)]
        congr 1
        calc (Real.sqrt C₀ * q * Real.sqrt R) * (2 * (Real.sqrt C₀ * q * Real.sqrt R))
            = 2 * (Real.sqrt C₀) ^ 2 * q ^ 2 * (Real.sqrt R) ^ 2 := by ring
          _ = 2 * C₀ * q ^ 2 * R := by rw [Real.sq_sqrt hC₀.le, Real.sq_sqrt hR]

private lemma perturbMoments_exists_half_mass_coord {k : ℕ} {f : Vec k → ℝ}
    (hf : FiberDensity f) (i : Fin k) :
    ∃ N : ℝ, 0 ≤ N ∧ (1 / 2 : ℝ) ≤ ∫ y, ({z : Vec k | |z i| ≤ N}).indicator f y := by
  have hf_int : Integrable f := perturbMoments_integrable_of_fiberDensity hf
  let S : ℕ → Set (Vec k) := fun n => {z : Vec k | |z i| ≤ (n : ℝ)}
  have hS_meas : ∀ n, MeasurableSet (S n) := fun n =>
    ((continuous_apply i).abs.measurable) measurableSet_Iic
  have h_tendsto : Filter.Tendsto (fun n => ∫ y, (S n).indicator f y)
      Filter.atTop (nhds (∫ y, f y)) := by
    refine tendsto_integral_of_dominated_convergence f
      (fun n => hf_int.aestronglyMeasurable.indicator (hS_meas n)) hf_int ?_ ?_
    · intro n
      refine Filter.Eventually.of_forall fun y => ?_
      by_cases hy : y ∈ S n
      · simp only [Set.indicator_of_mem hy, Real.norm_eq_abs, abs_of_nonneg (hf.nonneg y), le_rfl]
      · simp only [Set.indicator_of_notMem hy, norm_zero, hf.nonneg y]
    · refine Filter.Eventually.of_forall fun y => ?_
      refine tendsto_nhds_of_eventually_eq ?_
      rw [Filter.eventually_atTop]
      refine ⟨Nat.ceil |y i|, fun n hn => ?_⟩
      have hmem : y ∈ S n := (Nat.le_ceil |y i|).trans (by exact_mod_cast hn)
      exact Set.indicator_of_mem hmem f
  rw [hf.mass] at h_tendsto
  have hev : ∀ᶠ n in Filter.atTop, (1 / 2 : ℝ) < ∫ y, (S n).indicator f y :=
    (tendsto_order.1 h_tendsto).1 (1 / 2) (by norm_num)
  obtain ⟨n₀, hn₀⟩ := hev.exists
  exact ⟨(n₀ : ℝ), Nat.cast_nonneg n₀, hn₀.le⟩

open scoped ContDiff in
private lemma perturbMoments_integrable_coord_sq {k : ℕ} {f : Vec k → ℝ} (hf : FiberDensity f)
    {C₀ R : ℝ} (hC₀ : 0 < C₀) (hR : 0 ≤ R)
    (hP : ∀ b : Vec k → ℝ, ContDiff ℝ ∞ b →
      (∃ B : ℝ, ∀ x, |b x| ≤ B ∧ Inputs.gradSq b x ≤ B) →
        (∫ y, (b y - ∫ z, b z * f z) ^ 2 * f y) ≤ C₀ * R * ∫ y, Inputs.gradSq b y * f y)
    (i : Fin k) :
    Integrable (fun y => (y i) ^ 2 * f y) := by
  have hf_int : Integrable f := perturbMoments_integrable_of_fiberDensity hf
  obtain ⟨N, hN0, hN_mass⟩ := perturbMoments_exists_half_mass_coord hf i
  let S : Set (Vec k) := {z : Vec k | |z i| ≤ N}
  have hS_meas : MeasurableSet S := ((continuous_apply i).abs.measurable) measurableSet_Iic
  have h_unif : ∀ M : ℝ, 0 < M →
      (∫ y, (perturbMoments_psi M (y i)) ^ 2 * f y) ≤ 10 * C₀ * R + 8 * N ^ 2 := by
    intro M hM
    let b : Vec k → ℝ := fun y => perturbMoments_psi M (y i)
    have hb_cd : ContDiff ℝ ∞ b :=
      (perturbMoments_psi_contDiff M).comp (contDiff_pi.mp contDiff_id i)
    have hb_grad : ∀ x, Inputs.gradSq b x ≤ 1 := by
      intro x
      unfold Inputs.gradSq
      have hfd : ∀ j : Fin k, fderiv ℝ b x (Pi.single j 1) =
          perturbMoments_psiDeriv M (x i) * (Pi.single j (1 : ℝ) : Vec k) i := by
        intro j
        dsimp only [b]
        rw [(perturbMoments_hasFDerivAt_phi_coord hM x i).fderiv]
        simp only [_root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      simp_rw [hfd]
      rw [Finset.sum_eq_single i]
      · simp only [Pi.single_eq_same, mul_one]
        have hb_d := perturbMoments_psiDeriv_bounds M (x i)
        nlinarith [hb_d.1, hb_d.2]
      · intro j _ hji
        rw [Pi.single_eq_of_ne' hji, mul_zero, sq, mul_zero]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    have hb_bound : ∃ B : ℝ, ∀ x, |b x| ≤ B ∧ Inputs.gradSq b x ≤ B :=
      ⟨max M 1, fun x => ⟨(perturbMoments_psi_abs_le_M hM (x i)).trans (le_max_left M 1),
        (hb_grad x).trans (le_max_right M 1)⟩⟩
    have hPb := hP b hb_cd hb_bound
    have hgrad_int : Integrable (fun y => Inputs.gradSq b y * f y) := by
      refine perturbMoments_integrable_bdd_mul (B := 1) hf
        ((continuous_finsetSum _ fun j _ =>
          (((hb_cd.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2)
          ).measurable.aestronglyMeasurable) (fun y => ?_)
      have hgrad_b_nn : 0 ≤ Inputs.gradSq b y := Finset.sum_nonneg fun j _ => sq_nonneg _
      rw [abs_of_nonneg hgrad_b_nn]
      exact hb_grad y
    have h_grad_le1 : (∫ y, Inputs.gradSq b y * f y) ≤ 1 := by
      calc (∫ y, Inputs.gradSq b y * f y)
          ≤ ∫ y, f y := integral_mono hgrad_int hf_int fun y => by
            nlinarith [hb_grad y, hf.nonneg y]
        _ = 1 := hf.mass
    have h_var_le : (∫ y, (b y - perturbMoments_truncMean f M i) ^ 2 * f y) ≤ C₀ * R := by
      have hPb' : (∫ y, (b y - perturbMoments_truncMean f M i) ^ 2 * f y) ≤
          C₀ * R * ∫ y, Inputs.gradSq b y * f y := hPb
      exact hPb'.trans ((mul_le_mul_of_nonneg_left h_grad_le1 (mul_nonneg hC₀.le hR)).trans_eq
        (mul_one _))
    set mi : ℝ := perturbMoments_truncMean f M i
    have h_var_int : Integrable (fun y => (b y - mi) ^ 2 * f y) := by
      refine perturbMoments_integrable_bdd_mul (B := (M + |mi|) ^ 2) hf
        (((hb_cd.continuous.sub continuous_const).pow 2).measurable.aestronglyMeasurable)
        (fun y => ?_)
      rw [abs_of_nonneg (sq_nonneg _)]
      have h1 : |b y - mi| ≤ M + |mi| := by
        calc |b y - mi|
            = |b y + (-mi)| := by rw [sub_eq_add_neg]
          _ ≤ |b y| + |-mi| := abs_add_le _ _
          _ ≤ M + |mi| := by rw [abs_neg]; exact add_le_add (perturbMoments_psi_abs_le_M hM (y i)) le_rfl
      rw [← sq_abs (b y - mi)]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have h_mi_pt : ∀ y, mi ^ 2 * S.indicator f y ≤
        2 * ((b y - mi) ^ 2 * f y) + (2 * N ^ 2) * f y := by
      intro y
      by_cases hy : y ∈ S
      · rw [Set.indicator_of_mem hy]
        have hbN : |b y| ≤ N := (perturbMoments_psi_abs_le_self M (y i)).trans hy
        have hb_sq : (b y) ^ 2 ≤ N ^ 2 := by
          rw [← sq_abs (b y)]
          exact pow_le_pow_left₀ (abs_nonneg _) hbN 2
        have h_alg : mi ^ 2 ≤ 2 * (b y - mi) ^ 2 + 2 * N ^ 2 := by
          nlinarith [sq_nonneg (2 * b y - mi), hb_sq]
        have := mul_le_mul_of_nonneg_right h_alg (hf.nonneg y)
        linarith
      · rw [Set.indicator_of_notMem hy, mul_zero]
        have : 0 ≤ (b y - mi) ^ 2 * f y := mul_nonneg (sq_nonneg _) (hf.nonneg y)
        have : 0 ≤ (2 * N ^ 2) * f y := mul_nonneg (by positivity) (hf.nonneg y)
        linarith
    have h_sum_int : Integrable (fun y => 2 * ((b y - mi) ^ 2 * f y) + (2 * N ^ 2) * f y) :=
      (h_var_int.const_mul 2).add (hf_int.const_mul (2 * N ^ 2))
    have h_mi_int := integral_mono
      ((hf_int.indicator hS_meas).const_mul (mi ^ 2)) h_sum_int h_mi_pt
    rw [integral_const_mul, integral_add (h_var_int.const_mul 2) (hf_int.const_mul (2 * N ^ 2)),
      integral_const_mul, integral_const_mul, hf.mass, mul_one] at h_mi_int
    have h_mi_bound : mi ^ 2 ≤ 4 * C₀ * R + 4 * N ^ 2 := by
      have h_half : mi ^ 2 * (1 / 2) ≤ mi ^ 2 * ∫ y, S.indicator f y :=
        mul_le_mul_of_nonneg_left hN_mass (sq_nonneg mi)
      linarith
    have h_b2_int : Integrable (fun y => (b y) ^ 2 * f y) := by
      refine perturbMoments_integrable_bdd_mul (B := M ^ 2) hf
        ((hb_cd.continuous.pow 2).measurable.aestronglyMeasurable) (fun y => ?_)
      rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (b y)]
      exact pow_le_pow_left₀ (abs_nonneg _) (perturbMoments_psi_abs_le_M hM (y i)) 2
    have h_sum2_int : Integrable (fun y => 2 * ((b y - mi) ^ 2 * f y) + (2 * mi ^ 2) * f y) :=
      (h_var_int.const_mul 2).add (hf_int.const_mul (2 * mi ^ 2))
    have h_b2_mono := integral_mono h_b2_int h_sum2_int
      (fun y => by
        change (b y) ^ 2 * f y ≤ 2 * ((b y - mi) ^ 2 * f y) + (2 * mi ^ 2) * f y
        have h_alg : (b y) ^ 2 ≤ 2 * (b y - mi) ^ 2 + 2 * mi ^ 2 := by
          nlinarith [sq_nonneg (b y - 2 * mi)]
        have := mul_le_mul_of_nonneg_right h_alg (hf.nonneg y)
        linarith)
    rw [integral_add (h_var_int.const_mul 2) (hf_int.const_mul (2 * mi ^ 2)),
      integral_const_mul, integral_const_mul, hf.mass, mul_one] at h_b2_mono
    linarith
  have h_fatou := perturbMoments_fatou_lintegral hf
    (F := fun n y => (perturbMoments_psi ((n : ℝ) + 1) (y i)) ^ 2)
    (g := fun y => (y i) ^ 2)
    (B := 10 * C₀ * R + 8 * N ^ 2)
    (fun n => (((perturbMoments_psi_contDiff ((n : ℝ) + 1)).continuous.comp
      (continuous_apply i)).pow 2).measurable)
    (fun n => perturbMoments_integrable_bdd_mul (B := ((n : ℝ) + 1) ^ 2) hf
      ((((perturbMoments_psi_contDiff ((n : ℝ) + 1)).continuous.comp
        (continuous_apply i)).pow 2).measurable.aestronglyMeasurable)
      (fun y => by
        have hM : 0 < (n : ℝ) + 1 := by positivity
        rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (perturbMoments_psi ((n : ℝ) + 1) (y i))]
        exact pow_le_pow_left₀ (abs_nonneg _) (perturbMoments_psi_abs_le_M hM (y i)) 2))
    (fun _ _ => sq_nonneg _)
    (fun n => h_unif ((n : ℝ) + 1) (by positivity))
    (fun y => by
      simpa only [← sq] using
        (perturbMoments_tendsto_psi (y i)).mul (perturbMoments_tendsto_psi (y i)))
  refine ⟨((((continuous_apply i).pow 2).measurable.fun_mul hf.measurable)).aestronglyMeasurable,
    ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have h_eq : (∫⁻ y, ‖(y i) ^ 2 * f y‖ₑ) = ∫⁻ y, ENNReal.ofReal ((y i) ^ 2 * f y) :=
    lintegral_congr fun y => Real.enorm_eq_ofReal (mul_nonneg (sq_nonneg _) (hf.nonneg y))
  rw [h_eq]
  exact h_fatou.trans_lt ENNReal.ofReal_lt_top

private lemma perturbMoments_tendsto_truncMean {k : ℕ} {f : Vec k → ℝ} (hf : FiberDensity f)
    {i : Fin k} (h_sq : Integrable (fun z => (z i) ^ 2 * f z)) :
    Filter.Tendsto (fun n : ℕ => perturbMoments_truncMean f ((n : ℝ) + 1) i)
      Filter.atTop (nhds (mean f i)) := by
  have hf_int : Integrable f := perturbMoments_integrable_of_fiberDensity hf
  unfold perturbMoments_truncMean mean
  refine tendsto_integral_of_dominated_convergence
    (fun z => (z i) ^ 2 * f z + f z) ?_ (h_sq.add hf_int) ?_ ?_
  · intro n
    exact ((((perturbMoments_psi_contDiff ((n : ℝ) + 1)).continuous.comp
      (continuous_apply i)).measurable.fun_mul hf.measurable)).aestronglyMeasurable
  · intro n
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg z)]
    have h1 : |perturbMoments_psi ((n : ℝ) + 1) (z i)| ≤ (z i) ^ 2 + 1 := by
      have h2 := perturbMoments_psi_abs_le_self ((n : ℝ) + 1) (z i)
      nlinarith [sq_abs (z i), sq_nonneg (|z i| - 1), abs_nonneg (z i)]
    have := mul_le_mul_of_nonneg_right h1 (hf.nonneg z)
    linarith
  · exact Filter.Eventually.of_forall fun z =>
      (perturbMoments_tendsto_psi (z i)).mul tendsto_const_nhds

private lemma perturbMoments_tendsto_truncQuad_center {k : ℕ} {f : Vec k → ℝ}
    (hf : FiberDensity f)
    (h_sq : ∀ i : Fin k, Integrable (fun z => (z i) ^ 2 * f z))
    (h_mean : ∀ i : Fin k, Filter.Tendsto
      (fun n : ℕ => perturbMoments_truncMean f ((n : ℝ) + 1) i)
      Filter.atTop (nhds (mean f i)))
    (H : Mat k) :
    Filter.Tendsto
      (fun n : ℕ => ∫ z, perturbMoments_truncQuadRaw f ((n : ℝ) + 1) H z * f z)
      Filter.atTop (nhds (∫ z, quad H (z - mean f) * f z)) := by
  have hf_int : Integrable f := perturbMoments_integrable_of_fiberDensity hf
  choose Bm hBm0 hBm using fun i => perturbMoments_tendsto_bdd (h_mean i)
  let domTerm : Fin k → Fin k → Vec k → ℝ := fun r s z =>
    |H r s| * (2 * ((z r) ^ 2 * f z) + 2 * ((z s) ^ 2 * f z) +
      (2 * (Bm r) ^ 2 + 2 * (Bm s) ^ 2) * f z)
  have h_dom_int : Integrable (fun z => ∑ r : Fin k, ∑ s : Fin k, domTerm r s z) := by
    refine integrable_finsetSum Finset.univ fun r _ =>
      integrable_finsetSum Finset.univ fun s _ => ?_
    exact ((((h_sq r).const_mul 2).add ((h_sq s).const_mul 2)).add
      (hf_int.const_mul (2 * (Bm r) ^ 2 + 2 * (Bm s) ^ 2))).const_mul |H r s|
  refine tendsto_integral_of_dominated_convergence
    (fun z => ∑ r : Fin k, ∑ s : Fin k, domTerm r s z) ?_ h_dom_int ?_ ?_
  · intro n
    have h_raw_cont : Continuous (perturbMoments_truncQuadRaw f ((n : ℝ) + 1) H) := by
      unfold perturbMoments_truncQuadRaw quad perturbMoments_phi
      refine continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun s _ => ?_
      have hc : ∀ j : Fin k, Continuous
          (fun z : Vec k => (perturbMoments_psi ((n : ℝ) + 1) (z j) -
            perturbMoments_truncMean f ((n : ℝ) + 1) j)) := fun j =>
        (((perturbMoments_psi_contDiff ((n : ℝ) + 1)).continuous.comp
          (continuous_apply j)).sub continuous_const)
      exact ((hc r).mul continuous_const).mul (hc s)
    exact (h_raw_cont.measurable.fun_mul hf.measurable).aestronglyMeasurable
  · intro n
    refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg z)]
    have h_raw_abs : |perturbMoments_truncQuadRaw f ((n : ℝ) + 1) H z| * f z ≤
        ∑ r : Fin k, ∑ s : Fin k, domTerm r s z := by
      have h_le1 : |perturbMoments_truncQuadRaw f ((n : ℝ) + 1) H z| ≤
          ∑ r : Fin k, ∑ s : Fin k, |H r s| *
            (2 * (z r) ^ 2 + 2 * (z s) ^ 2 + 2 * (Bm r) ^ 2 + 2 * (Bm s) ^ 2) := by
        simp only [perturbMoments_truncQuadRaw, quad, perturbMoments_phi, Pi.sub_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
        rw [abs_mul, abs_mul]
        have hr : |perturbMoments_psi ((n : ℝ) + 1) (z r) -
            perturbMoments_truncMean f ((n : ℝ) + 1) r| ≤ |z r| + Bm r := by
          calc |perturbMoments_psi ((n : ℝ) + 1) (z r) -
                perturbMoments_truncMean f ((n : ℝ) + 1) r|
              = |perturbMoments_psi ((n : ℝ) + 1) (z r) +
                  (-perturbMoments_truncMean f ((n : ℝ) + 1) r)| := by rw [sub_eq_add_neg]
            _ ≤ |perturbMoments_psi ((n : ℝ) + 1) (z r)| +
                  |-perturbMoments_truncMean f ((n : ℝ) + 1) r| := abs_add_le _ _
            _ ≤ |z r| + Bm r := by
                rw [abs_neg]
                exact add_le_add (perturbMoments_psi_abs_le_self _ (z r)) (hBm r n)
        have hs : |perturbMoments_psi ((n : ℝ) + 1) (z s) -
            perturbMoments_truncMean f ((n : ℝ) + 1) s| ≤ |z s| + Bm s := by
          calc |perturbMoments_psi ((n : ℝ) + 1) (z s) -
                perturbMoments_truncMean f ((n : ℝ) + 1) s|
              = |perturbMoments_psi ((n : ℝ) + 1) (z s) +
                  (-perturbMoments_truncMean f ((n : ℝ) + 1) s)| := by rw [sub_eq_add_neg]
            _ ≤ |perturbMoments_psi ((n : ℝ) + 1) (z s)| +
                  |-perturbMoments_truncMean f ((n : ℝ) + 1) s| := abs_add_le _ _
            _ ≤ |z s| + Bm s := by
                rw [abs_neg]
                exact add_le_add (perturbMoments_psi_abs_le_self _ (z s)) (hBm s n)
        have h_prod : (|perturbMoments_psi ((n : ℝ) + 1) (z r) -
            perturbMoments_truncMean f ((n : ℝ) + 1) r| *
            |perturbMoments_psi ((n : ℝ) + 1) (z s) -
            perturbMoments_truncMean f ((n : ℝ) + 1) s|) ≤
            2 * (z r) ^ 2 + 2 * (z s) ^ 2 + 2 * (Bm r) ^ 2 + 2 * (Bm s) ^ 2 := by
          have h_step1 : (|perturbMoments_psi ((n : ℝ) + 1) (z r) -
              perturbMoments_truncMean f ((n : ℝ) + 1) r| *
              |perturbMoments_psi ((n : ℝ) + 1) (z s) -
              perturbMoments_truncMean f ((n : ℝ) + 1) s|) ≤
              (|z r| + Bm r) * (|z s| + Bm s) :=
            mul_le_mul hr hs (abs_nonneg _) (add_nonneg (abs_nonneg _) (hBm0 r))
          have h_step2 : (|z r| + Bm r) * (|z s| + Bm s) ≤
              2 * (z r) ^ 2 + 2 * (z s) ^ 2 + 2 * (Bm r) ^ 2 + 2 * (Bm s) ^ 2 := by
            nlinarith [sq_abs (z r), sq_abs (z s), sq_nonneg (|z r| - Bm r),
              sq_nonneg (|z s| - Bm s), sq_nonneg ((|z r| + Bm r) - (|z s| + Bm s))]
          exact h_step1.trans h_step2
        have h_comm : |perturbMoments_psi ((n : ℝ) + 1) (z r) -
            perturbMoments_truncMean f ((n : ℝ) + 1) r| * |H r s| *
            |perturbMoments_psi ((n : ℝ) + 1) (z s) -
            perturbMoments_truncMean f ((n : ℝ) + 1) s| =
            |H r s| * (|perturbMoments_psi ((n : ℝ) + 1) (z r) -
            perturbMoments_truncMean f ((n : ℝ) + 1) r| *
            |perturbMoments_psi ((n : ℝ) + 1) (z s) -
            perturbMoments_truncMean f ((n : ℝ) + 1) s|) := by ring
        rw [h_comm]
        exact mul_le_mul_of_nonneg_left h_prod (abs_nonneg _)
      calc |perturbMoments_truncQuadRaw f ((n : ℝ) + 1) H z| * f z
          ≤ (∑ r : Fin k, ∑ s : Fin k, |H r s| *
              (2 * (z r) ^ 2 + 2 * (z s) ^ 2 + 2 * (Bm r) ^ 2 + 2 * (Bm s) ^ 2)) * f z :=
            mul_le_mul_of_nonneg_right h_le1 (hf.nonneg z)
        _ = ∑ r : Fin k, ∑ s : Fin k, domTerm r s z := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun s _ => ?_
            dsimp [domTerm]
            ring
    exact h_raw_abs
  · refine Filter.Eventually.of_forall fun z => ?_
    have h_raw_lim : Filter.Tendsto
        (fun n : ℕ => perturbMoments_truncQuadRaw f ((n : ℝ) + 1) H z)
        Filter.atTop (nhds (quad H (z - mean f))) := by
      simp only [perturbMoments_truncQuadRaw, quad, perturbMoments_phi, Pi.sub_apply]
      refine tendsto_finsetSum Finset.univ fun r _ =>
        tendsto_finsetSum Finset.univ fun s _ => ?_
      exact (((perturbMoments_tendsto_psi (z r)).sub (h_mean r)).mul
        tendsto_const_nhds).mul ((perturbMoments_tendsto_psi (z s)).sub (h_mean s))
    exact h_raw_lim.mul tendsto_const_nhds

/-- Moment growth of linear and centered quadratic tests under a log-concave law, with
absolute constants, from the Poincaré inequality of Song and Zhang. -/
theorem quadratic_moments (hSZ : Inputs.SongZhang) : ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℕ) (f : Vec k → ℝ) (R : ℝ), FiberDensity f → 0 ≤ R →
      (∀ v, quad (cov f) v ≤ R * sqNorm v) → ∀ q : ℝ, 2 ≤ q →
        (∀ v : Vec k, sqNorm v = 1 →
          (∫ y, |∑ i, v i * (y i - mean f i)| ^ q * f y) ≤ (C * q * Real.sqrt R) ^ q) ∧
        ∀ H : Mat k, H.IsSymm → frobSq H = 1 →
          (∫ y, |quad H (y - mean f) - ∫ z, quad H (z - mean f) * f z| ^ q * f y) ≤
            (C * q ^ 2 * R) ^ q := by
  obtain ⟨C₀, hC₀, hP_all⟩ := poincare_of_cov hSZ
  let C : ℝ := Real.sqrt C₀ + 2 * C₀
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, ?_⟩
  intro k f R hf hR hcov q hq
  have hq0 : 0 ≤ q := by linarith
  have hP := hP_all k f R hf hR hcov
  have h_sq_int : ∀ i : Fin k, Integrable (fun z => (z i) ^ 2 * f z) :=
    fun i => perturbMoments_integrable_coord_sq hf hC₀ hR hP i
  have h_mean_lim : ∀ i : Fin k, Filter.Tendsto
      (fun n : ℕ => perturbMoments_truncMean f ((n : ℝ) + 1) i)
      Filter.atTop (nhds (mean f i)) :=
    fun i => perturbMoments_tendsto_truncMean hf (h_sq_int i)
  have h_abs_q_cont : Continuous (fun t : ℝ => |t| ^ q) :=
    (Real.continuous_rpow_const hq0).comp continuous_abs
  refine ⟨?_, ?_⟩
  · intro v hv
    have h_fn_bound : ∀ n : ℕ,
        (∫ y, |perturbMoments_truncLin f ((n : ℝ) + 1) v y| ^ q * f y) ≤
          (Real.sqrt C₀ * q * Real.sqrt R) ^ q := by
      intro n
      have hm := perturbMoments_truncLin_moment hf hC₀ hR hP (by positivity : 0 < (n : ℝ) + 1)
        hq v
      rw [hv, Real.one_rpow, mul_one] at hm
      exact hm
    have h_fn_meas : ∀ n : ℕ,
        Measurable (fun y => |perturbMoments_truncLin f ((n : ℝ) + 1) v y| ^ q) := by
      intro n
      have h_cd := (perturbMoments_truncLin_props hf (by positivity : 0 < (n : ℝ) + 1) v).1
      exact (h_abs_q_cont.comp h_cd.continuous).measurable
    have h_fn_int : ∀ n : ℕ,
        Integrable (fun y => |perturbMoments_truncLin f ((n : ℝ) + 1) v y| ^ q * f y) := by
      intro n
      obtain ⟨h_cd, h_bdd, _, _⟩ :=
        perturbMoments_truncLin_props hf (by positivity : 0 < (n : ℝ) + 1) v
      let Bn : ℝ := ∑ i : Fin k, |v i| * (((n : ℝ) + 1) +
        |perturbMoments_truncMean f ((n : ℝ) + 1) i|)
      have hBn0 : 0 ≤ Bn := Finset.sum_nonneg fun i _ => by positivity
      refine perturbMoments_integrable_bdd_mul (B := Bn ^ q) hf
        ((h_abs_q_cont.comp h_cd.continuous).measurable.aestronglyMeasurable) (fun y => ?_)
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) (h_bdd y) hq0
    have h_lim : ∀ y : Vec k, Filter.Tendsto
        (fun n : ℕ => |perturbMoments_truncLin f ((n : ℝ) + 1) v y| ^ q)
        Filter.atTop (nhds (|∑ i, v i * (y i - mean f i)| ^ q)) := by
      intro y
      have h_inner : Filter.Tendsto
          (fun n : ℕ => perturbMoments_truncLin f ((n : ℝ) + 1) v y)
          Filter.atTop (nhds (∑ i, v i * (y i - mean f i))) := by
        unfold perturbMoments_truncLin
        refine tendsto_finsetSum Finset.univ fun i _ => ?_
        exact tendsto_const_nhds.mul ((perturbMoments_tendsto_psi (y i)).sub (h_mean_lim i))
      exact (h_abs_q_cont.tendsto _).comp h_inner
    have h_lint := perturbMoments_fatou_lintegral hf h_fn_meas h_fn_int
      (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) h_fn_bound h_lim
    have h_int_le := perturbMoments_integral_le_of_lintegral_le
      (fun y => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hf.nonneg y))
      (by positivity) h_lint
    have hC_le : Real.sqrt C₀ * q * Real.sqrt R ≤ C * q * Real.sqrt R := by
      have : Real.sqrt C₀ ≤ C := by dsimp [C]; linarith
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right this hq0) (Real.sqrt_nonneg R)
    exact h_int_le.trans (Real.rpow_le_rpow (by positivity) hC_le hq0)
  · intro H hH hfrob
    have h_fn_bound : ∀ n : ℕ,
        (∫ y, |perturbMoments_truncQuad f ((n : ℝ) + 1) H y| ^ q * f y) ≤
          (2 * C₀ * q ^ 2 * R) ^ q :=
      fun n => perturbMoments_truncQuad_moment hf hC₀ hR hP (by positivity : 0 < (n : ℝ) + 1)
        hq H hH hfrob
    have h_fn_meas : ∀ n : ℕ,
        Measurable (fun y => |perturbMoments_truncQuad f ((n : ℝ) + 1) H y| ^ q) := by
      intro n
      have h_cd := (perturbMoments_truncQuad_props hf (by positivity : 0 < (n : ℝ) + 1) H hH).1
      exact (h_abs_q_cont.comp h_cd.continuous).measurable
    have h_fn_int : ∀ n : ℕ,
        Integrable (fun y => |perturbMoments_truncQuad f ((n : ℝ) + 1) H y| ^ q * f y) := by
      intro n
      obtain ⟨h_cd, ⟨Bn, hBn⟩, _, _⟩ :=
        perturbMoments_truncQuad_props hf (by positivity : 0 < (n : ℝ) + 1) H hH
      refine perturbMoments_integrable_bdd_mul (B := (max Bn 0) ^ q) hf
        ((h_abs_q_cont.comp h_cd.continuous).measurable.aestronglyMeasurable) (fun y => ?_)
      rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      exact Real.rpow_le_rpow (abs_nonneg _) ((hBn y).1.trans (le_max_left Bn 0)) hq0
    have h_center_lim := perturbMoments_tendsto_truncQuad_center hf h_sq_int h_mean_lim H
    have h_lim : ∀ y : Vec k, Filter.Tendsto
        (fun n : ℕ => |perturbMoments_truncQuad f ((n : ℝ) + 1) H y| ^ q)
        Filter.atTop
        (nhds (|quad H (y - mean f) - ∫ z, quad H (z - mean f) * f z| ^ q)) := by
      intro y
      have h_raw_y : Filter.Tendsto
          (fun n : ℕ => perturbMoments_truncQuadRaw f ((n : ℝ) + 1) H y)
          Filter.atTop (nhds (quad H (y - mean f))) := by
        simp only [perturbMoments_truncQuadRaw, quad, perturbMoments_phi, Pi.sub_apply]
        refine tendsto_finsetSum Finset.univ fun r _ =>
          tendsto_finsetSum Finset.univ fun s _ => ?_
        exact (((perturbMoments_tendsto_psi (y r)).sub (h_mean_lim r)).mul
          tendsto_const_nhds).mul ((perturbMoments_tendsto_psi (y s)).sub (h_mean_lim s))
      exact (h_abs_q_cont.tendsto _).comp (h_raw_y.sub h_center_lim)
    have h_lint := perturbMoments_fatou_lintegral hf h_fn_meas h_fn_int
      (fun _ _ => Real.rpow_nonneg (abs_nonneg _) _) h_fn_bound h_lim
    have h_int_le := perturbMoments_integral_le_of_lintegral_le
      (fun y => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (hf.nonneg y))
      (by positivity) h_lint
    have hC_le : 2 * C₀ * q ^ 2 * R ≤ C * q ^ 2 * R := by
      have : 2 * C₀ ≤ C := by dsimp [C]; linarith [Real.sqrt_nonneg C₀]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right this (sq_nonneg q)) hR
    exact h_int_le.trans (Real.rpow_le_rpow (by positivity) hC_le hq0)

end CubeMarginal
