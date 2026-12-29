-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Core.PerturbDefs
public import CubeMarginal.Core.PerturbMoments
public import CubeMarginal.Core.DensityTools

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal

namespace CubeMarginal

variable {k : ℕ} {f : Vec k → ℝ} {γ R : ℝ} {ν : Measure (Vec k)}

/-- The logarithm in the defect. -/
private def ell (γ : ℝ) : ℝ := Real.log (Real.exp 1 + 1 / γ)

private theorem ell_ge_one (hγ : 0 ≤ γ) : 1 ≤ ell γ := by
  have h1 : 0 ≤ 1 / γ := by positivity
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ ≤ _ := Real.log_le_log (Real.exp_pos 1) (by linarith)

private theorem exp_neg_ell (hγ : 0 < γ) : Real.exp (-ell γ) ≤ γ := by
  have h1 : 0 < 1 / γ := by positivity
  have h2 : 0 < Real.exp 1 + 1 / γ := by positivity
  rw [Real.exp_neg, ell, Real.exp_log h2, inv_le_comm₀ h2 hγ, ← one_div]
  linarith [Real.exp_pos 1]

private theorem exp_le (h0 : 0 ≤ γ) (h1 : γ ≤ 1 / 4) : Real.exp γ - 1 ≤ 2 * γ := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := γ) (by rw [abs_of_nonneg h0]; linarith)
  have := (abs_le.mp h).2
  nlinarith

/-- A pointwise substitute for Hölder's inequality. -/
private theorem le_level {b l q : ℝ} (hb : 0 ≤ b) (hl : 0 < l) (hq : 1 ≤ q) :
    b ≤ l + l ^ (1 - q) * b ^ q := by
  have h0 : 0 ≤ l ^ (1 - q) * b ^ q := by positivity
  rcases le_total b l with h | h
  · linarith
  · have hb' : 0 < b := hl.trans_le h
    have h1 : l ^ (q - 1) ≤ b ^ (q - 1) := Real.rpow_le_rpow hl.le h (by linarith)
    have h2 : l ^ (1 - q) * l ^ (q - 1) = 1 := by
      rw [← Real.rpow_add hl, show 1 - q + (q - 1) = 0 by ring, Real.rpow_zero]
    have h3 : b ^ q = b ^ (q - 1) * b := by
      rw [← Real.rpow_add_one hb'.ne', sub_add_cancel]
    have h4 : b ≤ l ^ (1 - q) * b ^ q := by
      calc b = l ^ (1 - q) * l ^ (q - 1) * b := by rw [h2, one_mul]
        _ ≤ l ^ (1 - q) * b ^ (q - 1) * b := by gcongr
        _ = _ := by rw [h3]; ring
    linarith

/-- A centered test moves little under the change of law. -/
private theorem test_bound {μ ν : Measure (Vec k)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1 / 4) (h : ν ≤ ENNReal.ofReal (Real.exp γ) • μ) {b : Vec k → ℝ}
    (hb : Integrable b μ) (hb0 : (∫ y, b y ∂μ) = 0) {M : ℝ} (hM : 0 < M)
    (hi : Integrable (fun y => |b y| ^ (2 * ell γ)) μ)
    (hq : (∫ y, |b y| ^ (2 * ell γ) ∂μ) ≤ M ^ (2 * ell γ)) : |∫ y, b y ∂ν| ≤ 6 * γ * M := by
  obtain ⟨s, hs⟩ : ∃ s, s = ENNReal.ofReal (Real.exp γ) := ⟨_, rfl⟩
  have hst : s ≠ ⊤ := by rw [hs]; exact ENNReal.ofReal_ne_top
  have hsr : s.toReal = Real.exp γ := by rw [hs, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  rw [← hs] at h
  have : IsFiniteMeasure (s • μ) := Measure.smul_finite μ hst
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = s • μ - ν := ⟨_, rfl⟩
  have hsum : σ + ν = s • μ := by rw [hσ]; exact Measure.sub_add_cancel_of_le h
  have hσle : σ ≤ s • μ := by rw [hσ]; exact Measure.sub_le
  have : IsFiniteMeasure σ := isFiniteMeasure_of_le _ hσle
  have hmass : σ.real univ = Real.exp γ - 1 := by
    have h1 : σ.real univ + ν.real univ = (s • μ).real univ := by
      rw [← hsum, measureReal_add_apply]
    rw [measureReal_ennreal_smul_apply, probReal_univ (μ := ν), probReal_univ (μ := μ), hsr] at h1
    linarith
  have ibs : Integrable b (s • μ) := hb.smul_measure hst
  have hbσ : Integrable b σ := ibs.mono_measure hσle
  have hbν : Integrable b ν := ibs.mono_measure h
  have hzero : (∫ y, b y ∂σ) + ∫ y, b y ∂ν = 0 := by
    rw [← integral_add_measure hbσ hbν, hsum, integral_smul_measure, hb0, smul_zero]
  have habs : |∫ y, b y ∂ν| ≤ ∫ y, |b y| ∂σ := by
    rw [show (∫ y, b y ∂ν) = -∫ y, b y ∂σ by linarith, abs_neg]
    exact abs_integral_le_integral_abs
  refine habs.trans ?_
  rcases hγ0.eq_or_lt with h0 | hγ
  · have hz : σ = 0 := by
      rw [← h0, Real.exp_zero, sub_self] at hmass
      rwa [← Measure.measure_univ_eq_zero, ← measureReal_eq_zero_iff]
    rw [hz, integral_zero_measure, ← h0]
    simp
  have hl1 := ell_ge_one hγ.le
  obtain ⟨q, hqd⟩ : ∃ q, q = 2 * ell γ := ⟨_, rfl⟩
  rw [← hqd] at hi hq
  have hq2 : 2 ≤ q := by linarith
  obtain ⟨E, hE⟩ : ∃ E, E = Real.exp (1 / 2) := ⟨_, rfl⟩
  have hE0 : 0 < E := by rw [hE]; exact Real.exp_pos _
  have hE1 : E ≤ 5 / 3 := by
    have h1 : E ^ 2 = Real.exp 1 := by rw [hE, ← Real.exp_nat_mul]; norm_num
    have h2 := Real.exp_one_lt_d9
    nlinarith
  have hl : 0 < M * E := by positivity
  have hiσ : Integrable (fun y => |b y| ^ q) σ := (hi.smul_measure hst).mono_measure hσle
  have hqσ : (∫ y, |b y| ^ q ∂σ) ≤ Real.exp γ * M ^ q := by
    calc (∫ y, |b y| ^ q ∂σ) ≤ ∫ y, |b y| ^ q ∂(s • μ) :=
          integral_mono_measure hσle
            (Eventually.of_forall fun y => Real.rpow_nonneg (abs_nonneg _) _) (hi.smul_measure hst)
      _ = Real.exp γ * ∫ y, |b y| ^ q ∂μ := by rw [integral_smul_measure, hsr, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
  have hpow : (M * E) ^ (1 - q) * M ^ q ≤ M * E * γ := by
    have h1 : E ^ (1 - q) = E * Real.exp (-ell γ) := by
      rw [hE, ← Real.exp_mul, ← Real.exp_add]
      congr 1; rw [hqd]; ring
    have h2 : M ^ (1 - q) * M ^ q = M := by
      rw [← Real.rpow_add hM, sub_add_cancel, Real.rpow_one]
    calc (M * E) ^ (1 - q) * M ^ q = (M ^ (1 - q) * M ^ q) * E ^ (1 - q) := by
          rw [Real.mul_rpow hM.le hE0.le]; ring
      _ = M * E * Real.exp (-ell γ) := by rw [h1, h2]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (exp_neg_ell hγ) hl.le
  have i1 : Integrable (fun _ : Vec k => M * E) σ := integrable_const _
  have i2 : Integrable (fun y => (M * E) ^ (1 - q) * |b y| ^ q) σ := hiσ.const_mul _
  have i3 : Integrable (fun y => M * E + (M * E) ^ (1 - q) * |b y| ^ q) σ := i1.add i2
  have hexp : Real.exp γ ≤ 3 / 2 := by linarith [exp_le hγ.le hγ1]
  have hp0 : 0 ≤ (M * E) ^ (1 - q) * M ^ q := by positivity
  calc (∫ y, |b y| ∂σ) ≤ ∫ y, (M * E + (M * E) ^ (1 - q) * |b y| ^ q) ∂σ :=
        integral_mono hbσ.abs i3 fun y => le_level (abs_nonneg _) hl (by linarith)
    _ = (Real.exp γ - 1) * (M * E) + (M * E) ^ (1 - q) * ∫ y, |b y| ^ q ∂σ := by
        rw [integral_add i1 i2, integral_const, hmass, smul_eq_mul, integral_const_mul]
    _ ≤ 2 * γ * (M * E) + (M * E) ^ (1 - q) * (Real.exp γ * M ^ q) := by
        refine add_le_add (mul_le_mul_of_nonneg_right (exp_le hγ.le hγ1) hl.le) ?_
        exact mul_le_mul_of_nonneg_left hqσ (by positivity)
    _ = 2 * γ * (M * E) + Real.exp γ * ((M * E) ^ (1 - q) * M ^ q) := by ring
    _ ≤ 2 * γ * (M * E) + 3 / 2 * (M * E * γ) :=
        add_le_add le_rfl (mul_le_mul hexp hpow hp0 (by norm_num))
    _ = 7 / 2 * (γ * M) * E := by ring
    _ ≤ 7 / 2 * (γ * M) * (5 / 3) := mul_le_mul_of_nonneg_left hE1 (by positivity)
    _ ≤ 6 * γ * M := by nlinarith [mul_pos hγ hM]

/-! ### Moments of the two laws -/

private theorem tame_shift (m : Vec k) (i : Fin k) : Tame (fun y : Vec k => y i - m i) :=
  (Tame.coord i).sub (Tame.const _)

private theorem tame_pair (m : Vec k) (i j : Fin k) :
    Tame (fun y : Vec k => (y i - m i) * (y j - m j)) := (tame_shift m i).mul (tame_shift m j)

private theorem law_integrable (hf : FiberDensity f) {b : Vec k → ℝ} (hb : Tame b) :
    Integrable b (densityLaw f) := hf.props.1.integrable_iff.mpr (hb.integrable hf)

private theorem law_integral (hf : FiberDensity f) (b : Vec k → ℝ) :
    (∫ y, b y ∂densityLaw f) = ∫ y, b y * f y := hf.props.1.integral b

private theorem new_integrable (hf : FiberDensity f)
    (h : ν ≤ ENNReal.ofReal (Real.exp γ) • densityLaw f) {b : Vec k → ℝ} (hb : Tame b) :
    Integrable b ν :=
  ((law_integrable hf hb).smul_measure ENNReal.ofReal_ne_top).mono_measure h

/-- A linear test under the new law. -/
private theorem linear_new (hf : FiberDensity f) [IsProbabilityMeasure ν]
    (h : ν ≤ ENNReal.ofReal (Real.exp γ) • densityLaw f) (v : Vec k) :
    (∫ y, ∑ i, v i * (y i - mean f i) ∂ν) = ∑ i, v i * (lawMean ν - mean f) i := by
  have h1 (i : Fin k) : Integrable (fun y : Vec k => v i * (y i - mean f i)) ν :=
    new_integrable hf h ((tame_shift _ i).const_mul _)
  rw [integral_finsetSum _ fun i _ => h1 i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_sub (new_integrable hf h (Tame.coord i)) (integrable_const _),
    integral_const, probReal_univ, one_smul]
  rfl

private theorem linear_old (hf : FiberDensity f) (v : Vec k) :
    (∫ y, ∑ i, v i * (y i - mean f i) ∂densityLaw f) = 0 := by
  have hp : IsProbabilityMeasure (densityLaw f) := hf.props.1.prob
  have h1 (i : Fin k) : Integrable (fun y : Vec k => v i * (y i - mean f i)) (densityLaw f) :=
    law_integrable hf ((tame_shift _ i).const_mul _)
  rw [integral_finsetSum _ fun i _ => h1 i]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_const_mul, integral_sub (law_integrable hf (Tame.coord i)) (integrable_const _),
    integral_const, probReal_univ, one_smul, law_integral hf]
  have : (∫ y, y i * f y) = mean f i := rfl
  rw [this, sub_self, mul_zero]

private theorem quad_expand (H : Mat k) (m y : Vec k) :
    quad H (y - m) = ∑ i, ∑ j, H i j * ((y i - m i) * (y j - m j)) := by
  simp only [quad, Pi.sub_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem tame_quad (H : Mat k) (m : Vec k) : Tame (fun y : Vec k => quad H (y - m)) := by
  simp only [quad_expand]
  exact Tame.sum _ fun i => Tame.sum _ fun j => (tame_pair m i j).const_mul _

private theorem sum_integral {μ : Measure (Vec k)} (c : Fin k → Fin k → ℝ)
    (F : Fin k → Fin k → Vec k → ℝ) (hi : ∀ i j, Integrable (F i j) μ) :
    (∫ y, ∑ i, ∑ j, c i j * F i j y ∂μ) = ∑ i, ∑ j, c i j * ∫ y, F i j y ∂μ := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi i j).const_mul _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hi i j).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

private theorem quad_integral {μ : Measure (Vec k)} (H : Mat k) (m : Vec k)
    (hi : ∀ i j, Integrable (fun y : Vec k => (y i - m i) * (y j - m j)) μ) :
    (∫ y, quad H (y - m) ∂μ) = ∑ i, ∑ j, H i j * ∫ y, (y i - m i) * (y j - m j) ∂μ := by
  simp only [quad_expand]
  exact sum_integral (fun i j => H i j) (fun i j y => (y i - m i) * (y j - m j)) hi

/-- The second moments of the new law about the old mean. -/
private def oldSecond (f : Vec k → ℝ) (ν : Measure (Vec k)) : Mat k :=
  Matrix.of fun i j => ∫ y, (y i - mean f i) * (y j - mean f j) ∂ν

private theorem lawCov_eq (hf : FiberDensity f) [IsProbabilityMeasure ν]
    (h : ν ≤ ENNReal.ofReal (Real.exp γ) • densityLaw f) (i j : Fin k) :
    lawCov ν i j = oldSecond f ν i j - (lawMean ν - mean f) i * (lawMean ν - mean f) j := by
  obtain ⟨a, ha⟩ : ∃ a, a = lawMean ν - mean f := ⟨_, rfl⟩
  have hm (l : Fin k) : lawMean ν l = mean f l + a l := by rw [ha, Pi.sub_apply]; ring
  have h1 (l : Fin k) : (∫ y, (y l - mean f l) ∂ν) = a l := by
    rw [integral_sub (new_integrable hf h (Tame.coord l)) (integrable_const _), integral_const,
      probReal_univ, one_smul, ha]
    rfl
  have i1 := new_integrable hf h (tame_pair (mean f) i j)
  have i2 : Integrable (fun y : Vec k => a j * (y i - mean f i)) ν :=
    new_integrable hf h ((tame_shift (mean f) i).const_mul _)
  have i3 : Integrable (fun y : Vec k => a i * (y j - mean f j)) ν :=
    new_integrable hf h ((tame_shift (mean f) j).const_mul _)
  have i12 : Integrable (fun y : Vec k => (y i - mean f i) * (y j - mean f j) -
      a j * (y i - mean f i)) ν := i1.sub i2
  have i123 : Integrable (fun y : Vec k => (y i - mean f i) * (y j - mean f j) -
      a j * (y i - mean f i) - a i * (y j - mean f j)) ν := i12.sub i3
  have he : (fun y : Vec k => (y i - lawMean ν i) * (y j - lawMean ν j)) = fun y =>
      ((y i - mean f i) * (y j - mean f j) - a j * (y i - mean f i) - a i * (y j - mean f j)) +
        a i * a j := by
    funext y; rw [hm, hm]; ring
  rw [← ha]
  simp only [lawCov, oldSecond, Matrix.of_apply]
  rw [he, integral_add i123 (integrable_const _), integral_sub i12 i3, integral_sub i1 i2,
    integral_const_mul, integral_const_mul, h1, h1, integral_const, probReal_univ, one_smul]
  ring

/-- Stated for a general matrix, so that checking it never unfolds a covariance. -/
private theorem quad_pos_of_posDef {A : Mat k} (hA : A.PosDef) {v : Vec k} (hv : v ≠ 0) :
    0 < quad A v := by
  rw [quad_dot]
  simpa using hA.dotProduct_mulVec_pos hv

private theorem frobSq_sub_le (A B : Mat k) : frobSq (A - B) ≤ 2 * frobSq A + 2 * frobSq B := by
  simp only [frobSq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.sub_apply]
  nlinarith [sq_nonneg (A i j + B i j)]

/-- A probability whose density relative to a log-concave law is at most `e^γ` has nearly
the same mean and covariance. -/
theorem perturbed_moments (hSZ : Inputs.SongZhang) : ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℕ) (f : Vec k → ℝ) (R γ : ℝ) (ν : Measure (Vec k)), FiberDensity f → 0 ≤ R →
      (∀ v, quad (cov f) v ≤ R * sqNorm v) → 0 ≤ γ → γ ≤ 1 / 4 → IsProbabilityMeasure ν →
      ν ≤ ENNReal.ofReal (Real.exp γ) • densityLaw f →
        sqNorm (lawMean ν - mean f) ≤ C * R * defect γ ^ 2 ∧
        frobSq (lawCov ν - cov f) ≤ C * R ^ 2 * defect γ ^ 2 := by
  obtain ⟨C, hC, hmom⟩ := quadratic_moments hSZ
  refine ⟨144 * C ^ 2 + 1152 * C ^ 2 + 2 * (144 * C ^ 2) ^ 2, by positivity,
    fun k f R γ ν hf hR0 hR hγ0 hγ1 hν h => ?_⟩
  obtain ⟨hl, h2, hpd⟩ := hf.props
  have hp : IsProbabilityMeasure (densityLaw f) := hl.prob
  -- the empty case
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨?_, ?_⟩
    · simp only [sqNorm, Finset.univ_eq_empty, Finset.sum_empty]; positivity
    · simp only [frobSq, Finset.univ_eq_empty, Finset.sum_empty]; positivity
  have hR1 : 0 < R := by
    have hv : sqNorm (Pi.single ⟨0, hk⟩ (1 : ℝ) : Vec k) = 1 := by
      simp [sqNorm, Pi.single_apply]
    have h3 := hR (Pi.single ⟨0, hk⟩ (1 : ℝ))
    rw [hv, mul_one] at h3
    refine lt_of_lt_of_le ?_ h3
    refine quad_pos_of_posDef hpd fun h0 => ?_
    have := congrFun h0 ⟨0, hk⟩
    simp at this
  have hl1 := ell_ge_one hγ0
  obtain ⟨l, hld⟩ : ∃ l, l = ell γ := ⟨_, rfl⟩
  have hdef : defect γ = γ * l ^ 2 := by rw [hld]; rfl
  obtain ⟨m1, m2⟩ := hmom k f R hf hR0 hR (2 * ell γ) (by linarith)
  rw [← hld] at m1 m2 hl1
  have hl0 : 0 < l := by linarith
  -- the mean
  obtain ⟨a, ha⟩ : ∃ a, a = lawMean ν - mean f := ⟨_, rfl⟩
  have hmean : sqNorm a ≤ (6 * γ * (C * (2 * l) * Real.sqrt R)) ^ 2 := by
    rcases (sqNorm_nonneg a).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have hr : 0 < Real.sqrt (sqNorm a) := Real.sqrt_pos.mpr h0
      have hrs : Real.sqrt (sqNorm a) ^ 2 = sqNorm a := Real.sq_sqrt h0.le
      obtain ⟨r, hrd⟩ : ∃ r, r = Real.sqrt (sqNorm a) := ⟨_, rfl⟩
      rw [← hrd] at hr hrs
      have hv : sqNorm (r⁻¹ • a) = 1 := by
        rw [sqNorm_smul, ← hrs, inv_pow, inv_mul_cancel₀ (by positivity)]
      have ht : Tame (fun y : Vec k => ∑ i, (r⁻¹ • a) i * (y i - mean f i)) :=
        Tame.sum _ fun i => (tame_shift _ i).const_mul _
      have h5 := test_bound (μ := densityLaw f) hγ0 hγ1 h (law_integrable hf ht) (linear_old hf _)
        (M := C * (2 * l) * Real.sqrt R) (by have := Real.sqrt_pos.mpr hR1; positivity)
        (law_integrable hf (ht.rpow (by rw [← hld]; positivity)))
        (by rw [law_integral hf, ← hld]; exact m1 _ hv)
      rw [linear_new hf h, ← ha] at h5
      have h6 : (∑ i, (r⁻¹ • a) i * a i) = r := by
        have : (∑ i, (r⁻¹ • a) i * a i) = r⁻¹ * sqNorm a := by
          rw [sqNorm, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul]; ring
        rw [this, ← hrs]
        field_simp
      rw [h6, abs_of_pos hr] at h5
      rw [← hrs]
      exact pow_le_pow_left₀ hr.le h5 2
  have hmean' : sqNorm a ≤ 144 * C ^ 2 * R * (γ * l) ^ 2 := by
    refine hmean.trans (le_of_eq ?_)
    have : Real.sqrt R ^ 2 = R := Real.sq_sqrt hR0
    calc _ = 144 * C ^ 2 * Real.sqrt R ^ 2 * (γ * l) ^ 2 := by ring
      _ = _ := by rw [this]
  have hgl : (γ * l) ^ 2 ≤ defect γ ^ 2 := by
    rw [hdef]
    refine pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left ?_ hγ0) 2
    nlinarith
  -- the second moments about the old mean
  obtain ⟨D, hD⟩ : ∃ D, D = oldSecond f ν - cov f := ⟨_, rfl⟩
  have hsecond : frobSq D ≤ (6 * γ * (C * (2 * l) ^ 2 * R)) ^ 2 := by
    rcases (frobSq_nonneg D).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    · have hr : 0 < Real.sqrt (frobSq D) := Real.sqrt_pos.mpr h0
      have hrs : Real.sqrt (frobSq D) ^ 2 = frobSq D := Real.sq_sqrt h0.le
      obtain ⟨r, hrd⟩ : ∃ r, r = Real.sqrt (frobSq D) := ⟨_, rfl⟩
      rw [← hrd] at hr hrs
      have hsymm : (r⁻¹ • D).IsSymm := by
        ext i j
        simp only [Matrix.transpose_apply, Matrix.smul_apply, hD, Matrix.sub_apply, oldSecond, cov,
          Matrix.of_apply]
        have e1 (y : Vec k) : (y j - mean f j) * (y i - mean f i) =
          (y i - mean f i) * (y j - mean f j) := mul_comm _ _
        simp only [e1]
      have hv : frobSq (r⁻¹ • D) = 1 := by
        have : frobSq (r⁻¹ • D) = r⁻¹ ^ 2 * frobSq D := by
          simp only [frobSq, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul, mul_pow]
        rw [this, ← hrs, inv_pow, inv_mul_cancel₀ (by positivity)]
      obtain ⟨c, hc⟩ : ∃ c, c = ∫ z, quad (r⁻¹ • D) (z - mean f) * f z := ⟨_, rfl⟩
      have hm := m2 _ hsymm hv
      rw [← hc] at hm
      have ht : Tame (fun y : Vec k => quad (r⁻¹ • D) (y - mean f) - c) :=
        (tame_quad _ _).sub (Tame.const _)
      have hz : (∫ y, (quad (r⁻¹ • D) (y - mean f) - c) ∂densityLaw f) = 0 := by
        rw [integral_sub (law_integrable hf (tame_quad _ _)) (integrable_const _), integral_const,
          probReal_univ, one_smul, law_integral hf, ← hc, sub_self]
      have h5 := test_bound (μ := densityLaw f) hγ0 hγ1 h (law_integrable hf ht) hz
        (M := C * (2 * l) ^ 2 * R) (by positivity)
        (law_integrable hf (ht.rpow (by rw [← hld]; positivity)))
        (by rw [law_integral hf, ← hld]; exact hm)
      have hold : c = ∑ i, ∑ j, (r⁻¹ • D) i j * cov f i j := by
        rw [hc, ← law_integral hf, quad_integral _ _ fun i j => law_integrable hf (tame_pair _ i j)]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [law_integral hf]; rfl
      have hnew : (∫ y, quad (r⁻¹ • D) (y - mean f) ∂ν) =
          ∑ i, ∑ j, (r⁻¹ • D) i j * oldSecond f ν i j :=
        quad_integral _ _ fun i j => new_integrable hf h (tame_pair _ i j)
      have h6 : (∫ y, (quad (r⁻¹ • D) (y - mean f) - c) ∂ν) = r := by
        rw [integral_sub (new_integrable hf h (tame_quad _ _)) (integrable_const _), integral_const,
          probReal_univ, one_smul, hnew, hold]
        simp only [← Finset.sum_sub_distrib, ← mul_sub]
        have : (∑ i, ∑ j, (r⁻¹ • D) i j * (oldSecond f ν i j - cov f i j)) = r⁻¹ * frobSq D := by
          simp only [frobSq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [Matrix.smul_apply, smul_eq_mul, hD, Matrix.sub_apply]; ring
        rw [this, ← hrs]
        field_simp
      rw [h6, abs_of_pos hr] at h5
      rw [← hrs]
      exact pow_le_pow_left₀ hr.le h5 2
  have hsecond' : frobSq D ≤ 576 * C ^ 2 * R ^ 2 * defect γ ^ 2 := by
    refine hsecond.trans (le_of_eq ?_)
    rw [hdef]; ring
  have hcov : lawCov ν - cov f = D - Matrix.of fun i j => a i * a j := by
    ext i j
    rw [Matrix.sub_apply, lawCov_eq hf h, hD, ha]
    simp only [Matrix.sub_apply, Matrix.of_apply]
    ring
  have hrank : frobSq (Matrix.of fun i j => a i * a j) = sqNorm a ^ 2 := by
    simp only [frobSq, sqNorm, Matrix.of_apply, mul_pow]
    rw [sq, Finset.sum_mul_sum]
  have hd0 : 0 ≤ defect γ ^ 2 := sq_nonneg _
  refine ⟨?_, ?_⟩
  · rw [← ha]
    calc sqNorm a ≤ 144 * C ^ 2 * R * defect γ ^ 2 :=
          hmean'.trans (mul_le_mul_of_nonneg_left hgl (by positivity))
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hR0) hd0
          have : 0 ≤ 1152 * C ^ 2 + 2 * (144 * C ^ 2) ^ 2 := by positivity
          linarith
  · have h7 : sqNorm a ^ 2 ≤ (144 * C ^ 2) ^ 2 * R ^ 2 * defect γ ^ 2 := by
      have h8 : ((γ * l) ^ 2) ^ 2 ≤ defect γ ^ 2 := by
        rw [hdef]
        have h9 : (γ * l) ^ 2 ≤ γ * l ^ 2 := by
          have : γ ^ 2 ≤ γ := by nlinarith
          calc (γ * l) ^ 2 = γ ^ 2 * l ^ 2 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_right this (sq_nonneg _)
        exact pow_le_pow_left₀ (sq_nonneg _) h9 2
      calc sqNorm a ^ 2 ≤ (144 * C ^ 2 * R * (γ * l) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (sqNorm_nonneg _) hmean' 2
        _ = (144 * C ^ 2) ^ 2 * R ^ 2 * ((γ * l) ^ 2) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h8 (by positivity)
    rw [hcov]
    calc _ ≤ 2 * frobSq D + 2 * sqNorm a ^ 2 := by rw [← hrank]; exact frobSq_sub_le _ _
      _ ≤ 2 * (576 * C ^ 2 * R ^ 2 * defect γ ^ 2) +
          2 * ((144 * C ^ 2) ^ 2 * R ^ 2 * defect γ ^ 2) := by linarith
      _ = (1152 * C ^ 2 + 2 * (144 * C ^ 2) ^ 2) * R ^ 2 * defect γ ^ 2 := by ring
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hd0
          have : 0 ≤ 144 * C ^ 2 := by positivity
          linarith

/-- The crude bound for the mean, for every `γ`. -/
theorem perturbed_mean_crude {k : ℕ} {f : Vec k → ℝ} {R γ : ℝ} {ν : Measure (Vec k)}
    (hf : FiberDensity f) (hR0 : 0 ≤ R) (hR : ∀ v, quad (cov f) v ≤ R * sqNorm v)
    (hν : IsProbabilityMeasure ν) (h : ν ≤ ENNReal.ofReal (Real.exp γ) • densityLaw f) :
    sqNorm (lawMean ν - mean f) ≤ Real.exp γ * R := by
  obtain ⟨a, ha⟩ : ∃ a, a = lawMean ν - mean f := ⟨_, rfl⟩
  rw [← ha]
  have hE := Real.exp_pos γ
  rcases (sqNorm_nonneg a).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  obtain ⟨L, hL⟩ : ∃ L : Vec k → ℝ, L = fun y => ∑ i, a i * (y i - mean f i) := ⟨_, rfl⟩
  have ht : Tame L := by rw [hL]; exact Tame.sum _ fun i => (tame_shift _ i).const_mul _
  have h1 : (∫ y, L y * 1 ∂ν) = sqNorm a := by
    simp only [mul_one]
    rw [hL, linear_new hf h, ← ha, sqNorm]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : (∫ y, L y ^ 2 ∂densityLaw f) = quad (cov f) a := by
    have he (y : Vec k) : L y ^ 2 =
        ∑ i, ∑ j, a i * a j * ((y i - mean f i) * (y j - mean f j)) := by
      rw [hL]
      simp only [sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    simp only [he]
    rw [sum_integral (fun i j => a i * a j) (fun i j y => (y i - mean f i) * (y j - mean f j))
      fun i j => law_integrable hf (tame_pair (mean f) i j), quad]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [law_integral hf]
    have : (∫ y, (y i - mean f i) * (y j - mean f j) * f y) = cov f i j := rfl
    rw [this]; ring
  have h3 : (∫ y, L y ^ 2 ∂ν) ≤ Real.exp γ * (R * sqNorm a) := by
    calc (∫ y, L y ^ 2 ∂ν) ≤ ∫ y, L y ^ 2 ∂(ENNReal.ofReal (Real.exp γ) • densityLaw f) :=
          integral_mono_measure h (Eventually.of_forall fun y => sq_nonneg _)
            ((law_integrable hf ht.sq).smul_measure ENNReal.ofReal_ne_top)
      _ = Real.exp γ * quad (cov f) a := by
          rw [integral_smul_measure, h2, ENNReal.toReal_ofReal hE.le, smul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hR a) hE.le
  have h0' : 0 ≤ Real.exp γ * (R * sqNorm a) := by positivity
  have h4 := integral_mul_le_of_sq (μ := ν) (f := L) (g := fun _ => 1)
    (new_integrable hf h ht.sq) (integrable_const _)
    (by simpa only [mul_one] using new_integrable hf h ht)
    (Real.sqrt_nonneg (Real.exp γ * (R * sqNorm a))) zero_le_one
    (by rw [Real.sq_sqrt h0']; exact h3) (by simp)
  rw [h1, mul_one] at h4
  have h5 : sqNorm a ^ 2 ≤ Real.exp γ * (R * sqNorm a) := by
    rw [← Real.sq_sqrt h0']
    exact pow_le_pow_left₀ h0.le h4 2
  have h6 : sqNorm a * sqNorm a ≤ Real.exp γ * R * sqNorm a := by linarith [sq (sqNorm a)]
  exact le_of_mul_le_mul_right h6 h0

end CubeMarginal
