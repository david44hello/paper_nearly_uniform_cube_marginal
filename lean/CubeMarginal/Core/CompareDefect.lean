-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Chord
public import CubeMarginal.Core.CompareDefs
public import CubeMarginal.Core.BaseFirst
public import CubeMarginal.Core.BaseTail
public import CubeMarginal.Core.BaseGap
public import CubeMarginal.Core.FiberMarginal
public import CubeMarginal.Core.FiberLaw
public import CubeMarginal.Core.FiberContinuity

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CubeMarginal

private lemma compareDefect_compact (d : ℕ) : IsCompact (cube d) := by
  have hc : cube d = Icc (fun _ : Fin d => (-1 : ℝ)) (fun _ => 1) := by
    ext x
    change (∀ i, |x i| ≤ 1) ↔ (∀ i, -1 ≤ x i) ∧ (∀ i, x i ≤ 1)
    simp only [abs_le, forall_and]
  rw [hc]
  exact isCompact_Icc

private lemma compareDefect_convex (d : ℕ) : Convex ℝ (openCube d) := by
  intro x hx y hy a b ha hb hab i
  change |a * x i + b * y i| < 1
  have hxi := abs_lt.mp (hx i)
  have hyi := abs_lt.mp (hy i)
  rcases ha.eq_or_lt with haz | hap
  · have hb1 : b = 1 := by linarith
    rw [← haz, hb1, zero_mul, one_mul, zero_add]
    exact hy i
  · apply abs_lt.mpr
    constructor
    · linarith only [hab, mul_lt_mul_of_pos_left hxi.1 hap,
        mul_le_mul_of_nonneg_left hyi.1.le hb]
    · linarith only [hab, mul_lt_mul_of_pos_left hxi.2 hap,
        mul_le_mul_of_nonneg_left hyi.2.le hb]

private lemma compareDefect_mid_cube (d : ℕ) :
    MapsTo mid (cube d ×ˢ cube d) (cube d) := by
  intro z hz i
  change |(1 / 2 : ℝ) * (z.1 i + z.2 i)| ≤ 1
  have hx := abs_le.mp (hz.1 i)
  have hy := abs_le.mp (hz.2 i)
  exact abs_le.mpr ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

private lemma compareDefect_ends {d : ℕ} {z : Vec d × Vec d}
    (hz : ∀ s ∈ Icc (-2 : ℝ) 2, z.1 + s • (z.2 - z.1) ∈ openCube d) :
    z.1 ∈ openCube d ∧ z.2 ∈ openCube d := by
  constructor
  · simpa using hz 0 (by constructor <;> norm_num)
  · have hy := hz 1 (by constructor <;> norm_num)
    rw [one_smul, add_comm, sub_add_cancel] at hy
    exact hy

private lemma compareDefect_integrable_compact {X : Type}
    [NormedAddCommGroup X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ]
    {K : Set X} {f : X → ℝ} (hK : IsCompact K)
    (ha : ∀ᵐ x ∂μ, x ∈ K) (hc : ContinuousOn f K) : Integrable f μ := by
  have hi : IntegrableOn f K μ := hc.integrableOn_compact hK
  have hr : μ.restrict K = μ := by
    calc
      μ.restrict K = μ.restrict univ := by
        apply Measure.restrict_congr_set
        filter_upwards [ha] with x hx
        exact iff_of_true hx (mem_univ x)
      _ = μ := Measure.restrict_univ
  unfold IntegrableOn at hi
  rwa [hr] at hi

private lemma compareDefect_profile {d k : ℕ} {p₀ C₀ r ε : ℝ}
    {p : Vec d × Vec k → ℝ} {π : Measure (Vec d × Vec d)}
    (hs : Setup p₀ C₀ p r ε π) [IsProbabilityMeasure (cubeProb d)] :
    EvenProfile (logRatio p) ε r := by
  refine ⟨hs.regular.one_lt, hs.nonneg, hs.regular.logRatio_concave,
    fun x _ => hs.regular.symmetries.1 x, ?_, hs.lower⟩
  let f : Vec d → ℝ := fun x => Real.log (relDensity p x)
  change (∫ x, f x - (∫ y, f y ∂cubeProb d) ∂cubeProb d) = 0
  by_cases hi : Integrable f (cubeProb d)
  · rw [integral_sub hi (integrable_const _)]
    simp
  · simp only [integral_undef hi, sub_zero]

private lemma compareDefect_gamma {d : ℕ} {u : Vec d → ℝ} {ε r : ℝ}
    (hu : EvenProfile u ε r) {z : Vec d × Vec d}
    (hz : ∀ s ∈ Icc (-2 : ℝ) 2, z.1 + s • (z.2 - z.1) ∈ openCube d) :
    0 ≤ u (mid z) - (u z.1 + u z.2) / 2 ∧
    u (mid z) - (u z.1 + u z.2) / 2 ≤ 2 * (u z.1 + ε) := by
  have hsub : openCube d ⊆ box d r :=
    fun _ hx i => (hx i).trans hu.one_lt
  obtain ⟨hx', hy'⟩ := compareDefect_ends hz
  have hx := hsub hx'
  have hy := hsub hy'
  have hw := hsub (hz (-1) (by constructor <;> norm_num))
  have heq : (1 / 2 : ℝ) • z.1 + (1 / 2 : ℝ) • z.2 = mid z := by
    unfold mid
    rw [smul_add]
  have hm : mid z ∈ box d r := by
    rw [← heq]
    exact hu.concave.1 hx hy (by norm_num) (by norm_num) (by norm_num)
  have ha := hu.concave.2 hx hy (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  rw [heq] at ha
  have hb := hu.concave.2 hm hw (show (0 : ℝ) ≤ 2 / 3 by norm_num)
    (show (0 : ℝ) ≤ 1 / 3 by norm_num) (by norm_num)
  have heq' : (2 / 3 : ℝ) • mid z +
      (1 / 3 : ℝ) • (z.1 + (-1 : ℝ) • (z.2 - z.1)) = z.1 := by
    ext i
    simp only [mid, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [heq'] at hb
  simp only [smul_eq_mul] at ha hb
  constructor
  · linarith only [ha]
  · linarith only [hb, hu.lower _ hw, hu.lower _ hx, hu.lower _ hy]

private lemma compareDefect_gamma_integrable {d : ℕ} {u : Vec d → ℝ}
    {π : Measure (Vec d × Vec d)} [IsFiniteMeasure π]
    (hc : ContinuousOn u (cube d))
    (ha : ∀ᵐ z ∂π, z ∈ cube d ×ˢ cube d) :
    Integrable (fun z => u (mid z) - (u z.1 + u z.2) / 2) π := by
  apply compareDefect_integrable_compact
    ((compareDefect_compact d).prod (compareDefect_compact d)) ha
  have hm : Continuous (mid (d := d)) := by
    unfold mid
    fun_prop
  have h₁ : ContinuousOn (fun z : Vec d × Vec d => u z.1)
      (cube d ×ˢ cube d) :=
    hc.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have h₂ : ContinuousOn (fun z : Vec d × Vec d => u z.2)
      (cube d ×ˢ cube d) :=
    hc.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have h₃ := hc.comp hm.continuousOn (compareDefect_mid_cube d)
  exact h₃.sub ((h₁.add h₂).div_const 2)

private lemma compareDefect_transfer {d : ℕ}
    {π : Measure (Vec d × Vec d)} [IsFiniteMeasure π]
    {f : Vec d → ℝ} (hc : ContinuousOn f (cube d))
    (ha : ∀ᵐ z ∂π, z ∈ cube d ×ˢ cube d) :
    Integrable (fun z => f z.1) π ∧
      (∫ z, f z.1 ∂π) = ∫ x, f x ∂π.map Prod.fst := by
  have hx : ∀ᵐ z ∂π, z.1 ∈ cube d := by
    filter_upwards [ha] with z hz
    exact hz.1
  have hm : ∀ᵐ x ∂π.map Prod.fst, x ∈ cube d := by
    rw [ae_iff]
    change π.map Prod.fst (cube d)ᶜ = 0
    rw [Measure.map_apply measurable_fst (compareDefect_compact d).measurableSet.compl]
    exact ae_iff.mp hx
  have hi : Integrable f (π.map Prod.fst) :=
    compareDefect_integrable_compact (compareDefect_compact d) hm hc
  exact ⟨hi.comp_measurable measurable_fst,
    (integral_map measurable_fst.aemeasurable hi.aestronglyMeasurable).symm⟩

private lemma compareDefect_log {ε g X : ℝ}
    (he : 0 < ε) (he' : Real.exp 1 ≤ 1 / ε)
    (hL : 1 ≤ Real.log (2 / ε)) (hg : 0 < g)
    (heX : ε ≤ X) (hgX : g ≤ X) :
    Real.log (Real.exp 1 + 1 / g) ≤
      (4 * Real.log (2 / ε)) * (X / g) ^ (1 / 4 : ℝ) := by
  have hR : 1 ≤ X / g := (one_le_div hg).2 hgX
  have hRp : 0 < X / g := zero_lt_one.trans_le hR
  have h₁ : Real.exp 1 ≤ (1 / ε) * (X / g) :=
    he'.trans (le_mul_of_one_le_right (by positivity) hR)
  have h₂ : 1 / g ≤ (1 / ε) * (X / g) := by
    field_simp <;> linarith only [heX]
  have harg : Real.exp 1 + 1 / g ≤ (2 / ε) * (X / g) := by
    calc
      _ ≤ (1 / ε) * (X / g) + (1 / ε) * (X / g) := add_le_add h₁ h₂
      _ = _ := by ring
  have hroot : 1 ≤ (X / g) ^ (1 / 4 : ℝ) :=
    Real.one_le_rpow hR (by norm_num)
  have hlg := Real.log_le_sub_one_of_pos
    (Real.rpow_pos_of_pos hRp (1 / 4 : ℝ))
  rw [Real.log_rpow hRp] at hlg
  calc
    _ ≤ Real.log ((2 / ε) * (X / g)) := Real.log_le_log (by positivity) harg
    _ = Real.log (2 / ε) + Real.log (X / g) :=
      Real.log_mul (by positivity) hRp.ne'
    _ ≤ _ := by
      linarith only [hL, hlg,
        mul_nonneg (sub_nonneg.mpr hL) (sub_nonneg.mpr hroot)]

set_option maxHeartbeats 800000 in
private lemma compareDefect_power {ε g X j : ℝ}
    (he : 0 < ε) (he' : Real.exp 1 ≤ 1 / ε)
    (hL : 1 ≤ Real.log (2 / ε)) (hj : 2 ≤ j)
    (hg : 0 ≤ g) (heX : ε ≤ X) (hgX : g ≤ X) :
    defect g ^ j ≤ (4 : ℝ) ^ (2 * j) * Real.log (2 / ε) ^ (2 * j) *
      (X ^ (j - 1) * g) := by
  rcases hg.eq_or_lt with hzero | hgp
  · subst g
    simp [defect, Real.zero_rpow (show j ≠ 0 by linarith)]
  have hX : 0 < X := he.trans_le heX
  have hL₀ : 0 ≤ Real.log (2 / ε) := by linarith
  have hlog : 0 ≤ Real.log (Real.exp 1 + 1 / g) := by
    apply Real.log_nonneg
    linarith [Real.add_one_le_exp 1, show 0 ≤ 1 / g by positivity]
  have hR : 1 ≤ X / g := (one_le_div hgp).2 hgX
  have hrpow : ((X / g) ^ (1 / 4 : ℝ)) ^ (2 * j) ≤
      (X / g) ^ (j - 1) := by
    rw [← Real.rpow_mul (show 0 ≤ X / g by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hgj : g ^ j = g ^ (j - 1) * g := by
    calc
      _ = g ^ (j - 1 + 1) := by rw [sub_add_cancel]
      _ = _ := by rw [Real.rpow_add hgp, Real.rpow_one]
  have hcancel : g ^ j * (X / g) ^ (j - 1) = X ^ (j - 1) * g := by
    rw [hgj, Real.div_rpow hX.le hgp.le]
    have hpos := Real.rpow_pos_of_pos hgp (j - 1)
    field_simp <;> ring
  calc
    defect g ^ j = g ^ j * Real.log (Real.exp 1 + 1 / g) ^ (2 * j) := by
      rw [defect, Real.mul_rpow hgp.le (sq_nonneg _),
        Real.rpow_mul hlog, Real.rpow_two]
    _ ≤ g ^ j *
        ((4 * Real.log (2 / ε)) * (X / g) ^ (1 / 4 : ℝ)) ^ (2 * j) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow hlog
        (compareDefect_log he he' hL hgp heX hgX) (by linarith)
    _ = g ^ j * ((4 : ℝ) ^ (2 * j) * Real.log (2 / ε) ^ (2 * j) *
        ((X / g) ^ (1 / 4 : ℝ)) ^ (2 * j)) := by
      rw [Real.mul_rpow (show 0 ≤ 4 * Real.log (2 / ε) by positivity)
          (show 0 ≤ (X / g) ^ (1 / 4 : ℝ) by positivity),
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hL₀]
    _ ≤ g ^ j * ((4 : ℝ) ^ (2 * j) * Real.log (2 / ε) ^ (2 * j) *
        (X / g) ^ (j - 1)) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hrpow (by positivity)) (by positivity)
    _ = _ := by
      rw [← hcancel]
      ring

private lemma compareDefect_interpolate {ε u j : ℝ} {n : ℕ}
    (he : 0 < ε) (hu : ε < u) (hn : j - 1 ≤ (n : ℝ)) :
    u ^ (j - 1) ≤ ε ^ (j - 1) * (u ^ n / ε ^ n) := by
  have hup := he.trans hu
  have ht := Real.rpow_le_rpow_of_exponent_le
    (show 1 ≤ u / ε from (one_le_div he).2 hu.le) hn
  rw [Real.rpow_natCast, div_pow, Real.div_rpow hup.le he.le] at ht
  rw [mul_comm]
  exact (div_le_iff₀ (Real.rpow_pos_of_pos he _)).mp ht

set_option maxHeartbeats 800000 in
private lemma compareDefect_pointwise {ε u g h j : ℝ} {n : ℕ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (he' : Real.exp 1 ≤ 1 / ε)
    (hL : 1 ≤ Real.log (2 / ε)) (hj : 2 ≤ j) (hh : 0 ≤ h)
    (hn : j - 1 ≤ (n : ℝ)) (hg : 0 ≤ g) (hb : g ≤ 2 * (u + ε)) :
    Real.exp (h * (u + ε)) * defect g ^ j ≤
      (ε ^ (j - 1) * Real.log (2 / ε) ^ (2 * j)) *
        ((Real.exp (2 * h) * (4 : ℝ) ^ (2 * j) * (4 : ℝ) ^ (j - 1)) * g +
        ((4 : ℝ) ^ (2 * j) * (4 : ℝ) ^ (j - 1) * 4 / ε ^ n) *
          (max u 0 ^ (n + 1) * Real.exp (2 * h * max u 0))) := by
  have hL₀ : 0 ≤ Real.log (2 / ε) := by linarith
  have hmax : 0 ≤ max u 0 := le_max_right _ _
  have hd : 0 ≤ defect g ^ j :=
    Real.rpow_nonneg (mul_nonneg hg (sq_nonneg _)) _
  rw [mul_add (ε ^ (j - 1) * Real.log (2 / ε) ^ (2 * j))]
  rcases le_or_gt u ε with hs | hs
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have hgu : g ≤ 4 * ε := by linarith
    have hp := compareDefect_power he he' hL hj hg
      (show ε ≤ 4 * ε by linarith) hgu
    have hexp : Real.exp (h * (u + ε)) ≤ Real.exp (2 * h) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hh (show 0 ≤ 2 - (u + ε) by linarith)]
    refine (mul_le_mul hexp hp hd (Real.exp_pos _).le).trans_eq ?_
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) he.le]
    ring
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hu := he.trans hs
    have hgu : g ≤ 4 * u := by linarith
    have hp := compareDefect_power he he' hL hj hg
      (show ε ≤ 4 * u by linarith) hgu
    have huj := compareDefect_interpolate he hs hn
    have hp' : (4 * u) ^ (j - 1) * g ≤
        ((4 : ℝ) ^ (j - 1) * (ε ^ (j - 1) * (u ^ n / ε ^ n))) * (4 * u) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hu.le]
      exact mul_le_mul (mul_le_mul_of_nonneg_left huj (by positivity))
        hgu hg (by positivity)
    have hp'' := hp.trans (mul_le_mul_of_nonneg_left hp' (by positivity))
    have hexp : Real.exp (h * (u + ε)) ≤ Real.exp (2 * h * u) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_nonneg hh (sub_nonneg.mpr hs.le)]
    rw [max_eq_left hu.le]
    refine (mul_le_mul hexp hp'' hd (Real.exp_pos _).le).trans_eq ?_
    rw [pow_succ]
    field_simp <;> ring

set_option maxHeartbeats 800000 in
private lemma compareDefect_integral {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {F G T : Ω → ℝ} {S A B C ε D : ℝ} {n : ℕ}
    (hs : 0 ≤ S) (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (he : 0 < ε) (hd : 0 ≤ D) (hd' : D ≤ 2 * ε)
    (ig : Integrable G μ) (it : Integrable T μ)
    (hg : (∫ z, G z ∂μ) ≤ 2 * D)
    (ht : (∫ z, T z ∂μ) ≤ C * D ^ (n + 1))
    (hp : ∀ᵐ z ∂μ, F z ≤ S * (A * G z + (B / ε ^ n) * T z)) :
    (∫ z, F z ∂μ) ≤ (2 * A + B * C * 2 ^ n) * S * D := by
  by_cases hf : Integrable F μ
  · have hi : Integrable (fun z => S * (A * G z + (B / ε ^ n) * T z)) μ :=
      ((ig.const_mul A).add (it.const_mul (B / ε ^ n))).const_mul S
    have hpow : D ^ (n + 1) ≤ (2 * ε) ^ n * D := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd hd' n) hd
    have ht' := ht.trans (mul_le_mul_of_nonneg_left hpow hc)
    calc
      _ ≤ ∫ z, S * (A * G z + (B / ε ^ n) * T z) ∂μ :=
        integral_mono_ae hf hi hp
      _ = S * (A * (∫ z, G z ∂μ) + (B / ε ^ n) * (∫ z, T z ∂μ)) := by
        rw [integral_const_mul,
          integral_add (ig.const_mul A) (it.const_mul (B / ε ^ n)),
          integral_const_mul, integral_const_mul]
      _ ≤ S * (A * (2 * D) + (B / ε ^ n) * (C * ((2 * ε) ^ n * D))) := by
        exact mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hg ha)
            (mul_le_mul_of_nonneg_left ht' (by positivity))) hs
      _ = _ := by
        rw [mul_pow]
        field_simp <;> ring
  · rw [integral_undef hf]
    positivity

set_option maxHeartbeats 1200000 in
/-- Moments of the midpoint defect with the cost of the original chord, equation (5.3). -/
theorem defect_moment (p₀ C₀ h : ℝ) (j : ℝ) (hj : 2 ≤ j) (hh : 0 ≤ h) : ∃ ε₀ C : ℝ,
    0 < ε₀ ∧ 0 < C ∧ ∀ (d k : ℕ) (p : Vec d × Vec k → ℝ) (r ε : ℝ)
      (π : Measure (Vec d × Vec d)), Setup p₀ C₀ p r ε π → 0 < ε → ε ≤ ε₀ →
      (∫ z, Real.exp (h * (logRatio p z.1 + ε)) *
        defect (logRatio p (mid z) - (logRatio p z.1 + logRatio p z.2) / 2) ^ j ∂π) ≤
          C * ε ^ (j - 1) * Real.log (2 / ε) ^ (2 * j) * Delta p := by
  obtain ⟨n, hn⟩ := exists_nat_gt (j - 1)
  obtain ⟨e₁, C₁, he₁, hC₁, hfirst⟩ := base_first
  obtain ⟨e₂, C₂, he₂, hC₂, hexp⟩ :=
    base_exp (2 * h) (by positivity) (n + 1)
  let A : ℝ := Real.exp (2 * h) * (4 : ℝ) ^ (2 * j) * (4 : ℝ) ^ (j - 1)
  let B : ℝ := (4 : ℝ) ^ (2 * j) * (4 : ℝ) ^ (j - 1) * 4
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  refine ⟨min e₁ (min e₂ (min 1 (1 / Real.exp 1))),
    2 * A + B * C₂ * 2 ^ n, ?_, by positivity, ?_⟩
  · exact lt_min he₁ (lt_min he₂ (lt_min zero_lt_one (by positivity)))
  intro d k p r ε π hs he hsmall
  have hes₁ : ε ≤ e₁ := hsmall.trans (min_le_left _ _)
  have hes₂ : ε ≤ e₂ :=
    (hsmall.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hes₃ : ε ≤ min 1 (1 / Real.exp 1) :=
    (hsmall.trans (min_le_right _ _)).trans (min_le_right _ _)
  have heone : ε ≤ 1 := hes₃.trans (min_le_left _ _)
  have heexp : Real.exp 1 ≤ 1 / ε := by
    apply (le_div_iff₀ he).2
    rw [mul_comm]
    exact (le_div_iff₀ (Real.exp_pos 1)).1 (hes₃.trans (min_le_right _ _))
  have hL : 1 ≤ Real.log (2 / ε) := by
    have hl := Real.log_le_log (Real.exp_pos 1)
      (heexp.trans (div_le_div_of_nonneg_right
        (show (1 : ℝ) ≤ 2 by norm_num) he.le))
    rwa [Real.log_exp] at hl
  have hL₀ : 0 ≤ Real.log (2 / ε) := by linarith
  letI : IsProbabilityMeasure π := hs.chord.prob
  letI : IsProbabilityMeasure (cubeProb d) := by
    refine ⟨?_⟩
    rw [← hs.chord.fst, Measure.map_apply measurable_fst MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  let u : Vec d → ℝ := logRatio p
  let G : Vec d × Vec d → ℝ :=
    fun z => u (mid z) - (u z.1 + u z.2) / 2
  let T : Vec d → ℝ :=
    fun x => max (u x) 0 ^ (n + 1) * Real.exp (2 * h * max (u x) 0)
  have hu : EvenProfile u ε r := compareDefect_profile hs
  obtain ⟨hd, hd', _⟩ := hfirst d u ε r hu hes₁
  have hsub : cube d ⊆ box d r :=
    fun _ hx i => (hx i).trans_lt hu.one_lt
  have hopen : openCube d ⊆ cube d := fun _ hx i => (hx i).le
  have hc : ContinuousOn u (cube d) :=
    hs.regular.logRatio_continuous.mono hsub
  have hco : ConcaveOn ℝ (openCube d) u := by
    refine ⟨compareDefect_convex d, ?_⟩
    intro x hx y hy a b ha hb hab
    exact hu.concave.2 (hsub (hopen hx)) (hsub (hopen hy)) ha hb hab
  have hbounded : BoundedOnCube u := by
    obtain ⟨M, hM⟩ := (compareDefect_compact d).exists_bound_of_continuousOn hc
    refine ⟨M, fun x hx => ?_⟩
    simpa only [Real.norm_eq_abs] using hM x (hopen hx)
  have hπ : ∀ᵐ z ∂π, z ∈ cube d ×ˢ cube d := by
    filter_upwards [hs.chord.chord] with z hz
    obtain ⟨hx, hy⟩ := compareDefect_ends hz
    exact ⟨hopen hx, hopen hy⟩
  have ig : Integrable G π := compareDefect_gamma_integrable hc hπ
  have hg : (∫ z, G z ∂π) ≤ 2 * deltaOf u :=
    hs.chord.defect_le u hco hbounded
  have hT : ContinuousOn T (cube d) := by
    have hm : ContinuousOn (fun x => max (u x) 0) (cube d) :=
      hc.sup continuousOn_const
    exact (hm.pow (n + 1)).mul
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hm))
  obtain ⟨it, hit⟩ := compareDefect_transfer hT hπ
  have ht : (∫ z, T z.1 ∂π) ≤ C₂ * deltaOf u ^ (n + 1) := by
    rw [hit, hs.chord.fst]
    exact hexp d u ε r hu hes₂
  rw [mul_assoc (2 * A + B * C₂ * 2 ^ n) (ε ^ (j - 1))]
  refine compareDefect_integral (μ := π) (G := G) (T := fun z => T z.1)
    (S := ε ^ (j - 1) * Real.log (2 / ε) ^ (2 * j))
    (A := A) (B := B) (C := C₂) (D := deltaOf u) (n := n)
    (by positivity) hA.le hB.le hC₂.le he hd hd' ig it hg ht ?_
  filter_upwards [hs.chord.chord] with z hz
  obtain ⟨hg₀, hgb⟩ := compareDefect_gamma hu hz
  exact compareDefect_pointwise he heone heexp hL hj hh hn.le hg₀ hgb

end CubeMarginal
