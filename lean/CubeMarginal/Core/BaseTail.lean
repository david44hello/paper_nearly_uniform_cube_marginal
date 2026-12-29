-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Core.BaseDefs
public import CubeMarginal.Core.BaseFirst
public import CubeMarginal.Core.FiberMarginal

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CubeMarginal

private lemma baseTail_cube (d : ℕ) : cube d = CubeLocal.cube d := by
  ext x
  simp only [CubeLocal.cube, cube, mem_Icc, mem_setOf_eq, Pi.le_def, abs_le]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩,
    fun ⟨h₁, h₂⟩ i => ⟨h₁ i, h₂ i⟩⟩

private lemma baseTail_prob (d : ℕ) : IsProbabilityMeasure (cubeProb d) := by
  have he : CubeLocal.Face.μ d = cubeProb d := by
    rw [CubeLocal.Face.μ_eq, cubeProb, ← ENNReal.inv_pow, baseTail_cube]
  rw [← he]
  infer_instance

private lemma baseTail_convex (d : ℕ) : Convex ℝ (cube d) := by
  rw [baseTail_cube]
  exact (CubeLocal.cube_body d).convex

private lemma baseTail_interior (d : ℕ) : interior (cube d) = openCube d := by
  rw [baseTail_cube, CubeLocal.cube, ← pi_univ_Icc,
    interior_pi_set (@Set.finite_univ (Fin d) _)]
  ext x
  simp only [mem_univ_pi, interior_Icc, mem_Ioo, openCube, mem_setOf_eq, abs_lt]

private lemma baseTail_open (d : ℕ) : IsOpen (openCube d) := by
  rw [← baseTail_interior]
  exact isOpen_interior

private lemma baseTail_ae (d : ℕ) : ∀ᵐ x ∂cubeProb d, x ∈ openCube d := by
  have he := interior_ae_eq_of_null_frontier ((baseTail_convex d).addHaar_frontier volume)
  rw [baseTail_interior] at he
  rw [cubeProb, ← Measure.restrict_congr_set he]
  exact (ae_restrict_mem (baseTail_open d).measurableSet).filter_mono
    (Measure.ae_smul_measure_le _)

private lemma baseTail_integrable {d : ℕ} {f : Vec d → ℝ}
    (hc : ContinuousOn f (openCube d)) (hB : BoundedOnCube f) :
    Integrable f (cubeProb d) := by
  letI : IsProbabilityMeasure (cubeProb d) := baseTail_prob d
  obtain ⟨B, hB⟩ := hB
  refine Integrable.of_bound ?_ B ?_
  · rw [← Measure.restrict_eq_self_of_ae_mem (baseTail_ae d)]
    exact hc.aestronglyMeasurable (baseTail_open d).measurableSet
  · filter_upwards [baseTail_ae d] with x hx
    rw [Real.norm_eq_abs]
    exact hB x hx

private lemma baseTail_level_measurable {d : ℕ} {f : Vec d → ℝ}
    (hf : ConcaveOn ℝ (openCube d) f) (t : ℝ) :
    MeasurableSet {x | x ∈ openCube d ∧ t < f x} := by
  have ho := baseTail_open d
  change MeasurableSet (openCube d ∩ f ⁻¹' Ioi t)
  exact ((hf.continuousOn ho).isOpen_inter_preimage ho isOpen_Ioi).measurableSet

-- Prékopa–Leindler at the midpoint, applied to three indicators.
open scoped ENNReal in
private lemma baseTail_volume_mid {d : ℕ} {A B D : Set (Vec d)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hD : MeasurableSet D)
    (hmid : ∀ x ∈ A, ∀ y ∈ B, (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ D) :
    volume A * volume B ≤ volume D ^ 2 := by
  have hp : (0 : ℝ) < 1 / 2 := by norm_num
  have hh : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have h := PDE.PrekopaLeindlerProof.ennreal_vec d (l := 1 / 2)
    hp (by norm_num) (measurable_one.indicator hA)
    (measurable_one.indicator hB) (measurable_one.indicator hD) (by
      intro x y
      rw [hh]
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ B
        · rw [indicator_of_mem hx, indicator_of_mem hy,
            indicator_of_mem (hmid x hx y hy)]
          simp only [Pi.one_apply, ENNReal.one_rpow, one_mul, le_refl]
        · rw [indicator_of_notMem hy, ENNReal.zero_rpow_of_pos hp, mul_zero]
          exact bot_le
      · rw [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos hp, zero_mul]
        exact bot_le)
  rw [hh, lintegral_indicator_one hA, lintegral_indicator_one hB,
    lintegral_indicator_one hD] at h
  have hs (z : ℝ≥0∞) : (z ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = z := by
    rw [← ENNReal.rpow_mul_natCast,
      show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  have h' := pow_le_pow_left' h 2
  rwa [mul_pow, hs, hs] at h'

open scoped ENNReal in
private lemma baseTail_prob_mid {d : ℕ} {A B D : Set (Vec d)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (hD : MeasurableSet D)
    (ha : A ⊆ cube d) (hb : B ⊆ cube d) (hd : D ⊆ cube d)
    (hmid : ∀ x ∈ A, ∀ y ∈ B, (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ D) :
    (cubeProb d).real A * (cubeProb d).real B ≤ (cubeProb d).real D ^ 2 := by
  letI : IsProbabilityMeasure (cubeProb d) := baseTail_prob d
  have he (S : Set (Vec d)) (hS : MeasurableSet S) (hs : S ⊆ cube d) :
      cubeProb d S = ((2 : ℝ≥0∞) ^ d)⁻¹ * volume S := by
    rw [cubeProb, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hS,
      inter_eq_self_of_subset_left hs]
  have hm : cubeProb d A * cubeProb d B ≤ cubeProb d D ^ 2 := by
    rw [he A hA ha, he B hB hb, he D hD hd, mul_pow,
      mul_mul_mul_comm, ← pow_two]
    exact mul_le_mul' le_rfl (baseTail_volume_mid hA hB hD hmid)
  have hr := ENNReal.toReal_mono (ENNReal.pow_ne_top (measure_ne_top (cubeProb d) D)) hm
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_pow] using hr

private lemma baseTail_markov {d : ℕ} {f : Vec d → ℝ} {b : ℝ}
    (hi : Integrable f (cubeProb d)) (hb : 0 < b)
    (hm : (∫ x, |f x| ∂cubeProb d) ≤ b)
    {A : Set (Vec d)} (hA : MeasurableSet A)
    (hlarge : ∀ x ∈ openCube d, x ∈ A → 8 * b ≤ |f x|) :
    (cubeProb d).real A ≤ 1 / 8 := by
  letI : IsProbabilityMeasure (cubeProb d) := baseTail_prob d
  have hc : (∫ x, A.indicator (fun _ => 8 * b) x ∂cubeProb d) ≤
      ∫ x, |f x| ∂cubeProb d := by
    refine integral_mono_ae ((integrable_const (8 * b)).indicator hA) hi.abs ?_
    filter_upwards [baseTail_ae d] with x hx
    change A.indicator (fun _ => 8 * b) x ≤ |f x|
    by_cases hx' : x ∈ A
    · rw [indicator_of_mem hx']
      exact hlarge x hx hx'
    · rw [indicator_of_notMem hx']
      exact abs_nonneg _
  rw [integral_indicator_const _ hA, smul_eq_mul] at hc
  refine le_of_mul_le_mul_right ?_ hb
  linarith only [hc, hm]

-- A decreasing log-concave sequence inherits its first ratio bound.
private lemma baseTail_geometric (s : ℕ → ℝ)
    (hs : ∀ n, 0 ≤ s n) (h₀ : s 0 ≤ 1) (h₁ : s 1 ≤ s 0 / 6)
    (hmono : ∀ n, s (n + 1) ≤ s n)
    (hmid : ∀ n, s n * s (n + 2) ≤ s (n + 1) ^ 2)
    (n : ℕ) : s n ≤ (1 / 6 : ℝ) ^ n := by
  have hratio (m : ℕ) : s (m + 1) ≤ s m / 6 := by
    induction m with
    | zero => exact h₁
    | succ m ih =>
      change s (m + 2) ≤ s (m + 1) / 6
      rcases (hs m).eq_or_lt with hz | hp
      · have h' : s (m + 2) ≤ s (m + 1) := hmono (m + 1)
        linarith only [hz, ih, h', hs (m + 1)]
      · refine le_of_mul_le_mul_left ?_ hp
        linarith only [hmid m, mul_le_mul_of_nonneg_left ih (hs (m + 1))]
  induction n with
  | zero => simpa only [pow_zero] using h₀
  | succ n ih =>
    refine (hratio n).trans ?_
    rw [pow_succ]
    linarith only [ih]

private lemma baseTail_decay {d : ℕ} {f : Vec d → ℝ} {b : ℝ}
    (hf : ConcaveOn ℝ (openCube d) f) (hi : Integrable f (cubeProb d))
    (hb : 0 < b) (hm : (∫ x, |f x| ∂cubeProb d) ≤ b) (n : ℕ) :
    (cubeProb d).real {x | x ∈ openCube d ∧
      (n : ℝ) * (16 * b) - 8 * b < f x} ≤ (1 / 6 : ℝ) ^ n := by
  letI : IsProbabilityMeasure (cubeProb d) := baseTail_prob d
  let t : ℕ → ℝ := fun m => (m : ℝ) * (16 * b) - 8 * b
  let A : ℕ → Set (Vec d) := fun m => {x | x ∈ openCube d ∧ t m < f x}
  let s : ℕ → ℝ := fun m => (cubeProb d).real (A m)
  have hA (m : ℕ) : MeasurableSet (A m) := baseTail_level_measurable hf (t m)
  have hsub (m : ℕ) : A m ⊆ cube d := fun _ hx i => (hx.1 i).le
  have hlo : 7 / 8 ≤ s 0 := by
    have h : (cubeProb d).real (A 0)ᶜ ≤ 1 / 8 := by
      refine baseTail_markov hi hb hm (hA 0).compl ?_
      intro x hx hnot
      change x ∉ A 0 at hnot
      have hfx : f x ≤ t 0 := le_of_not_gt fun h => hnot ⟨hx, h⟩
      simp only [t, Nat.cast_zero, zero_mul, zero_sub] at hfx
      linarith only [hfx, neg_le_abs (f x)]
    rw [probReal_compl_eq_one_sub (hA 0)] at h
    change 7 / 8 ≤ (cubeProb d).real (A 0)
    linarith only [h]
  have hhi : s 1 ≤ 1 / 8 := by
    refine baseTail_markov hi hb hm (hA 1) ?_
    intro x _ hx
    have hfx : t 1 < f x := hx.2
    simp only [t, Nat.cast_one, one_mul] at hfx
    linarith only [hfx, le_abs_self (f x)]
  have hmono (m : ℕ) : s (m + 1) ≤ s m := by
    have ht : t m ≤ t (m + 1) := by
      simp only [t, Nat.cast_add, Nat.cast_one]
      linarith only [hb]
    have hsubset : A (m + 1) ⊆ A m := fun _ hx => ⟨hx.1, ht.trans_lt hx.2⟩
    exact measureReal_mono hsubset (measure_ne_top (cubeProb d) _)
  have hmid (m : ℕ) : s m * s (m + 2) ≤ s (m + 1) ^ 2 := by
    refine baseTail_prob_mid (hA m) (hA (m + 2)) (hA (m + 1))
      (hsub m) (hsub (m + 2)) (hsub (m + 1)) ?_
    intro x hx y hy
    have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have he : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    refine ⟨hf.1 hx.1 hy.1 hp hp he, ?_⟩
    have hc := hf.2 hx.1 hy.1 hp hp he
    simp only [smul_eq_mul] at hc
    have htx : t m < f x := hx.2
    have hty : t (m + 2) < f y := hy.2
    have ht : t (m + 1) = 1 / 2 * t m + 1 / 2 * t (m + 2) := by
      simp only [t, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring
    change t (m + 1) < f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)
    rw [ht]
    linarith only [htx, hty, hc]
  have hs (m : ℕ) : 0 ≤ s m := measureReal_nonneg
  have hs₀ : s 0 ≤ 1 := measureReal_le_one
  have hs₁ : s 1 ≤ s 0 / 6 := by linarith only [hlo, hhi]
  exact baseTail_geometric s hs hs₀ hs₁ hmono hmid n

-- Each successive truncation costs at most 3 · (1/2)^n in expectation.
private lemma baseTail_truncated {d : ℕ} {g : Vec d → ℝ}
    (hi : Integrable g (cubeProb d)) (hg : ∀ x, 0 ≤ g x)
    (A : ℕ → Set (Vec d)) (hm : ∀ n, MeasurableSet (A n))
    (hp : ∀ n, (cubeProb d).real (A n) ≤ (1 / 6 : ℝ) ^ n)
    (hcap : ∀ n x, x ∈ openCube d → x ∉ A n → g x ≤ (3 : ℝ) ^ n)
    (n : ℕ) :
    (∫ x, min (g x) (3 ^ n) ∂cubeProb d) ≤ 7 - 6 * (1 / 2 : ℝ) ^ n := by
  letI : IsProbabilityMeasure (cubeProb d) := baseTail_prob d
  have hmin (m : ℕ) :
      Integrable (fun x => min (g x) (3 ^ m)) (cubeProb d) :=
    hi.inf (integrable_const ((3 : ℝ) ^ m))
  induction n with
  | zero =>
    calc
      _ ≤ ∫ _ : Vec d, (1 : ℝ) ∂cubeProb d := by
        refine integral_mono (hmin 0) (integrable_const (1 : ℝ)) ?_
        intro x
        change min (g x) ((3 : ℝ) ^ (0 : ℕ)) ≤ 1
        rw [pow_zero]
        exact min_le_right _ _
      _ = _ := by
        rw [integral_const, probReal_univ, one_smul]
        norm_num
  | succ n ih =>
    have ht : Integrable ((A n).indicator (fun _ => (3 : ℝ) ^ (n + 1)))
        (cubeProb d) :=
      (integrable_const _).indicator (hm n)
    have hstep :
        (∫ x, min (g x) (3 ^ (n + 1)) ∂cubeProb d) ≤
        ∫ x, min (g x) (3 ^ n) +
          (A n).indicator (fun _ => (3 : ℝ) ^ (n + 1)) x ∂cubeProb d := by
      refine integral_mono_ae (hmin (n + 1)) ((hmin n).add ht) ?_
      filter_upwards [baseTail_ae d] with x hx
      change min (g x) (3 ^ (n + 1)) ≤ min (g x) (3 ^ n) +
        (A n).indicator (fun _ => (3 : ℝ) ^ (n + 1)) x
      by_cases hx' : x ∈ A n
      · rw [indicator_of_mem hx']
        exact (min_le_right _ _).trans
          (le_add_of_nonneg_left (le_min (hg x) (by positivity)))
      · rw [indicator_of_notMem hx', add_zero, min_eq_left (hcap n x hx hx')]
        exact min_le_left _ _
    rw [integral_add (hmin n) ht, integral_indicator_const _ (hm n),
      smul_eq_mul] at hstep
    have hq : (cubeProb d).real (A n) * 3 ^ (n + 1) ≤
        (1 / 2 : ℝ) ^ n * 3 := by
      calc
        _ ≤ (1 / 6 : ℝ) ^ n * 3 ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (hp n) (by positivity)
        _ = _ := by
          rw [pow_succ, ← mul_assoc, ← mul_pow]
          norm_num
    refine (hstep.trans (add_le_add ih hq)).trans ?_
    rw [pow_succ (1 / 2 : ℝ) n]
    exact le_of_eq (by ring)

private lemma baseTail_exp_level {b x : ℝ} (hb : 0 < b) (n : ℕ)
    (hx : x ≤ (n : ℝ) * (16 * b)) :
    Real.exp (max x 0 / (16 * b)) ≤ (3 : ℝ) ^ n := by
  have h : max x 0 / (16 * b) ≤ (n : ℝ) := by
    rw [div_le_iff₀ (by positivity : 0 < 16 * b)]
    exact max_le hx (by positivity)
  calc
    _ ≤ Real.exp ((n : ℝ) * 1) := by
      rw [mul_one]
      exact Real.exp_le_exp.mpr h
    _ = Real.exp 1 ^ n := by rw [← Real.exp_nat_mul]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le n

-- A single scaled exponential moment will control both requested estimates.
private lemma baseTail_scaled {d : ℕ} {f : Vec d → ℝ} {b : ℝ}
    (hf : ConcaveOn ℝ (openCube d) f) (hB : BoundedOnCube f)
    (hi : Integrable f (cubeProb d)) (hb : 0 < b)
    (hm : (∫ x, |f x| ∂cubeProb d) ≤ b) :
    Integrable (fun x => Real.exp (max (f x) 0 / (16 * b))) (cubeProb d) ∧
    (∫ x, Real.exp (max (f x) 0 / (16 * b)) ∂cubeProb d) ≤ 7 := by
  let g : Vec d → ℝ := fun x => Real.exp (max (f x) 0 / (16 * b))
  let A : ℕ → Set (Vec d) := fun n =>
    {x | x ∈ openCube d ∧ (n : ℝ) * (16 * b) - 8 * b < f x}
  have hA (n : ℕ) : MeasurableSet (A n) :=
    baseTail_level_measurable hf ((n : ℝ) * (16 * b) - 8 * b)
  have hp (n : ℕ) : (cubeProb d).real (A n) ≤ (1 / 6 : ℝ) ^ n :=
    baseTail_decay hf hi hb hm n
  have hg (x : Vec d) : 0 ≤ g x := (Real.exp_pos _).le
  have hcap (n : ℕ) (x : Vec d) (hx : x ∈ openCube d) (hn : x ∉ A n) :
      g x ≤ (3 : ℝ) ^ n := by
    have hx' : f x ≤ (n : ℝ) * (16 * b) - 8 * b :=
      le_of_not_gt fun h => hn ⟨hx, h⟩
    exact baseTail_exp_level hb n (hx'.trans (sub_le_self _ (by positivity)))
  obtain ⟨B, hB⟩ := hB
  obtain ⟨N, hN⟩ := exists_nat_gt (B / (16 * b))
  have hBN : B ≤ (N : ℝ) * (16 * b) :=
    (div_le_iff₀ (by positivity : 0 < 16 * b)).mp hN.le
  have hfull (x : Vec d) (hx : x ∈ openCube d) : g x ≤ (3 : ℝ) ^ N :=
    baseTail_exp_level hb N (((le_abs_self _).trans (hB x hx)).trans hBN)
  have hc : ContinuousOn (fun x => max (f x) 0) (openCube d) :=
    (hf.continuousOn (baseTail_open d)).sup continuousOn_const
  have hgc : ContinuousOn g (openCube d) := (hc.div_const (16 * b)).rexp
  have hgi : Integrable g (cubeProb d) := by
    refine baseTail_integrable hgc ⟨(3 : ℝ) ^ N, ?_⟩
    intro x hx
    rw [abs_of_nonneg (hg x)]
    exact hfull x hx
  have he : (∫ x, g x ∂cubeProb d) =
      ∫ x, min (g x) (3 ^ N) ∂cubeProb d := by
    refine integral_congr_ae ?_
    filter_upwards [baseTail_ae d] with x hx
    exact (min_eq_left (hfull x hx)).symm
  have htr := baseTail_truncated hgi hg A hA hp hcap N
  refine ⟨hgi, ?_⟩
  change (∫ x, g x ∂cubeProb d) ≤ 7
  rw [he]
  exact htr.trans (sub_le_self _ (by positivity))

private lemma baseTail_scalar {a b x : ℝ} (hb : 0 < b)
    (ha : a * (32 * b) ≤ 1) (hx : 0 ≤ x) (j : ℕ) :
    x ^ j * Real.exp (a * x) ≤
      (j.factorial : ℝ) * (32 * b) ^ j * Real.exp (x / (16 * b)) := by
  have hd : 0 < 32 * b := by positivity
  have hj : (0 : ℝ) < (j.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos j
  have hp : x ^ j ≤
      (j.factorial : ℝ) * (32 * b) ^ j * Real.exp (x / (32 * b)) := by
    have h := (div_le_iff₀ hj).mp
      (Real.pow_div_factorial_le_exp (x := x / (32 * b)) (div_nonneg hx hd.le) j)
    rw [div_pow] at h
    have h' := (div_le_iff₀ (pow_pos hd j)).mp h
    exact h'.trans_eq (by ring)
  have hax : a * x ≤ x / (32 * b) := by
    rw [le_div_iff₀ hd]
    linarith only [mul_le_mul_of_nonneg_right ha hx]
  have hex : x / (32 * b) + a * x ≤ x / (16 * b) := by
    calc
      _ ≤ x / (32 * b) + x / (32 * b) := add_le_add le_rfl hax
      _ = x / (16 * b) := by field_simp <;> ring
  refine (mul_le_mul_of_nonneg_right hp (Real.exp_pos (a * x)).le).trans ?_
  rw [mul_assoc ((j.factorial : ℝ) * (32 * b) ^ j), ← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hex) (by positivity)

private lemma baseTail_zero {d : ℕ} {f : Vec d → ℝ}
    (hi : Integrable f (cubeProb d))
    (hz : (∫ x, |f x| ∂cubeProb d) = 0) (a : ℝ) (j : ℕ) :
    (∫ x, max (f x) 0 ^ j * Real.exp (a * max (f x) 0) ∂cubeProb d) =
      (0 : ℝ) ^ j := by
  letI : IsProbabilityMeasure (cubeProb d) := baseTail_prob d
  have he : (fun x => |f x|) =ᵐ[cubeProb d] 0 :=
    (integral_eq_zero_iff_of_nonneg (f := fun x => |f x|)
      (fun x => abs_nonneg (f x)) hi.abs).mp hz
  calc
    _ = ∫ _ : Vec d, (0 : ℝ) ^ j ∂cubeProb d := by
      refine integral_congr_ae ?_
      filter_upwards [he] with x hx
      change |f x| = 0 at hx
      simp only [abs_eq_zero.mp hx, max_self, mul_zero, Real.exp_zero, mul_one]
    _ = _ := by rw [integral_const, probReal_univ, one_smul]

private lemma baseTail_moment {d : ℕ} {f : Vec d → ℝ} {a b : ℝ}
    (hf : ConcaveOn ℝ (openCube d) f) (hB : BoundedOnCube f)
    (hm : (∫ x, |f x| ∂cubeProb d) ≤ b)
    (ha : a * (32 * b) ≤ 1) (j : ℕ) :
    (∫ x, max (f x) 0 ^ j * Real.exp (a * max (f x) 0) ∂cubeProb d) ≤
      (j.factorial : ℝ) * (32 * b) ^ j * 7 := by
  have hi := baseTail_integrable (hf.continuousOn (baseTail_open d)) hB
  have hf₀ : 0 ≤ ∫ x, |f x| ∂cubeProb d :=
    integral_nonneg fun x => abs_nonneg (f x)
  rcases (hf₀.trans hm).eq_or_lt with he | hb
  · rw [← he] at hm ⊢
    rw [baseTail_zero hi (le_antisymm hm hf₀) a j, mul_zero]
    cases j with
    | zero => norm_num
    | succ j => simp
  · obtain ⟨hgi, hge⟩ := baseTail_scaled hf hB hi hb hm
    have hn : 0 ≤ᵐ[cubeProb d]
        (fun x => max (f x) 0 ^ j * Real.exp (a * max (f x) 0)) := by
      refine Filter.Eventually.of_forall fun x => ?_
      exact mul_nonneg (pow_nonneg (le_max_right (f x) 0) j) (Real.exp_pos _).le
    calc
      _ ≤ ∫ x, (j.factorial : ℝ) * (32 * b) ^ j *
          Real.exp (max (f x) 0 / (16 * b)) ∂cubeProb d := by
        refine integral_mono_of_nonneg hn
          (hgi.const_mul ((j.factorial : ℝ) * (32 * b) ^ j)) ?_
        refine Filter.Eventually.of_forall fun x => ?_
        exact baseTail_scalar hb ha (le_max_right (f x) 0) j
      _ ≤ _ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hge (by positivity)

private lemma baseTail_profile {d : ℕ} {u : Vec d → ℝ} {ε r : ℝ}
    (hu : EvenProfile u ε r) :
    ConcaveOn ℝ (openCube d) u ∧ BoundedOnCube u := by
  have hs : openCube d ⊆ cube d := fun _ hx i => (hx i).le
  have hb : cube d ⊆ box d r := fun _ hx i => (hx i).trans_lt hu.one_lt
  have hcv : Convex ℝ (openCube d) := by
    rw [← baseTail_interior]
    exact (baseTail_convex d).interior
  have ho : IsOpen (box d r) := by
    rw [box, setOf_forall]
    exact isOpen_iInter_of_finite fun i =>
      isOpen_lt (continuous_apply i).abs continuous_const
  have hc : ContinuousOn u (cube d) := (hu.concave.continuousOn ho).mono hb
  have hcompact : IsCompact (cube d) := by
    rw [baseTail_cube]
    exact (CubeLocal.cube_body d).compact
  obtain ⟨B, hB⟩ := hcompact.exists_bound_of_continuousOn hc
  refine ⟨hu.concave.subset (hs.trans hb) hcv, B, ?_⟩
  intro x hx
  simpa only [Real.norm_eq_abs] using hB x (hs hx)

/-- Upper tails of a concave function of mean zero on the cube, for `p ≥ 1`:
`‖f₊‖_p ≤ C p E|f|`. -/
theorem concave_upper_tail : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (f : Vec d → ℝ),
    ConcaveOn ℝ (openCube d) f → BoundedOnCube f → (∫ x, f x ∂cubeProb d) = 0 →
      ∀ n : ℕ, 1 ≤ n → (∫ x, max (f x) 0 ^ n ∂cubeProb d) ≤
        (C * n * ∫ x, |f x| ∂cubeProb d) ^ n := by
  refine ⟨224, by norm_num, ?_⟩
  intro d f hf hB _ n hn
  let b := ∫ x, |f x| ∂cubeProb d
  have hb : 0 ≤ b := integral_nonneg fun x => abs_nonneg (f x)
  have h := baseTail_moment (a := 0) (b := b) hf hB le_rfl (by simp) n
  simp only [zero_mul, Real.exp_zero, mul_one] at h
  have hfac : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by
    exact_mod_cast Nat.factorial_le_pow n
  have h₇ : (7 : ℝ) ≤ (7 : ℝ) ^ n :=
    le_self_pow₀ (by norm_num) (by omega)
  calc
    _ ≤ (n.factorial : ℝ) * (32 * b) ^ n * 7 := h
    _ ≤ (n : ℝ) ^ n * (32 * b) ^ n * 7 ^ n :=
      mul_le_mul (mul_le_mul_of_nonneg_right hfac (by positivity))
        h₇ (by norm_num) (by positivity)
    _ = (224 * (n : ℝ) * b) ^ n := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      ring

/-- Lemma 2.2, exponential moments. -/
theorem base_exp (a : ℝ) (ha : 0 ≤ a) (j : ℕ) : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ (d : ℕ) (u : Vec d → ℝ) (ε r : ℝ), EvenProfile u ε r → ε ≤ ε₀ →
      (∫ x, max (u x) 0 ^ j * Real.exp (a * max (u x) 0) ∂cubeProb d) ≤ C * deltaOf u ^ j := by
  obtain ⟨ε₁, A, hε₁, hA, hfirst⟩ := base_first
  have hj : (0 : ℝ) < (j.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos j
  refine ⟨min ε₁ (1 / (64 * a * A + 1)),
    (j.factorial : ℝ) * (32 * A) ^ j * 7,
    lt_min hε₁ (by positivity), by positivity, ?_⟩
  intro d u ε r hu hε
  obtain ⟨_, hδ, hm⟩ :=
    hfirst d u ε r hu (hε.trans (min_le_left _ _))
  obtain ⟨hc, hB⟩ := baseTail_profile hu
  have hε' : ε ≤ 1 / (64 * a * A + 1) :=
    hε.trans (min_le_right _ _)
  have he : ε * (64 * a * A + 1) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 64 * a * A + 1)).mp hε'
  have hs : a * (32 * (A * deltaOf u)) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_left hδ
      (show 0 ≤ 32 * a * A by positivity)
    linarith only [hmul, he, hu.nonneg]
  refine (baseTail_moment hc hB hm hs j).trans_eq ?_
  rw [← mul_assoc (32 : ℝ) A (deltaOf u), mul_pow (32 * A) (deltaOf u)]
  ring

end CubeMarginal
