-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.KernelDefs
public import CubeMarginal.Core.CubeTools
public import CubeMarginal.Core.HessTools

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CubeMarginal

/-! ### Bounded measurable functions -/

/-- Measurable, and bounded on the set `s`. -/
private def kernelPower_B {X : Type} [MeasurableSpace X] (s : Set X) (F : X → ℝ) : Prop :=
  Measurable F ∧ ∃ K : ℝ, ∀ x ∈ s, |F x| ≤ K

private lemma kernelPower_B.const {X : Type} [MeasurableSpace X] (s : Set X) (a : ℝ) :
    kernelPower_B s fun _ => a :=
  ⟨measurable_const, |a|, fun _ _ => le_rfl⟩

private lemma kernelPower_B.add {X : Type} [MeasurableSpace X] {s : Set X} {F G : X → ℝ}
    (hF : kernelPower_B s F) (hG : kernelPower_B s G) : kernelPower_B s fun x => F x + G x := by
  obtain ⟨hF, K, hK⟩ := hF
  obtain ⟨hG, J, hJ⟩ := hG
  refine ⟨hF.add hG, K + J, fun x hx => ?_⟩
  have h1 := abs_le.mp (hK x hx)
  have h2 := abs_le.mp (hJ x hx)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma kernelPower_B.sub {X : Type} [MeasurableSpace X] {s : Set X} {F G : X → ℝ}
    (hF : kernelPower_B s F) (hG : kernelPower_B s G) : kernelPower_B s fun x => F x - G x := by
  obtain ⟨hF, K, hK⟩ := hF
  obtain ⟨hG, J, hJ⟩ := hG
  refine ⟨hF.sub hG, K + J, fun x hx => ?_⟩
  have h1 := abs_le.mp (hK x hx)
  have h2 := abs_le.mp (hJ x hx)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma kernelPower_B.mul {X : Type} [MeasurableSpace X] {s : Set X} {F G : X → ℝ}
    (hF : kernelPower_B s F) (hG : kernelPower_B s G) : kernelPower_B s fun x => F x * G x := by
  obtain ⟨hF, K, hK⟩ := hF
  obtain ⟨hG, J, hJ⟩ := hG
  refine ⟨hF.mul hG, K * J, fun x hx => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hK x hx) (hJ x hx) (abs_nonneg _) ((abs_nonneg _).trans (hK x hx))

private lemma kernelPower_B.sum {X ι : Type} [MeasurableSpace X] {s : Set X} (t : Finset ι)
    {F : ι → X → ℝ} (hF : ∀ i, kernelPower_B s (F i)) :
    kernelPower_B s fun x => ∑ i ∈ t, F i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using kernelPower_B.const s 0
  | @insert i t hi ih => simpa only [Finset.sum_insert hi] using (hF i).add ih

private lemma kernelPower_B.rpow {X : Type} [MeasurableSpace X] {s : Set X} {F : X → ℝ}
    (hF : kernelPower_B s F) {e : ℝ} (he : 0 ≤ e) : kernelPower_B s fun x => F x ^ e := by
  obtain ⟨hF, K, hK⟩ := hF
  refine ⟨hF.pow_const e, |K| ^ e, fun x hx => ?_⟩
  exact (Real.abs_rpow_le_abs_rpow _ _).trans
    (Real.rpow_le_rpow (abs_nonneg _) ((hK x hx).trans (le_abs_self _)) he)

private lemma kernelPower_B.sqNorm {X : Type} [MeasurableSpace X] {s : Set X} {m : ℕ}
    {f : X → Vec m} (hf : ∀ j, kernelPower_B s fun x => f x j) :
    kernelPower_B s fun x => sqNorm (f x) := by
  have h := kernelPower_B.sum Finset.univ fun j => (hf j).mul (hf j)
  simpa only [CubeMarginal.sqNorm, pow_two] using h

private lemma kernelPower_B.comp {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {s : Set X} {t : Set Y} {F : X → ℝ} (hF : kernelPower_B s F) {φ : Y → X}
    (hφ : Measurable φ) (hm : ∀ z ∈ t, φ z ∈ s) : kernelPower_B t fun z => F (φ z) := by
  obtain ⟨hF, K, hK⟩ := hF
  exact ⟨hF.comp hφ, K, fun z hz => hK _ (hm z hz)⟩

private lemma kernelPower_B.int {X : Type} [MeasurableSpace X] {s : Set X} {F : X → ℝ}
    (hF : kernelPower_B s F) {μ : Measure X} [IsProbabilityMeasure μ]
    (hs : ∀ᵐ x ∂μ, x ∈ s) : Integrable F μ := by
  obtain ⟨hF, K, hK⟩ := hF
  refine Integrable.of_bound hF.aestronglyMeasurable K ?_
  filter_upwards [hs] with x hx
  rw [Real.norm_eq_abs]
  exact hK x hx

private lemma kernelPower_coord {d : ℕ} (i : Fin d) :
    kernelPower_B (openCube d) fun x : Vec d => x i :=
  ⟨measurable_pi_apply i, 1, fun _ hx => (hx i).le⟩

/-! ### Integrals with their values -/

private def kernelPower_I {X : Type} [MeasurableSpace X] (μ : Measure X) (F : X → ℝ)
    (a : ℝ) : Prop :=
  Integrable F μ ∧ (∫ x, F x ∂μ) = a

private lemma kernelPower_I.add {X : Type} [MeasurableSpace X] {μ : Measure X} {F G : X → ℝ}
    {a b : ℝ} (hF : kernelPower_I μ F a) (hG : kernelPower_I μ G b) :
    kernelPower_I μ (fun x => F x + G x) (a + b) :=
  ⟨hF.1.add hG.1, by rw [integral_add hF.1 hG.1, hF.2, hG.2]⟩

private lemma kernelPower_I.mul {X : Type} [MeasurableSpace X] {μ : Measure X} {F : X → ℝ}
    {a : ℝ} (hF : kernelPower_I μ F a) (c : ℝ) :
    kernelPower_I μ (fun x => c * F x) (c * a) :=
  ⟨hF.1.const_mul c, by rw [integral_const_mul, hF.2]⟩

private lemma kernelPower_I.const {X : Type} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (a : ℝ) : kernelPower_I μ (fun _ => a) a :=
  ⟨integrable_const a, by simp⟩

private lemma kernelPower_I.sum {X ι : Type} [MeasurableSpace X] {μ : Measure X}
    (t : Finset ι) {F : ι → X → ℝ} {a : ι → ℝ} (hF : ∀ i, kernelPower_I μ (F i) (a i)) :
    kernelPower_I μ (fun x => ∑ i ∈ t, F i x) (∑ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [kernelPower_I]
  | @insert i t hi ih => simpa only [Finset.sum_insert hi] using (hF i).add ih

private lemma kernelPower_push {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {φ : Y → X} (hφ : MeasurePreserving φ ν μ) {F : X → ℝ}
    (hF : Integrable F μ) : kernelPower_I ν (fun z => F (φ z)) (∫ x, F x ∂μ) := by
  refine ⟨(hφ.integrable_comp hF.aestronglyMeasurable).2 hF, ?_⟩
  have h := integral_map (μ := ν) hφ.measurable.aemeasurable (f := F)
    (by rw [hφ.map_eq]; exact hF.aestronglyMeasurable)
  rw [hφ.map_eq] at h
  exact h.symm

/-! ### Moments of affine functions on the cube -/

private lemma kernelPower_coord_zero {d : ℕ} (i : Fin d) {w w' : ℝ → ℝ}
    (hw : ∀ t, HasDerivAt w (w' t) t) (hc : Continuous w') (h1 : w 1 = 0) (h0 : w (-1) = 0)
    {G : Vec d → ℝ} (hG : ContDiff ℝ 1 G)
    (hi : ∀ (x : Vec d) (t : ℝ), G (x + t • (Pi.single i 1 : Vec d)) = G x) :
    kernelPower_I (cubeProb d) (fun x => w' (x i) * G x) 0 := by
  have hd (x : Vec d) : fderiv ℝ G x (Pi.single i 1 : Vec d) = 0 := by
    have h := (hG.differentiable (by norm_num) x).lineDeriv_eq_fderiv
      (v := (Pi.single i 1 : Vec d))
    rw [← h, lineDeriv]
    simp only [hi]
    exact deriv_const _ _
  have h := cube_ibp i hw hc h1 h0 hG
  simp only [hd, mul_zero, add_zero] at h
  have hGc := hG.continuous
  exact ⟨integrable_cube (Continuous.continuousOn
    ((hc.comp (continuous_apply i)).mul hGc)), h⟩

private lemma kernelPower_odd_one {d : ℕ} (i : Fin d) {G : Vec d → ℝ} (hG : ContDiff ℝ 1 G)
    (hi : ∀ (x : Vec d) (t : ℝ), G (x + t • (Pi.single i 1 : Vec d)) = G x) :
    kernelPower_I (cubeProb d) (fun x => x i * G x) 0 := by
  refine kernelPower_coord_zero i (w := fun t => (t ^ 2 - 1) / 2) (w' := fun t => t)
    (fun t => ?_) continuous_id (by norm_num) (by norm_num) hG hi
  refine (((hasDerivAt_pow 2 t).sub_const 1).div_const 2).congr_deriv ?_
  norm_num

private lemma kernelPower_odd_three {d : ℕ} (i : Fin d) {G : Vec d → ℝ} (hG : ContDiff ℝ 1 G)
    (hi : ∀ (x : Vec d) (t : ℝ), G (x + t • (Pi.single i 1 : Vec d)) = G x) :
    kernelPower_I (cubeProb d) (fun x => x i ^ 3 * G x) 0 := by
  refine kernelPower_coord_zero i (w := fun t => (t ^ 4 - 1) / 4) (w' := fun t => t ^ 3)
    (fun t => ?_) (continuous_pow 3) (by norm_num) (by norm_num) hG hi
  refine (((hasDerivAt_pow 4 t).sub_const 1).div_const 4).congr_deriv ?_
  norm_num

private lemma kernelPower_first {d : ℕ} (i : Fin d) :
    kernelPower_I (cubeProb d) (fun x => x i) 0 := by
  have h := kernelPower_odd_one i (G := fun _ => (1 : ℝ)) contDiff_const fun _ _ => rfl
  simpa only [mul_one] using h

private lemma kernelPower_second {d : ℕ} (i k : Fin d) :
    kernelPower_I (cubeProb d) (fun x => x i * x k) (if k = i then 1 / 3 else 0) := by
  by_cases hk : k = i
  · subst hk
    rw [if_pos rfl]
    have h := kernelPower_coord_zero k (w := fun t => t ^ 3 - t) (w' := fun t => 3 * t ^ 2 - 1)
      (fun t => by simpa using (hasDerivAt_pow 3 t).fun_sub (hasDerivAt_id' t)) (by fun_prop)
      (by norm_num) (by norm_num) (G := fun _ => (1 : ℝ)) contDiff_const fun _ _ => rfl
    have h2 := (h.add (kernelPower_I.const (cubeProb d) 1)).mul (1 / 3)
    have e : (fun x : Vec d => 1 / 3 * ((3 * x k ^ 2 - 1) * 1 + 1)) = fun x => x k * x k := by
      funext x; ring
    rw [e] at h2
    simpa using h2
  · rw [if_neg hk]
    refine kernelPower_odd_one i (G := fun x : Vec d => x k) (contDiff_apply ℝ (fun _ => ℝ) k) fun x t => ?_
    simp [Pi.single_eq_of_ne hk]

private lemma kernelPower_step {d : ℕ} (i : Fin d) {P τ : Vec d → ℝ} {β W : ℝ}
    (hP : ContDiff ℝ 1 P) (hτ : ContDiff ℝ 1 τ)
    (hPi : ∀ (x : Vec d) (t : ℝ), P (x + t • (Pi.single i 1 : Vec d)) = P x)
    (hτi : ∀ (x : Vec d) (t : ℝ), τ (x + t • (Pi.single i 1 : Vec d)) = τ x)
    (hP0 : ∀ x, 0 ≤ P x) (hβ : 0 ≤ β) (hcs : ∀ x, τ x ^ 2 ≤ P x * β)
    (h1 : (∫ x, P x ∂cubeProb d) ≤ W) (h2 : (∫ x, P x ^ 2 ∂cubeProb d) ≤ 3 * W ^ 2) :
    (∫ x, (P x + x i ^ 2 * β + x i * (2 * τ x)) ∂cubeProb d) ≤ W + β ∧
    (∫ x, (P x + x i ^ 2 * β + x i * (2 * τ x)) ^ 2 ∂cubeProb d) ≤ 3 * (W + β) ^ 2 := by
  have cP := hP.continuous
  have cτ := hτ.continuous
  have iP : kernelPower_I (cubeProb d) P (∫ x, P x ∂cubeProb d) :=
    ⟨integrable_cube cP.continuousOn, rfl⟩
  have iP2 : kernelPower_I (cubeProb d) (fun x => P x ^ 2) (∫ x, P x ^ 2 ∂cubeProb d) :=
    ⟨integrable_cube (cP.pow 2).continuousOn, rfl⟩
  have o1 := kernelPower_odd_one i (G := fun x => 2 * τ x) (contDiff_const.mul hτ)
    fun x t => by simp only [hτi]
  have o2 := kernelPower_odd_one i (G := fun x => 4 * τ x * P x)
    ((contDiff_const.mul hτ).mul hP) fun x t => by simp only [hτi, hPi]
  have o3 := kernelPower_odd_three i (G := fun x => 4 * τ x * β)
    ((contDiff_const.mul hτ).mul contDiff_const) fun x t => by simp only [hτi]
  have sq1 : ∀ x ∈ cube d, x i ^ 2 ≤ 1 := fun x hx => by
    have := hx i
    nlinarith [abs_nonneg (x i), sq_abs (x i)]
  constructor
  · have j := (iP.add (kernelPower_I.const (cubeProb d) β)).add o1
    have hle : (∫ x, (P x + x i ^ 2 * β + x i * (2 * τ x)) ∂cubeProb d) ≤
        ∫ x, (P x + β + x i * (2 * τ x)) ∂cubeProb d := by
      refine integral_mono_ae (integrable_cube (Continuous.continuousOn (by fun_prop))) j.1 ?_
      filter_upwards [ae_mem_cube d] with x hx
      have := mul_le_mul_of_nonneg_right (sq1 x hx) hβ
      linarith
    rw [j.2] at hle
    linarith
  · have j := (((iP2.add (iP.mul (6 * β))).add (kernelPower_I.const (cubeProb d) (β ^ 2))).add
      o2).add o3
    have hle : (∫ x, (P x + x i ^ 2 * β + x i * (2 * τ x)) ^ 2 ∂cubeProb d) ≤
        ∫ x, (P x ^ 2 + 6 * β * P x + β ^ 2 + x i * (4 * τ x * P x) +
          x i ^ 3 * (4 * τ x * β)) ∂cubeProb d := by
      refine integral_mono_ae (integrable_cube (Continuous.continuousOn (by fun_prop))) j.1 ?_
      filter_upwards [ae_mem_cube d] with x hx
      have s0 : 0 ≤ x i ^ 2 := sq_nonneg _
      have s1 := sq1 x hx
      have p0 := hP0 x
      have k1 : x i ^ 2 * β ≤ β := by nlinarith
      have k0 : 0 ≤ x i ^ 2 * β := mul_nonneg s0 hβ
      have k2 : (P x + x i ^ 2 * β) ^ 2 ≤ (P x + β) ^ 2 :=
        pow_le_pow_left₀ (add_nonneg p0 k0) (by linarith) 2
      have k3 : x i ^ 2 * τ x ^ 2 ≤ P x * β :=
        (mul_le_of_le_one_left (sq_nonneg _) s1).trans (hcs x)
      have e : (P x + x i ^ 2 * β + x i * (2 * τ x)) ^ 2 = (P x + x i ^ 2 * β) ^ 2 +
          4 * (x i ^ 2 * τ x ^ 2) + x i * (4 * τ x * P x) + x i ^ 3 * (4 * τ x * β) := by ring
      show (P x + x i ^ 2 * β + x i * (2 * τ x)) ^ 2 ≤ _
      rw [e]
      nlinarith
    rw [j.2] at hle
    have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 6 * β)
    nlinarith [sq_nonneg β]

/-- The affine function `c + ∑ xᵢ bᵢ` with the coordinates in `s`. -/
private def kernelPower_aff {d m : ℕ} (c : Vec m) (b : Fin d → Vec m) (s : Finset (Fin d))
    (x : Vec d) : Vec m := fun j => c j + ∑ i ∈ s, b i j * x i

private lemma kernelPower_aff_shift {d m : ℕ} (c : Vec m) (b : Fin d → Vec m)
    {s : Finset (Fin d)} {i : Fin d} (hi : i ∉ s) (x : Vec d) (t : ℝ) :
    kernelPower_aff c b s (x + t • (Pi.single i 1 : Vec d)) = kernelPower_aff c b s x := by
  funext j
  unfold kernelPower_aff
  congr 1
  refine Finset.sum_congr rfl fun k hk => ?_
  have hne : k ≠ i := fun h => hi (h ▸ hk)
  simp [Pi.single_eq_of_ne hne]

private lemma kernelPower_aff_smooth {d m : ℕ} (c : Vec m) (b : Fin d → Vec m)
    (s : Finset (Fin d)) (j : Fin m) : ContDiff ℝ 1 fun x => kernelPower_aff c b s x j :=
  contDiff_const.add (ContDiff.sum fun k _ => contDiff_const.mul (contDiff_apply ℝ (fun _ => ℝ) k))

private lemma kernelPower_aff_B {d m : ℕ} (c : Vec m) (b : Fin d → Vec m)
    (s : Finset (Fin d)) (j : Fin m) :
    kernelPower_B (openCube d) fun x => kernelPower_aff c b s x j :=
  (kernelPower_B.const _ _).add
    (kernelPower_B.sum s fun i => (kernelPower_B.const _ _).mul (kernelPower_coord i))

private lemma kernelPower_sq_add {m : ℕ} (a b : Vec m) (y : ℝ) :
    sqNorm (fun j => a j + b j * y) =
      sqNorm a + y ^ 2 * sqNorm b + y * (2 * ∑ j, a j * b j) := by
  simp only [sqNorm, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Second and fourth moments of a vector-valued affine function. -/
private lemma kernelPower_moments {d m : ℕ} (c : Vec m) (b : Fin d → Vec m)
    (s : Finset (Fin d)) :
    (∫ x, sqNorm (kernelPower_aff c b s x) ∂cubeProb d) ≤ sqNorm c + ∑ i ∈ s, sqNorm (b i) ∧
    (∫ x, sqNorm (kernelPower_aff c b s x) ^ 2 ∂cubeProb d) ≤
      3 * (sqNorm c + ∑ i ∈ s, sqNorm (b i)) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have e : ∀ x : Vec d, kernelPower_aff c b ∅ x = c := fun x => by
      funext j; simp [kernelPower_aff]
    simp only [e, Finset.sum_empty, add_zero, integral_const, probReal_univ, smul_eq_mul, one_mul]
    exact ⟨le_rfl, by nlinarith [sq_nonneg (sqNorm c)]⟩
  | @insert i s hi ih =>
    have e : ∀ x : Vec d, sqNorm (kernelPower_aff c b (insert i s) x) =
        sqNorm (kernelPower_aff c b s x) + x i ^ 2 * sqNorm (b i) +
          x i * (2 * ∑ j, kernelPower_aff c b s x j * b i j) := fun x => by
      rw [← kernelPower_sq_add]
      congr 1
      funext j
      simp only [kernelPower_aff, Finset.sum_insert hi]
      ring
    have h := kernelPower_step i (P := fun x => sqNorm (kernelPower_aff c b s x))
      (τ := fun x => ∑ j, kernelPower_aff c b s x j * b i j) (β := sqNorm (b i))
      (ContDiff.sum fun j _ => (kernelPower_aff_smooth c b s j).pow 2)
      (ContDiff.sum fun j _ => (kernelPower_aff_smooth c b s j).mul contDiff_const)
      (fun x t => by simp only [kernelPower_aff_shift c b hi])
      (fun x t => by simp only [kernelPower_aff_shift c b hi])
      (fun x => sqNorm_nonneg _) (sqNorm_nonneg _)
      (fun x => Finset.sum_mul_sq_le_sq_mul_sq _ _ _) ih.1 ih.2
    have e2 : sqNorm c + ∑ k ∈ insert i s, sqNorm (b k) =
        sqNorm c + ∑ k ∈ s, sqNorm (b k) + sqNorm (b i) := by
      rw [Finset.sum_insert hi]; ring
    simp only [e, e2]
    exact h

/-! ### Scalar inequalities -/

private lemma kernelPower_split {Z r : ℝ} (hZ : 0 ≤ Z) (hr : 0 < r) :
    Z ^ (1 + 2 * r) = Z * (Z ^ r) ^ 2 := by
  rcases hZ.eq_or_lt with h | h
  · rw [← h, Real.zero_rpow (by positivity), zero_mul]
  · rw [Real.rpow_add h, Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul h.le]
    congr 2
    push_cast
    ring

private lemma kernelPower_near_one {T r : ℝ} (hT : 0 ≤ T) (hT1 : T ≤ 1) (hr : 0 < r) :
    T * (1 - T ^ r) ^ 2 ≤ 4 * r ^ 2 := by
  rcases hT.eq_or_lt with h | h
  · rw [← h, zero_mul]; positivity
  · have h1 : 1 + r * Real.log T ≤ T ^ r := by
      rw [Real.rpow_def_of_pos h]
      have := Real.add_one_le_exp (Real.log T * r)
      linarith
    have h2 : T ^ r ≤ 1 := Real.rpow_le_one hT hT1 hr.le
    have h3 : |Real.log (√T) * √T| < 1 :=
      Real.abs_log_mul_self_lt _ (Real.sqrt_pos.2 h) (Real.sqrt_le_one.2 hT1)
    rw [Real.log_sqrt hT] at h3
    have h4 : (Real.log T / 2 * √T) ^ 2 ≤ 1 := by
      rw [← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) h3.le
    have h5 : √T ^ 2 = T := Real.sq_sqrt hT
    have h6 : (1 - T ^ r) ^ 2 ≤ (r * Real.log T) ^ 2 := by
      rw [← neg_sq (r * Real.log T)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    calc T * (1 - T ^ r) ^ 2 ≤ T * (r * Real.log T) ^ 2 := mul_le_mul_of_nonneg_left h6 hT
      _ = 4 * r ^ 2 * (Real.log T / 2 * √T) ^ 2 := by rw [mul_pow _ (√T), h5]; ring
      _ ≤ 4 * r ^ 2 * 1 := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 4 * r ^ 2 := mul_one _

private lemma kernelPower_near {S Z r : ℝ} (hS : 0 ≤ S) (hSZ : S ≤ Z) (hr : 0 < r) :
    (Z ^ r - S ^ r) ^ 2 * S ≤ 4 * r ^ 2 * Z ^ (1 + 2 * r) := by
  have hZ := hS.trans hSZ
  rcases hZ.eq_or_lt with h | h
  · have : S = 0 := le_antisymm (by rw [h]; exact hSZ) hS
    rw [this, mul_zero]
    positivity
  · have hT : 0 ≤ S / Z := div_nonneg hS hZ
    have h1 := kernelPower_near_one hT ((div_le_one h).2 hSZ) hr
    have e : S = S / Z * Z := (div_mul_cancel₀ S h.ne').symm
    have e2 : S ^ r = (S / Z) ^ r * Z ^ r := by
      rw [← Real.mul_rpow hT hZ, ← e]
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ Z * (Z ^ r) ^ 2)
    rw [kernelPower_split hZ hr, e2]
    calc (Z ^ r - (S / Z) ^ r * Z ^ r) ^ 2 * S
        = (Z ^ r - (S / Z) ^ r * Z ^ r) ^ 2 * (S / Z * Z) := by rw [← e]
      _ = S / Z * (1 - (S / Z) ^ r) ^ 2 * (Z * (Z ^ r) ^ 2) := by ring
      _ ≤ _ := h2

private lemma kernelPower_cubic {X w : ℝ} (hX : 0 ≤ X) (hw : 0 ≤ w) :
    X * w ^ 3 ≤ X ^ 4 + w ^ 4 := by
  rcases le_total X w with h | h
  · have := mul_le_mul_of_nonneg_right h (pow_nonneg hw 3)
    nlinarith [pow_nonneg hX 4]
  · have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw h 3) hX
    nlinarith [pow_nonneg hw 4]

private lemma kernelPower_dual_one {X T r : ℝ} (hX : 0 ≤ X) (hT : 0 ≤ T) (hr : 0 < r)
    (hr4 : r ≤ 1 / 4) :
    X * √T * |T ^ r - 1| ≤ 4 * r * (X ^ 4 + 1 + T ^ (1 + 2 * r)) := by
  have hTp : 0 ≤ T ^ (1 + 2 * r) := Real.rpow_nonneg hT _
  rcases le_total T 1 with h | h
  · have h1 := kernelPower_near_one hT h hr
    have h2 : √T * |T ^ r - 1| ≤ 2 * r := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, sq_abs, Real.sq_sqrt hT]
      nlinarith
    have h3 : X ≤ X ^ 4 + 1 := by
      nlinarith [sq_nonneg (X ^ 2 - 1 / 2), sq_nonneg (X - 1 / 2)]
    calc X * √T * |T ^ r - 1| = X * (√T * |T ^ r - 1|) := by ring
      _ ≤ X * (2 * r) := mul_le_mul_of_nonneg_left h2 hX
      _ ≤ (X ^ 4 + 1) * (2 * r) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ ≤ 4 * r * (X ^ 4 + 1 + T ^ (1 + 2 * r)) := by
        nlinarith [mul_nonneg hr.le hTp, mul_nonneg hr.le (by positivity : 0 ≤ X ^ 4 + 1)]
  · obtain ⟨w, hw⟩ : ∃ w, w = √(√T) := ⟨_, rfl⟩
    have w0 : 0 ≤ w := hw ▸ Real.sqrt_nonneg _
    have w2 : w ^ 2 = √T := by rw [hw, Real.sq_sqrt (Real.sqrt_nonneg _)]
    have w4 : w ^ 4 = T := by
      calc w ^ 4 = (w ^ 2) ^ 2 := by ring
        _ = T := by rw [w2, Real.sq_sqrt hT]
    have e : T ^ r = (1 + (w - 1)) ^ (4 * r) := by
      rw [add_sub_cancel, Real.rpow_mul w0, ← w4]
      congr 1
      exact_mod_cast (Real.rpow_natCast w 4).symm
    have h1 : T ^ r ≤ 1 + 4 * r * (w - 1) := by
      rw [e]
      exact rpow_one_add_le_one_add_mul_self (by linarith) (by linarith) (by linarith)
    have h2 : 1 ≤ T ^ r := Real.one_le_rpow h hr.le
    have h3 : |T ^ r - 1| ≤ 4 * r * w := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    have h4 : T ≤ T ^ (1 + 2 * r) := by
      calc T = T ^ (1 : ℝ) := (Real.rpow_one T).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le h (by linarith)
    calc X * √T * |T ^ r - 1| ≤ X * √T * (4 * r * w) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 4 * r * (X * w ^ 3) := by rw [← w2]; ring
      _ ≤ 4 * r * (X ^ 4 + 1 + T ^ (1 + 2 * r)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have := kernelPower_cubic hX w0
        rw [w4] at this
        linarith

private lemma kernelPower_dual {α S V L D r : ℝ} (hα : 0 ≤ α) (hS : 0 ≤ S) (hV : 0 < V)
    (hL : 0 < L) (hr : 0 < r) (hr4 : r ≤ 1 / 4) (hD : D ^ 2 ≤ α * S) :
    |(S ^ r - L ^ r) * D| ≤ √V * √(L ^ (1 + 2 * r)) *
      (4 * r * (α ^ 2 / V ^ 2 + 1 + S ^ (1 + 2 * r) / L ^ (1 + 2 * r))) := by
  have hT : 0 ≤ S / L := div_nonneg hS hL.le
  have h := kernelPower_dual_one (Real.sqrt_nonneg (α / V)) hT hr hr4
  have e1 : √(α / V) ^ 4 = α ^ 2 / V ^ 2 := by
    calc √(α / V) ^ 4 = (√(α / V) ^ 2) ^ 2 := by ring
      _ = α ^ 2 / V ^ 2 := by rw [Real.sq_sqrt (div_nonneg hα hV.le), div_pow]
  have e2 : (S / L) ^ (1 + 2 * r) = S ^ (1 + 2 * r) / L ^ (1 + 2 * r) :=
    Real.div_rpow hS hL.le _
  rw [e1, e2] at h
  have hLr : 0 ≤ L ^ r := Real.rpow_nonneg hL.le _
  have e3 : √(L ^ (1 + 2 * r)) = √L * L ^ r := by
    rw [kernelPower_split hL.le hr, Real.sqrt_mul hL.le, Real.sqrt_sq hLr]
  have e4 : S ^ r - L ^ r = L ^ r * ((S / L) ^ r - 1) := by
    rw [Real.div_rpow hS hL.le]
    have : L ^ r ≠ 0 := (Real.rpow_pos_of_pos hL r).ne'
    field_simp
  have e5 : √(α * S) = √V * √L * (√(α / V) * √(S / L)) := by
    rw [← Real.sqrt_mul hV.le, ← Real.sqrt_mul (div_nonneg hα hV.le),
      ← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp
  have h1 : |D| ≤ √(α * S) := Real.abs_le_sqrt hD
  calc |(S ^ r - L ^ r) * D| = L ^ r * |(S / L) ^ r - 1| * |D| := by
        rw [abs_mul, e4, abs_mul, abs_of_nonneg hLr]
    _ ≤ L ^ r * |(S / L) ^ r - 1| * √(α * S) := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = √V * √(L ^ (1 + 2 * r)) * (√(α / V) * √(S / L) * |(S / L) ^ r - 1|) := by
        rw [e5, e3]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h (by positivity)

private lemma kernelPower_young {ρ Z ε r : ℝ} (hρ : 0 ≤ ρ) (hZ : 0 ≤ Z) (hε : 0 < ε)
    (hε1 : ε ≤ 1) (hr : 0 < r) (hr4 : r ≤ 1 / 4) :
    (Z ^ r) ^ 2 * ρ ≤ ε * Z ^ (1 + 2 * r) + 1 / ε * ρ ^ (1 + 2 * r) := by
  have hZr : 0 ≤ Z ^ r := Real.rpow_nonneg hZ _
  have hρr : 0 ≤ ρ ^ r := Real.rpow_nonneg hρ _
  rw [kernelPower_split hZ hr, kernelPower_split hρ hr]
  rcases le_total ρ (ε * Z) with h | h
  · have h1 := mul_le_mul_of_nonneg_left h (sq_nonneg (Z ^ r))
    have h2 : 0 ≤ 1 / ε * (ρ * (ρ ^ r) ^ 2) := by positivity
    linarith
  · have h1 : ε ^ r * Z ^ r ≤ ρ ^ r := by
      rw [← Real.mul_rpow hε.le hZ]
      exact Real.rpow_le_rpow (by positivity) h hr.le
    have h2 : ε ≤ (ε ^ r) ^ 2 := by
      calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
        _ ≤ ε ^ (r * 2) := Real.rpow_le_rpow_of_exponent_ge hε hε1 (by linarith)
        _ = (ε ^ r) ^ 2 := by rw [Real.rpow_mul hε.le]; exact_mod_cast Real.rpow_natCast _ 2
    have h3 : (ε ^ r * Z ^ r) ^ 2 ≤ (ρ ^ r) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hε.le _) hZr) h1 2
    have h4 : ε * (Z ^ r) ^ 2 ≤ (ρ ^ r) ^ 2 := by
      refine le_trans ?_ h3
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have h5 : (Z ^ r) ^ 2 * ρ ≤ 1 / ε * (ρ * (ρ ^ r) ^ 2) := by
      rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hε]
      have := mul_le_mul_of_nonneg_right h4 hρ
      linarith
    have h6 : 0 ≤ ε * (Z * (Z ^ r) ^ 2) := by positivity
    linarith

private lemma kernelPower_max {a b e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    max a b ^ e ≤ a ^ e + b ^ e := by
  have h1 := Real.rpow_nonneg ha e
  have h2 := Real.rpow_nonneg hb e
  rcases max_choice a b with h | h <;> rw [h] <;> linarith

private lemma kernelPower_two {a b ρ e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hρ : 0 ≤ ρ)
    (h : ρ ≤ 2 * a + 2 * b) (he : 0 ≤ e) (he' : e ≤ 3 / 2) :
    ρ ^ e ≤ 8 * (a ^ e + b ^ e) := by
  have hm : 0 ≤ max a b := ha.trans (le_max_left _ _)
  have h1 : ρ ≤ 4 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h4 : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    norm_num
  calc ρ ^ e ≤ (4 * max a b) ^ e := Real.rpow_le_rpow hρ h1 he
    _ = 4 ^ e * max a b ^ e := Real.mul_rpow (by norm_num) hm
    _ ≤ 8 * max a b ^ e := by
      refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hm _)
      rw [← h4]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he'
    _ ≤ _ := mul_le_mul_of_nonneg_left (kernelPower_max ha hb) (by norm_num)

/-! ### Vectors -/

private lemma kernelPower_sq_sub {m : ℕ} (a b : Vec m) :
    sqNorm (a - b) ≤ 2 * sqNorm a + 2 * sqNorm b := by
  simp only [sqNorm, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.sub_apply]
  exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (a j + b j)]

private lemma kernelPower_sq_smul {m : ℕ} (t : ℝ) (a : Vec m) :
    sqNorm (t • a) = t ^ 2 * sqNorm a := by
  simp only [sqNorm, Finset.mul_sum, Pi.smul_apply, smul_eq_mul, mul_pow]

private lemma kernelPower_line (z s1 s2 s3 s4 x1 x2 x3 x4 : ℝ) :
    (s1 * x1 + s2 * x2 - s3 * x3 - s4 * x4) ^ 2 ≤ 2 * z ^ 2 * (x1 + x2 - x3 - x4) ^ 2 +
      8 * ((z - s1) ^ 2 * x1 ^ 2 + (z - s2) ^ 2 * x2 ^ 2 + (z - s3) ^ 2 * x3 ^ 2 +
        (z - s4) ^ 2 * x4 ^ 2) := by
  have key : ∀ A y1 y2 y3 y4 : ℝ, (A - (y1 + y2 - y3 - y4)) ^ 2 ≤
      2 * A ^ 2 + 8 * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2 + y4 ^ 2) := fun A y1 y2 y3 y4 => by
    nlinarith [sq_nonneg (A + (y1 + y2 - y3 - y4)), sq_nonneg (y1 - y2), sq_nonneg (y1 + y3),
      sq_nonneg (y1 + y4), sq_nonneg (y2 + y3), sq_nonneg (y2 + y4), sq_nonneg (y3 - y4)]
  have h := key (z * (x1 + x2 - x3 - x4)) ((z - s1) * x1) ((z - s2) * x2) ((z - s3) * x3)
    ((z - s4) * x4)
  calc _ = (z * (x1 + x2 - x3 - x4) - ((z - s1) * x1 + (z - s2) * x2 - (z - s3) * x3 -
        (z - s4) * x4)) ^ 2 := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- The second difference of `|a|^(2r) a` against the second difference of `a`. -/
private lemma kernelPower_point {m : ℕ} (a1 a2 a3 a4 : Vec m) {r ε : ℝ} (hr : 0 < r)
    (hr4 : r ≤ 1 / 4) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    sqNorm (sqNorm a1 ^ r • a1 + sqNorm a2 ^ r • a2 - sqNorm a3 ^ r • a3 -
        sqNorm a4 ^ r • a4) ≤
      (2 * ε + 128 * r ^ 2) * (sqNorm a1 ^ (1 + 2 * r) + sqNorm a2 ^ (1 + 2 * r) +
        sqNorm a3 ^ (1 + 2 * r) + sqNorm a4 ^ (1 + 2 * r)) +
      2 / ε * sqNorm (a1 + a2 - a3 - a4) ^ (1 + 2 * r) := by
  have n1 := sqNorm_nonneg a1
  have n2 := sqNorm_nonneg a2
  have n3 := sqNorm_nonneg a3
  have n4 := sqNorm_nonneg a4
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = max (max (sqNorm a1) (sqNorm a2)) (max (sqNorm a3) (sqNorm a4)) :=
    ⟨_, rfl⟩
  have m1 : sqNorm a1 ≤ Z := hZ ▸ (le_max_left _ _).trans (le_max_left _ _)
  have m2 : sqNorm a2 ≤ Z := hZ ▸ (le_max_right _ _).trans (le_max_left _ _)
  have m3 : sqNorm a3 ≤ Z := hZ ▸ (le_max_left _ _).trans (le_max_right _ _)
  have m4 : sqNorm a4 ≤ Z := hZ ▸ (le_max_right _ _).trans (le_max_right _ _)
  have hZ0 : 0 ≤ Z := n1.trans m1
  have hsum : Z ^ (1 + 2 * r) ≤ sqNorm a1 ^ (1 + 2 * r) + sqNorm a2 ^ (1 + 2 * r) +
      sqNorm a3 ^ (1 + 2 * r) + sqNorm a4 ^ (1 + 2 * r) := by
    have k1 := kernelPower_max (e := 1 + 2 * r) (n1.trans (le_max_left _ (sqNorm a2)))
      (n3.trans (le_max_left _ (sqNorm a4)))
    have k2 := kernelPower_max (e := 1 + 2 * r) n1 n2
    have k3 := kernelPower_max (e := 1 + 2 * r) n3 n4
    rw [hZ]
    linarith
  have hvec : sqNorm (sqNorm a1 ^ r • a1 + sqNorm a2 ^ r • a2 - sqNorm a3 ^ r • a3 -
        sqNorm a4 ^ r • a4) ≤ 2 * (Z ^ r) ^ 2 * sqNorm (a1 + a2 - a3 - a4) +
      8 * ((Z ^ r - sqNorm a1 ^ r) ^ 2 * sqNorm a1 + (Z ^ r - sqNorm a2 ^ r) ^ 2 * sqNorm a2 +
        (Z ^ r - sqNorm a3 ^ r) ^ 2 * sqNorm a3 + (Z ^ r - sqNorm a4 ^ r) ^ 2 * sqNorm a4) := by
    generalize sqNorm a1 ^ r = s1
    generalize sqNorm a2 ^ r = s2
    generalize sqNorm a3 ^ r = s3
    generalize sqNorm a4 ^ r = s4
    simp only [sqNorm, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.sub_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_le_sum fun j _ => kernelPower_line _ _ _ _ _ _ _ _ _
  have q1 := kernelPower_near n1 m1 hr
  have q2 := kernelPower_near n2 m2 hr
  have q3 := kernelPower_near n3 m3 hr
  have q4 := kernelPower_near n4 m4 hr
  have y := kernelPower_young (sqNorm_nonneg (a1 + a2 - a3 - a4)) hZ0 hε hε1 hr hr4
  have hs2 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * ε + 128 * r ^ 2)
  have e : 2 / ε * sqNorm (a1 + a2 - a3 - a4) ^ (1 + 2 * r) =
      2 * (1 / ε * sqNorm (a1 + a2 - a3 - a4) ^ (1 + 2 * r)) := by ring
  rw [e]
  linarith

/-! ### The law of the four points -/

/-- The four points and the midpoint lie in the open cube. -/
private def kernelPower_good (d : ℕ) : Set (Four (Vec d)) :=
  {z | Four.x z ∈ openCube d ∧ Four.y z ∈ openCube d ∧ Four.u z ∈ openCube d ∧
    Four.v z ∈ openCube d ∧ (1 / 2 : ℝ) • (Four.x z + Four.y z) ∈ openCube d}

private lemma kernelPower_mx (d : ℕ) : Measurable (Four.x : Four (Vec d) → Vec d) :=
  measurable_fst
private lemma kernelPower_my (d : ℕ) : Measurable (Four.y : Four (Vec d) → Vec d) :=
  measurable_snd.fst
private lemma kernelPower_mu (d : ℕ) : Measurable (Four.u : Four (Vec d) → Vec d) :=
  measurable_snd.snd.fst
private lemma kernelPower_mv (d : ℕ) : Measurable (Four.v : Four (Vec d) → Vec d) :=
  measurable_snd.snd.snd
private lemma kernelPower_mm (d : ℕ) :
    Measurable fun z : Four (Vec d) => (1 / 2 : ℝ) • (Four.x z + Four.y z) :=
  ((kernelPower_mx d).add (kernelPower_my d)).const_smul (1 / 2 : ℝ)

private lemma kernelPower_px {κ : ℝ} {d : ℕ} {Q : Measure (Four (Vec d))}
    (hQ : SpaceLaw κ d Q) : MeasurePreserving Four.x Q (cubeProb d) :=
  ⟨kernelPower_mx d, hQ.fst⟩

private lemma kernelPower_ps {κ : ℝ} {d : ℕ} {Q : Measure (Four (Vec d))}
    (hQ : SpaceLaw κ d Q) : MeasurePreserving Four.swap Q Q :=
  ⟨(kernelPower_my d).prodMk ((kernelPower_mx d).prodMk
    ((kernelPower_mu d).prodMk (kernelPower_mv d))), hQ.swap⟩

private lemma kernelPower_pf {κ : ℝ} {d : ℕ} {Q : Measure (Four (Vec d))}
    (hQ : SpaceLaw κ d Q) : MeasurePreserving Four.flip Q Q :=
  ⟨(kernelPower_mu d).prodMk ((kernelPower_mv d).prodMk
    ((kernelPower_mx d).prodMk (kernelPower_my d))), hQ.flip⟩

private lemma kernelPower_py {κ : ℝ} {d : ℕ} {Q : Measure (Four (Vec d))}
    (hQ : SpaceLaw κ d Q) : MeasurePreserving Four.y Q (cubeProb d) :=
  (kernelPower_px hQ).comp (kernelPower_ps hQ)

private lemma kernelPower_pu {κ : ℝ} {d : ℕ} {Q : Measure (Four (Vec d))}
    (hQ : SpaceLaw κ d Q) : MeasurePreserving Four.u Q (cubeProb d) :=
  (kernelPower_px hQ).comp (kernelPower_pf hQ)

private lemma kernelPower_pv {κ : ℝ} {d : ℕ} {Q : Measure (Four (Vec d))}
    (hQ : SpaceLaw κ d Q) : MeasurePreserving Four.v Q (cubeProb d) :=
  (kernelPower_py hQ).comp (kernelPower_pf hQ)

private lemma kernelPower_ae_good {κ : ℝ} {d : ℕ} {Q : Measure (Four (Vec d))}
    (hQ : SpaceLaw κ d Q) : ∀ᵐ z ∂Q, z ∈ kernelPower_good d := by
  have h1 : ∀ᵐ z ∂Q, Four.x z ∈ openCube d ∧ Four.y z ∈ openCube d ∧
      (1 / 2 : ℝ) • (Four.x z + Four.y z) ∈ openCube d := by
    filter_upwards [hQ.chord] with z hz
    refine ⟨?_, ?_, ?_⟩
    · simpa using hz 0 ⟨by norm_num, by norm_num⟩
    · simpa using hz 1 ⟨by norm_num, by norm_num⟩
    · have h := hz (1 / 2) ⟨by norm_num, by norm_num⟩
      have e : Four.x z + (1 / 2 : ℝ) • (Four.y z - Four.x z) =
          (1 / 2 : ℝ) • (Four.x z + Four.y z) := by module
      rwa [e] at h
  have h2 := (kernelPower_pf hQ).quasiMeasurePreserving.ae h1
  filter_upwards [h1, h2] with z hz hz'
  exact ⟨hz.1, hz.2.1, hz'.1, hz'.2.1, hz.2.2⟩

private lemma kernelPower_ae_cube {κ : ℝ} {d : ℕ} {Q : Measure (Four (Vec d))}
    (hQ : SpaceLaw κ d Q) : ∀ᵐ x ∂cubeProb d, x ∈ openCube d := by
  have hm : MeasurableSet {x : Vec d | x ∈ openCube d} := (isOpen_box d 1).measurableSet
  rw [← hQ.fst, ae_map_iff (kernelPower_mx d).aemeasurable hm]
  filter_upwards [kernelPower_ae_good hQ] with z hz using hz.1

private def kernelPower_D {d m : ℕ} (h : Vec d → Vec m) (z : Four (Vec d)) : Vec m :=
  h (Four.x z) + h (Four.y z) - (2 : ℝ) • h ((1 / 2 : ℝ) • (Four.x z + Four.y z))

private def kernelPower_R {d m : ℕ} (h : Vec d → Vec m) (z : Four (Vec d)) : Vec m :=
  h (Four.x z) + h (Four.y z) - h (Four.u z) - h (Four.v z)

private lemma kernelPower_D_B {d m : ℕ} {h : Vec d → Vec m}
    (hh : ∀ j, kernelPower_B (openCube d) fun x => h x j) (j : Fin m) :
    kernelPower_B (kernelPower_good d) fun z => kernelPower_D h z j :=
  have k1 : ∀ z ∈ kernelPower_good d, Four.x z ∈ openCube d := fun _ hz => hz.1
  have k2 : ∀ z ∈ kernelPower_good d, Four.y z ∈ openCube d := fun _ hz => hz.2.1
  have k5 : ∀ z ∈ kernelPower_good d, (1 / 2 : ℝ) • (Four.x z + Four.y z) ∈ openCube d :=
    fun _ hz => hz.2.2.2.2
  (((hh j).comp (kernelPower_mx d) k1).add ((hh j).comp (kernelPower_my d) k2)).sub
    ((kernelPower_B.const _ 2).mul ((hh j).comp (kernelPower_mm d) k5))

private lemma kernelPower_R_B {d m : ℕ} {h : Vec d → Vec m}
    (hh : ∀ j, kernelPower_B (openCube d) fun x => h x j) (j : Fin m) :
    kernelPower_B (kernelPower_good d) fun z => kernelPower_R h z j :=
  have k1 : ∀ z ∈ kernelPower_good d, Four.x z ∈ openCube d := fun _ hz => hz.1
  have k2 : ∀ z ∈ kernelPower_good d, Four.y z ∈ openCube d := fun _ hz => hz.2.1
  have k3 : ∀ z ∈ kernelPower_good d, Four.u z ∈ openCube d := fun _ hz => hz.2.2.1
  have k4 : ∀ z ∈ kernelPower_good d, Four.v z ∈ openCube d := fun _ hz => hz.2.2.2.1
  ((((hh j).comp (kernelPower_mx d) k1).add ((hh j).comp (kernelPower_my d) k2)).sub
    ((hh j).comp (kernelPower_mu d) k3)).sub ((hh j).comp (kernelPower_mv d) k4)

/-- Step 0. The second difference through the midpoint controls the one of the four points. -/
private lemma kernelPower_mid {κ : ℝ} {d : ℕ} {Q : Measure (Four (Vec d))}
    (hQ : SpaceLaw κ d Q) {m : ℕ} {h : Vec d → Vec m}
    (hh : ∀ j, kernelPower_B (openCube d) fun x => h x j) {e : ℝ} (he : 0 ≤ e)
    (he' : e ≤ 3 / 2) :
    (∫ z, sqNorm (kernelPower_R h z) ^ e ∂Q) ≤ 16 * ∫ z, sqNorm (kernelPower_D h z) ^ e ∂Q := by
  have := hQ.prob
  have hg := kernelPower_ae_good hQ
  have iD : Integrable (fun z => sqNorm (kernelPower_D h z) ^ e) Q :=
    ((kernelPower_B.sqNorm (kernelPower_D_B hh)).rpow he).int hg
  have iR : Integrable (fun z => sqNorm (kernelPower_R h z) ^ e) Q :=
    ((kernelPower_B.sqNorm (kernelPower_R_B hh)).rpow he).int hg
  have j1 : kernelPower_I Q (fun z => sqNorm (kernelPower_D h z) ^ e)
      (∫ z, sqNorm (kernelPower_D h z) ^ e ∂Q) := ⟨iD, rfl⟩
  have j2 := kernelPower_push (kernelPower_pf hQ) iD
  have j := (j1.add j2).mul 8
  have hle : (∫ z, sqNorm (kernelPower_R h z) ^ e ∂Q) ≤
      ∫ z, 8 * (sqNorm (kernelPower_D h z) ^ e +
        sqNorm (kernelPower_D h (Four.flip z)) ^ e) ∂Q := by
    refine integral_mono_ae iR j.1 ?_
    filter_upwards [hQ.sum] with z hz
    have e1 : kernelPower_R h z = kernelPower_D h z - kernelPower_D h (Four.flip z) := by
      have e2 : kernelPower_D h (Four.flip z) = h (Four.u z) + h (Four.v z) -
          (2 : ℝ) • h ((1 / 2 : ℝ) • (Four.x z + Four.y z)) := by
        rw [hz]; rfl
      rw [e2]
      unfold kernelPower_R kernelPower_D
      abel
    show sqNorm (kernelPower_R h z) ^ e ≤ _
    rw [e1]
    exact kernelPower_two (sqNorm_nonneg _) (sqNorm_nonneg _) (sqNorm_nonneg _)
      (kernelPower_sq_sub _ _) he he'
  rw [j.2] at hle
  linarith

/-! ### The affine part of `|h|^(2r) h` -/

private lemma kernelPower_dual_value {d m : ℕ} {h : Vec d → Vec m}
    (hh : ∀ j, kernelPower_B (openCube d) fun x => h x j)
    (hcube : ∀ᵐ x ∂cubeProb d, x ∈ openCube d)
    (h0 : ∀ j, (∫ x, h x j ∂cubeProb d) = 0)
    (h1 : ∀ i j, (∫ x, x i * h x j ∂cubeProb d) = 0) {r : ℝ} (hr : 0 < r) (l : ℝ)
    {c : Vec m} {M : Fin d → Vec m}
    (hc : ∀ j, (∫ x, sqNorm (h x) ^ r * h x j ∂cubeProb d) = c j)
    (hM : ∀ i j, (∫ x, x i * (sqNorm (h x) ^ r * h x j) ∂cubeProb d) = M i j) :
    kernelPower_I (cubeProb d) (fun x => (sqNorm (h x) ^ r - l) *
      ∑ j, kernelPower_aff c (fun i j => 9 * M i j) Finset.univ x j * h x j)
      (sqNorm c + 9 * ∑ i, sqNorm (M i)) := by
  have hg (j : Fin m) : kernelPower_B (openCube d) fun x => sqNorm (h x) ^ r * h x j :=
    ((kernelPower_B.sqNorm hh).rpow hr.le).mul (hh j)
  have a1 (j : Fin m) : kernelPower_I (cubeProb d) (fun x => sqNorm (h x) ^ r * h x j) (c j) :=
    ⟨(hg j).int hcube, hc j⟩
  have a2 (j : Fin m) : kernelPower_I (cubeProb d) (fun x => h x j) 0 :=
    ⟨(hh j).int hcube, h0 j⟩
  have a3 (i : Fin d) (j : Fin m) : kernelPower_I (cubeProb d)
      (fun x => x i * (sqNorm (h x) ^ r * h x j)) (M i j) :=
    ⟨((kernelPower_coord i).mul (hg j)).int hcube, hM i j⟩
  have a4 (i : Fin d) (j : Fin m) : kernelPower_I (cubeProb d) (fun x => x i * h x j) 0 :=
    ⟨((kernelPower_coord i).mul (hh j)).int hcube, h1 i j⟩
  have key := kernelPower_I.sum Finset.univ fun j : Fin m =>
    (((a1 j).mul (c j)).add ((a2 j).mul (-(l * c j)))).add
      (kernelPower_I.sum Finset.univ fun i : Fin d =>
        ((a3 i j).mul (9 * M i j)).add ((a4 i j).mul (-(9 * M i j * l))))
  have e1 : (fun x : Vec d => ∑ j, (c j * (sqNorm (h x) ^ r * h x j) + -(l * c j) * h x j +
      ∑ i, (9 * M i j * (x i * (sqNorm (h x) ^ r * h x j)) +
        -(9 * M i j * l) * (x i * h x j)))) = fun x => (sqNorm (h x) ^ r - l) *
      ∑ j, kernelPower_aff c (fun i j => 9 * M i j) Finset.univ x j * h x j := by
    funext x
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e : (∑ i, (9 * M i j * (x i * (sqNorm (h x) ^ r * h x j)) +
        -(9 * M i j * l) * (x i * h x j))) =
        (∑ i, 9 * M i j * x i) * ((sqNorm (h x) ^ r - l) * h x j) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    unfold kernelPower_aff
    ring
  have e2 : (∑ j, (c j * c j + -(l * c j) * 0 +
      ∑ i, (9 * M i j * M i j + -(9 * M i j * l) * 0))) =
      sqNorm c + 9 * ∑ i, sqNorm (M i) := by
    simp only [mul_zero, add_zero, Finset.sum_add_distrib]
    rw [Finset.sum_comm]
    simp only [sqNorm, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, e2] at key
  exact key

private lemma kernelPower_proj_small {d m : ℕ} {h : Vec d → Vec m}
    (hh : ∀ j, kernelPower_B (openCube d) fun x => h x j)
    (hcube : ∀ᵐ x ∂cubeProb d, x ∈ openCube d)
    (h0 : ∀ j, (∫ x, h x j ∂cubeProb d) = 0)
    (h1 : ∀ i j, (∫ x, x i * h x j ∂cubeProb d) = 0) {r N : ℝ} (hr : 0 < r)
    (hr4 : r ≤ 1 / 4) (hN : 0 < N)
    (hNe : (∫ x, sqNorm (h x) ^ (1 + 2 * r) ∂cubeProb d) = N)
    {c : Vec m} {M : Fin d → Vec m}
    (hc : ∀ j, (∫ x, sqNorm (h x) ^ r * h x j ∂cubeProb d) = c j)
    (hM : ∀ i j, (∫ x, x i * (sqNorm (h x) ^ r * h x j) ∂cubeProb d) = M i j) :
    sqNorm c + 9 * ∑ i, sqNorm (M i) ≤ 960400 * r ^ 2 * N := by
  have hr1 : 0 < 1 + 2 * r := by linarith
  obtain ⟨L, hL, hLN⟩ : ∃ L : ℝ, 0 < L ∧ L ^ (1 + 2 * r) = N :=
    ⟨N ^ (1 + 2 * r)⁻¹, Real.rpow_pos_of_pos hN _, by
      rw [← Real.rpow_mul hN.le, inv_mul_cancel₀ hr1.ne', Real.rpow_one]⟩
  have hd := kernelPower_dual_value hh hcube h0 h1 hr (L ^ r) hc hM
  have hsM : 0 ≤ ∑ i, sqNorm (M i) := Finset.sum_nonneg fun i _ => sqNorm_nonneg _
  have hW : sqNorm c + ∑ i, sqNorm (fun j => 9 * M i j) = sqNorm c + 81 * ∑ i, sqNorm (M i) := by
    simp only [sqNorm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hc0 := sqNorm_nonneg c
  obtain ⟨V, hV⟩ : ∃ V, V = sqNorm c + 9 * ∑ i, sqNorm (M i) := ⟨_, rfl⟩
  have hmom := (kernelPower_moments c (fun i j => 9 * M i j) Finset.univ).2
  rw [hW] at hmom
  have hW9 : sqNorm c + 81 * ∑ i, sqNorm (M i) ≤ 9 * V := by rw [hV]; linarith
  have hV0 : 0 ≤ V := by rw [hV]; linarith
  rw [← hV] at hd ⊢
  rcases hV0.eq_or_lt with hz | hV1
  · rw [← hz]; positivity
  obtain ⟨a4, ha4⟩ : ∃ a4, a4 = ∫ x, sqNorm (kernelPower_aff c (fun i j => 9 * M i j)
    Finset.univ x) ^ 2 ∂cubeProb d := ⟨_, rfl⟩
  rw [← ha4] at hmom
  have h4 : a4 ≤ 243 * V ^ 2 := by
    have := pow_le_pow_left₀ (by linarith) hW9 2
    linarith [hmom, this, (by ring : 3 * (9 * V) ^ 2 = 243 * V ^ 2)]
  have hα := kernelPower_B.sqNorm (kernelPower_aff_B c (fun i j => 9 * M i j) Finset.univ)
  have i1 : kernelPower_I (cubeProb d) (fun x => sqNorm (kernelPower_aff c
      (fun i j => 9 * M i j) Finset.univ x) ^ 2) a4 := by
    refine ⟨?_, ha4.symm⟩
    have := (hα.mul hα).int hcube
    simpa only [pow_two] using this
  have i2 : kernelPower_I (cubeProb d) (fun x => sqNorm (h x) ^ (1 + 2 * r)) N :=
    ⟨((kernelPower_B.sqNorm hh).rpow hr1.le).int hcube, hNe⟩
  have i3 := ((((i1.mul (1 / V ^ 2)).add (kernelPower_I.const (cubeProb d) 1)).add
    (i2.mul (1 / N))).mul (4 * r)).mul (√V * √N)
  have hle := integral_mono hd.1 i3.1 fun x => by
    have hp := kernelPower_dual (D := ∑ j, kernelPower_aff c (fun i j => 9 * M i j)
      Finset.univ x j * h x j) (sqNorm_nonneg _) (sqNorm_nonneg (h x)) hV1 hL hr hr4
      (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
    rw [hLN] at hp
    refine ((le_abs_self _).trans hp).trans (le_of_eq ?_)
    show _ = √V * √N * (4 * r * (1 / V ^ 2 * _ + 1 + 1 / N * _))
    simp only [sqNorm]
    ring
  rw [hd.2, i3.2] at hle
  have k1 : 1 / V ^ 2 * a4 ≤ 243 := by
    rw [one_div, ← div_eq_inv_mul, div_le_iff₀ (by positivity)]
    exact h4
  have k2 : 1 / N * N = 1 := by field_simp
  rw [k2] at hle
  have sV : 0 < √V := Real.sqrt_pos.2 hV1
  have sN : 0 ≤ √N := Real.sqrt_nonneg N
  have eV : √V ^ 2 = V := Real.sq_sqrt hV0
  have eN : √N ^ 2 = N := Real.sq_sqrt hN.le
  have k3 : V ≤ √V * √N * (4 * r * 245) := by
    refine hle.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have k4 : √V ≤ √N * (980 * r) := by
    refine le_of_mul_le_mul_left ?_ sV
    calc √V * √V = V := by rw [← pow_two, eV]
      _ ≤ √V * √N * (4 * r * 245) := k3
      _ = √V * (√N * (980 * r)) := by ring
  calc V = √V ^ 2 := eV.symm
    _ ≤ (√N * (980 * r)) ^ 2 := pow_le_pow_left₀ sV.le k4 2
    _ = 960400 * r ^ 2 * √N ^ 2 := by ring
    _ = _ := by rw [eN]

/-! ### The main estimate -/

private lemma kernelPower_final {κ r ε N G V E W : ℝ} (hκ : 0 < κ) (hε : 0 < ε)
    (hN : 0 ≤ N) (hεκ : 16 * ε ≤ κ / 8) (hrκ : (1024 + 1920800 * κ) * r ^ 2 ≤ κ / 4)
    (h1 : N ≤ 2 * G + 2 * V) (h2 : κ * G ≤ W)
    (h3 : W ≤ (2 * ε + 128 * r ^ 2) * (4 * N) + 2 / ε * E)
    (h4 : V ≤ 960400 * r ^ 2 * N) (hE : 0 ≤ E) : N ≤ 8 / (ε * κ) * E := by
  have a1 := mul_le_mul_of_nonneg_left h1 hκ.le
  have a2 := mul_le_mul_of_nonneg_left h4 hκ.le
  have a3 := mul_le_mul_of_nonneg_right hεκ hN
  have a4 := mul_le_mul_of_nonneg_right hrκ hN
  have a5 : κ * N ≤ 3 / 8 * (κ * N) + 2 * (2 / ε * E) := by nlinarith
  have a6 : 0 ≤ 2 / ε * E := by positivity
  have a7 : κ * N ≤ 4 * (2 / ε * E) := by linarith
  have e : 8 / (ε * κ) * E = (4 * (2 / ε * E)) / κ := by field_simp; ring
  rw [e, le_div_iff₀ hκ]
  linarith

private lemma kernelPower_main {κ r ε : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hr4 : r ≤ 1 / 4)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hεκ : 16 * ε ≤ κ / 8)
    (hrκ : (1024 + 1920800 * κ) * r ^ 2 ≤ κ / 4) {d : ℕ} {Q : Measure (Four (Vec d))}
    (hQ : SpaceLaw κ d Q) {m : ℕ} {h : Vec d → Vec m}
    (hh : ∀ j, kernelPower_B (openCube d) fun x => h x j)
    (h0 : ∀ j, (∫ x, h x j ∂cubeProb d) = 0)
    (h1 : ∀ i j, (∫ x, x i * h x j ∂cubeProb d) = 0) :
    (∫ x, sqNorm (h x) ^ (1 + 2 * r) ∂cubeProb d) ≤
      8 / (ε * κ) * ∫ z, sqNorm (kernelPower_R h z) ^ (1 + 2 * r) ∂Q := by
  have := hQ.prob
  have hr1 : 0 < 1 + 2 * r := by linarith
  have hcube := kernelPower_ae_cube hQ
  have hgood := kernelPower_ae_good hQ
  have hE : 0 ≤ ∫ z, sqNorm (kernelPower_R h z) ^ (1 + 2 * r) ∂Q :=
    integral_nonneg fun z => Real.rpow_nonneg (sqNorm_nonneg _) _
  obtain ⟨N, hN⟩ : ∃ N, (∫ x, sqNorm (h x) ^ (1 + 2 * r) ∂cubeProb d) = N := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ integral_nonneg fun x => Real.rpow_nonneg (sqNorm_nonneg _) _
  rw [hN]
  rcases hN0.eq_or_lt with hz | hN1
  · rw [← hz]; positivity
  have hS := (kernelPower_B.sqNorm hh).rpow hr1.le
  have iS : Integrable (fun x => sqNorm (h x) ^ (1 + 2 * r)) (cubeProb d) := hS.int hcube
  let g : Vec d → Vec m := fun x => sqNorm (h x) ^ r • h x
  have hg (j : Fin m) : kernelPower_B (openCube d) fun x => g x j :=
    ((kernelPower_B.sqNorm hh).rpow hr.le).mul (hh j)
  let c : Vec m := fun j => ∫ x, g x j ∂cubeProb d
  let M : Fin d → Vec m := fun i j => ∫ x, x i * g x j ∂cubeProb d
  have hproj : ∀ x, affProj g x = kernelPower_aff c (fun i j => 3 * M i j) Finset.univ x :=
    fun x => rfl
  have hgap := hQ.gap_affine m g (Measurable.of_eval fun j => (hg j).1) fun j => (hg j).2
  have hsm := kernelPower_proj_small hh hcube h0 h1 hr hr4 hN1 hN (c := c) (M := M)
    (fun j => rfl) (fun i j => rfl)
  have hP := (kernelPower_moments c (fun i j => 3 * M i j) Finset.univ).1
  have hW : sqNorm c + ∑ i, sqNorm (fun j => 3 * M i j) = sqNorm c + 9 * ∑ i, sqNorm (M i) := by
    simp only [sqNorm, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hW] at hP
  have hPB : ∀ j, kernelPower_B (openCube d) fun x => affProj g x j := fun j =>
    kernelPower_aff_B c (fun i j => 3 * M i j) Finset.univ j
  have iP : Integrable (fun x => sqNorm (affProj g x)) (cubeProb d) :=
    (kernelPower_B.sqNorm hPB).int hcube
  have iG : Integrable (fun x => sqNorm (g x - affProj g x)) (cubeProb d) :=
    (kernelPower_B.sqNorm (f := fun x => g x - affProj g x)
      fun j => (hg j).sub (hPB j)).int hcube
  have sg : ∀ x, sqNorm (g x) = sqNorm (h x) ^ (1 + 2 * r) := fun x => by
    rw [kernelPower_split (sqNorm_nonneg _) hr, mul_comm]
    exact kernelPower_sq_smul _ _
  have hsplit : N ≤ 2 * (∫ x, sqNorm (g x - affProj g x) ∂cubeProb d) +
      2 * ∫ x, sqNorm (affProj g x) ∂cubeProb d := by
    have j1 : kernelPower_I (cubeProb d) (fun x => sqNorm (g x - affProj g x))
      (∫ x, sqNorm (g x - affProj g x) ∂cubeProb d) := ⟨iG, rfl⟩
    have j2 : kernelPower_I (cubeProb d) (fun x => sqNorm (affProj g x))
      (∫ x, sqNorm (affProj g x) ∂cubeProb d) := ⟨iP, rfl⟩
    have j := (j1.mul 2).add (j2.mul 2)
    rw [← j.2, ← hN]
    refine integral_mono iS j.1 fun x => ?_
    show sqNorm (h x) ^ (1 + 2 * r) ≤ _
    rw [← sg x]
    have hs := kernelPower_sq_sub (g x - affProj g x) (-affProj g x)
    have e1 : g x - affProj g x - -affProj g x = g x := by abel
    have e2 : sqNorm (-affProj g x) = sqNorm (affProj g x) := by
      simp only [sqNorm, Pi.neg_apply, neg_sq]
    rw [e1, e2] at hs
    exact hs
  have hR : (∫ z, sqNorm (g (Four.x z) + g (Four.y z) - g (Four.u z) - g (Four.v z)) ∂Q) ≤
      (2 * ε + 128 * r ^ 2) * (4 * N) +
        2 / ε * ∫ z, sqNorm (kernelPower_R h z) ^ (1 + 2 * r) ∂Q := by
    have q1 := kernelPower_push (kernelPower_px hQ) iS
    have q2 := kernelPower_push (kernelPower_py hQ) iS
    have q3 := kernelPower_push (kernelPower_pu hQ) iS
    have q4 := kernelPower_push (kernelPower_pv hQ) iS
    rw [hN] at q1 q2 q3 q4
    have q5 : kernelPower_I Q (fun z => sqNorm (kernelPower_R h z) ^ (1 + 2 * r))
      (∫ z, sqNorm (kernelPower_R h z) ^ (1 + 2 * r) ∂Q) :=
      ⟨((kernelPower_B.sqNorm (kernelPower_R_B hh)).rpow hr1.le).int hgood, rfl⟩
    have q := ((((q1.add q2).add q3).add q4).mul (2 * ε + 128 * r ^ 2)).add (q5.mul (2 / ε))
    have iL : Integrable (fun z => sqNorm (kernelPower_R g z)) Q :=
      (kernelPower_B.sqNorm (kernelPower_R_B hg)).int hgood
    have hle := integral_mono iL q.1 fun z =>
      kernelPower_point (h (Four.x z)) (h (Four.y z)) (h (Four.u z)) (h (Four.v z)) hr hr4 hε hε1
    rw [q.2] at hle
    have e : N + N + N + N = 4 * N := by ring
    rw [e] at hle
    exact hle
  exact kernelPower_final hκ hε hN0 hεκ hrκ hsplit hgap hR (hP.trans hsm) hE

/-! ### Removing the affine part -/

private lemma kernelPower_res {d m : ℕ} {f : Vec d → Vec m}
    (hf : ∀ j, kernelPower_B (openCube d) fun x => f x j)
    (hcube : ∀ᵐ x ∂cubeProb d, x ∈ openCube d) :
    (∀ j, (∫ x, (f x - affProj f x) j ∂cubeProb d) = 0) ∧
    ∀ i j, (∫ x, x i * (f x - affProj f x) j ∂cubeProb d) = 0 := by
  have a1 (j : Fin m) : kernelPower_I (cubeProb d) (fun x => f x j)
      (∫ x, f x j ∂cubeProb d) := ⟨(hf j).int hcube, rfl⟩
  have a2 (i : Fin d) (j : Fin m) : kernelPower_I (cubeProb d) (fun x => x i * f x j)
      (∫ x, x i * f x j ∂cubeProb d) := ⟨((kernelPower_coord i).mul (hf j)).int hcube, rfl⟩
  constructor
  · intro j
    have k := (a1 j).add ((kernelPower_I.const (cubeProb d) (-∫ x, f x j ∂cubeProb d)).add
      (kernelPower_I.sum Finset.univ fun i : Fin d =>
        (kernelPower_first i).mul (-(3 * ∫ x, x i * f x j ∂cubeProb d))))
    have e : (fun x : Vec d => (f x - affProj f x) j) = fun x => f x j +
        ((-∫ x, f x j ∂cubeProb d) +
          ∑ i, -(3 * ∫ x, x i * f x j ∂cubeProb d) * x i) := by
      funext x
      simp only [Pi.sub_apply, affProj, neg_mul, Finset.sum_neg_distrib]
      ring
    rw [e, k.2]
    simp
  · intro i j
    have k := (a2 i j).add (((kernelPower_first i).mul (-∫ x, f x j ∂cubeProb d)).add
      (kernelPower_I.sum Finset.univ fun k : Fin d =>
        (kernelPower_second i k).mul (-(3 * ∫ x, x k * f x j ∂cubeProb d))))
    have e : (fun x : Vec d => x i * (f x - affProj f x) j) = fun x => x i * f x j +
        ((-∫ x, f x j ∂cubeProb d) * x i +
          ∑ k, -(3 * ∫ x, x k * f x j ∂cubeProb d) * (x i * x k)) := by
      funext x
      have e1 : (∑ k, -(3 * ∫ x, x k * f x j ∂cubeProb d) * (x i * x k)) =
          -(x i * ∑ k, 3 * (∫ x, x k * f x j ∂cubeProb d) * x k) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [e1]
      simp only [Pi.sub_apply, affProj]
      ring
    rw [e, k.2]
    simp only [mul_zero, zero_add, mul_ite, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

private lemma kernelPower_D_eq {d m : ℕ} (f : Vec d → Vec m) (z : Four (Vec d)) :
    kernelPower_D (fun x => f x - affProj f x) z = kernelPower_D f z := by
  have hA : affProj f (Four.x z) + affProj f (Four.y z) -
      (2 : ℝ) • affProj f ((1 / 2 : ℝ) • (Four.x z + Four.y z)) = 0 := by
    funext j
    simp only [affProj, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    have e : (∑ i, 3 * (∫ y, y i * f y j ∂cubeProb d) *
        (1 / 2 * (Four.x z i + Four.y z i))) =
        1 / 2 * ((∑ i, 3 * (∫ y, y i * f y j ∂cubeProb d) * Four.x z i) +
          ∑ i, 3 * (∫ y, y i * f y j ∂cubeProb d) * Four.y z i) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e]
    ring
  have e : kernelPower_D (fun x => f x - affProj f x) z = kernelPower_D f z -
      (affProj f (Four.x z) + affProj f (Four.y z) -
        (2 : ℝ) • affProj f ((1 / 2 : ℝ) • (Four.x z + Four.y z))) := by
    unfold kernelPower_D
    module
  rw [e, hA, sub_zero]

/-- The gap persists for exponents slightly above two. For `f` with `Πf = 0` one tests the
operator `I + T - 2S` against `|f|^(p-2) f` and compares with the quadratic form at
`|f|^((p-2)/2) f`. The error is at most a constant times `(p-2)²`. -/
theorem spaceLaw_affine {κ : ℝ} (hκ : 0 < κ) : ∃ p₀ C : ℝ, 2 < p₀ ∧ p₀ ≤ 3 ∧ 0 < C ∧
    ∀ (d : ℕ) (Q : Measure (Four (Vec d))), SpaceLaw κ d Q →
    ∀ (m : ℕ) (f : Vec d → Vec m), Measurable f → (∀ j, BoundedOnCube fun x => f x j) →
    ∀ p : ℝ, p = 2 ∨ p = p₀ →
      (∫ x, sqNorm (f x - affProj f x) ^ (p / 2) ∂cubeProb d) ≤
        C * ∫ z, sqNorm (f z.x + f z.y - (2 : ℝ) • f ((1 / 2 : ℝ) • (z.x + z.y))) ^ (p / 2) ∂Q := by
  obtain ⟨ε, hε, hε1, hεκ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 16 * ε ≤ κ / 8 := by
    refine ⟨min 1 (κ / 128), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
    linarith [min_le_right 1 (κ / 128)]
  have hA : 0 < 1024 + 1920800 * κ := by positivity
  obtain ⟨r, hr, hr4, hrκ⟩ : ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧
      (1024 + 1920800 * κ) * r ^ 2 ≤ κ / 4 := by
    refine ⟨min (1 / 4) (κ / 4 / (1024 + 1920800 * κ)), lt_min (by norm_num) (by positivity),
      min_le_left _ _, ?_⟩
    have h1 := min_le_left (1 / 4 : ℝ) (κ / 4 / (1024 + 1920800 * κ))
    have h2 := min_le_right (1 / 4 : ℝ) (κ / 4 / (1024 + 1920800 * κ))
    have h3 : 0 < min (1 / 4 : ℝ) (κ / 4 / (1024 + 1920800 * κ)) :=
      lt_min (by norm_num) (by positivity)
    generalize min (1 / 4 : ℝ) (κ / 4 / (1024 + 1920800 * κ)) = t at h1 h2 h3
    rw [le_div_iff₀ hA] at h2
    have h4 : t ^ 2 ≤ t := by nlinarith
    have := mul_le_mul_of_nonneg_left h4 hA.le
    linarith
  refine ⟨2 + 4 * r, 128 / (ε * κ), by linarith, by linarith, by positivity, ?_⟩
  intro d Q hQ m f hf hb p hp
  have := hQ.prob
  have hfB (j : Fin m) : kernelPower_B (openCube d) fun x => f x j :=
    ⟨(measurable_pi_apply j).comp hf, hb j⟩
  have hcube := kernelPower_ae_cube hQ
  have hhB (j : Fin m) : kernelPower_B (openCube d) fun x => (f x - affProj f x) j :=
    (hfB j).sub (kernelPower_aff_B (fun j => ∫ y, f y j ∂cubeProb d)
      (fun i j => 3 * ∫ y, y i * f y j ∂cubeProb d) Finset.univ j)
  obtain ⟨h0, h1⟩ := kernelPower_res hfB hcube
  have hDD : ∀ e : ℝ, (∫ z, sqNorm (kernelPower_D (fun x => f x - affProj f x) z) ^ e ∂Q) =
      ∫ z : Four (Vec d), sqNorm (f z.x + f z.y -
        (2 : ℝ) • f ((1 / 2 : ℝ) • (z.x + z.y))) ^ e ∂Q := fun e => by
    simp only [kernelPower_D_eq]
    rfl
  have hεκ0 : 0 < ε * κ := mul_pos hε hκ
  rcases hp with rfl | rfl
  · rw [show (2 : ℝ) / 2 = 1 by norm_num, ← hDD 1]
    have hm := kernelPower_mid hQ hhB (e := 1) (by norm_num) (by norm_num)
    have hD0 : 0 ≤ ∫ z, sqNorm (kernelPower_D (fun x => f x - affProj f x) z) ^ (1 : ℝ) ∂Q :=
      integral_nonneg fun z => Real.rpow_nonneg (sqNorm_nonneg _) _
    have hp0 : ∀ x, affProj (fun x => f x - affProj f x) x = 0 := fun x => by
      funext j
      simp only [affProj] at h0 h1 ⊢
      simp only [h0, h1]
      simp
    have hgap := hQ.gap_affine m (fun x => f x - affProj f x)
      (Measurable.of_eval fun j => (hhB j).1) fun j => (hhB j).2
    simp only [hp0, sub_zero] at hgap
    have hgap' : κ * (∫ x, sqNorm (f x - affProj f x) ^ (1 : ℝ) ∂cubeProb d) ≤
        ∫ z, sqNorm (kernelPower_R (fun x => f x - affProj f x) z) ^ (1 : ℝ) ∂Q := by
      simp only [Real.rpow_one]
      exact hgap
    have h2 := hgap'.trans hm
    generalize (∫ z, sqNorm (kernelPower_D (fun x => f x - affProj f x) z) ^ (1 : ℝ) ∂Q) = E at *
    have e : 128 / (ε * κ) * E = 128 * E / ε / κ := by field_simp
    rw [e, le_div_iff₀ hκ, le_div_iff₀ hε]
    generalize (∫ x, sqNorm (f x - affProj f x) ^ (1 : ℝ) ∂cubeProb d) = N at *
    have h3 := mul_le_mul_of_nonneg_right h2 hε.le
    have h4 := mul_le_mul_of_nonneg_left hε1 (by positivity : 0 ≤ 16 * E)
    linarith
  · rw [show (2 + 4 * r) / 2 = 1 + 2 * r by ring, ← hDD (1 + 2 * r)]
    have hm := kernelPower_mid hQ hhB (e := 1 + 2 * r) (by linarith) (by linarith)
    have hmain := kernelPower_main hκ hr hr4 hε hε1 hεκ hrκ hQ hhB h0 h1
    refine hmain.trans ((mul_le_mul_of_nonneg_left hm (by positivity)).trans (le_of_eq ?_))
    ring

end CubeMarginal
