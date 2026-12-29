-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.TvBasic
public import CubeMarginal.Core.MatrixLogFirst
public import CubeMarginal.Core.MatrixLogContinuous
public import CubeMarginal.Core.MatrixLogSecond

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

private def boxAlign_rect {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m) (c : Vec m) : Set (Vec m) :=
  (fun x => T x + c) '' cube m

private lemma boxAlign_unif_nonneg {m : ℕ} (B : Set (Vec m)) (x : Vec m) :
    0 ≤ unif B x := by
  by_cases hx : x ∈ B
  · simp only [unif, indicator_of_mem hx]
    positivity
  · simp [unif, hx]

private lemma boxAlign_integrable {m : ℕ} {B : Set (Vec m)} (hB : ConvexBody B)
    {f : Vec m → ℝ} (hf : Continuous f) :
    Integrable (fun x => f x * unif B x) := by
  have he : (fun x => f x * unif B x) =
      B.indicator (fun x => f x * (volume.real B)⁻¹) := by
    funext x
    by_cases hx : x ∈ B <;> simp [unif, hx]
  rw [he]
  have hi : IntegrableOn (fun x => f x * (volume.real B)⁻¹) B volume :=
    (show Continuous (fun x => f x * (volume.real B)⁻¹) from
      hf.mul continuous_const).continuousOn.integrableOn_compact hB.compact
  exact (integrable_indicator_iff hB.compact.measurableSet).mpr hi

private lemma boxAlign_coord {m : ℕ} (x : Vec m) (i : Fin m) :
    |x i| ≤ eLen x := by
  have h : (x i) ^ 2 ≤ sqNorm x := by
    unfold sqNorm
    exact Finset.single_le_sum (f := fun j => x j ^ 2)
      (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  simpa [eLen, Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h

private lemma boxAlign_norm_le {m : ℕ} (x : Vec m) : ‖x‖ ≤ eLen x := by
  apply (pi_norm_le_iff_of_nonneg (show 0 ≤ eLen x from Real.sqrt_nonneg _)).2
  intro i
  simpa [Real.norm_eq_abs] using boxAlign_coord x i

private lemma boxAlign_length {n : ℕ} (x : Vec n) {b : ℝ} (hb : 0 ≤ b)
    (hx : ∀ i, |x i| ≤ b) : eLen x ≤ Real.sqrt n * b := by
  have hs : sqNorm x ≤ (n : ℝ) * b ^ 2 := by
    calc
      sqNorm x ≤ ∑ _i : Fin n, b ^ 2 := by
        unfold sqNorm
        apply Finset.sum_le_sum
        intro i _
        exact sq_le_sq' (abs_le.mp (hx i)).1 (abs_le.mp (hx i)).2
      _ = (n : ℝ) * b ^ 2 := by simp
  calc
    eLen x ≤ Real.sqrt ((n : ℝ) * b ^ 2) := Real.sqrt_le_sqrt hs
    _ = Real.sqrt n * b := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hb]

private lemma boxAlign_ball {m : ℕ} {r : ℝ} (hr : 0 < r) :
    ConvexBody {x : Vec m | ∀ i, |x i| ≤ r} := by
  have he : {x : Vec m | ∀ i, |x i| ≤ r} =
      Metric.closedBall (0 : Vec m) r := by
    ext x
    simp only [mem_setOf_eq, Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg hr.le, Real.norm_eq_abs]
  rw [he]
  refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, ⟨0, ?_⟩⟩
  exact mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ hr)

private lemma boxAlign_cube (m : ℕ) : ConvexBody (cube m) :=
  boxAlign_ball (by norm_num : (0 : ℝ) < 1)

private lemma boxAlign_std_one (m : ℕ) : ConvexBody (stdCube (1 : Mat m)) := by
  have he : (fun x : Vec m => (1 : Mat m).mulVec x) = id := by
    funext x
    simp
  rw [stdCube, he, image_id]
  exact boxAlign_ball (by positivity)

private lemma boxAlign_rect_body {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m) (c : Vec m) :
    ConvexBody (boxAlign_rect T c) := by
  have hQ := boxAlign_cube m
  let e : Vec m ≃ₜ Vec m :=
    T.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight c)
  have he : boxAlign_rect T c = e '' cube m := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [he]
    exact hQ.compact.image e.continuous
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hQ.convex hx hy ha hb hab, ?_⟩
    change T (a • x + b • y) + c = a • (T x + c) + b • (T y + c)
    rw [map_add, map_smul, map_smul, smul_add, smul_add,
      add_add_add_comm (a • T x) (a • c), ← add_smul, hab, one_smul]
  · rw [he]
    apply (hQ.interior_nonempty.image e).mono
    exact interior_maximal (Set.image_mono interior_subset) (e.isOpenMap _ isOpen_interior)

private lemma boxAlign_dist_nonneg {m : ℕ} (B : Set (Vec m)) : 0 ≤ boxDist B := by
  letI : Nonempty (Vec m ≃ₗ[ℝ] Vec m) := ⟨LinearEquiv.refl ℝ _⟩
  unfold boxDist
  exact le_ciInf fun _ => tv_nonneg _ _

private lemma boxAlign_approx {m : ℕ} (B : Set (Vec m)) {b : ℝ}
    (hb : boxDist B < b) :
    ∃ T : Vec m ≃ₗ[ℝ] Vec m,
      tv (unif (boxAlign_rect T (mean (unif B)))) (unif B) < b := by
  letI : Nonempty (Vec m ≃ₗ[ℝ] Vec m) := ⟨LinearEquiv.refl ℝ _⟩
  by_contra! h
  apply (not_le.mpr hb)
  unfold boxDist
  apply le_ciInf
  intro T
  rw [tv_comm]
  exact h T

private lemma boxAlign_scaled_volume {m : ℕ} (K : Set (Vec m)) (z : Vec m)
    {r : ℝ} (hr : 0 < r) :
    volume.real ((fun x => r • x + z) '' K) = r ^ m * volume.real K := by
  have he : (fun x => r • x + z) '' K =
      (fun x => x + -z) ⁻¹' (r • K) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change r • y + z + -z ∈ r • K
      rw [add_assoc, add_neg_cancel, add_zero]
      exact ⟨y, hy, rfl⟩
    · intro hx
      change x + -z ∈ r • K at hx
      obtain ⟨y, hy, hey⟩ := hx
      refine ⟨y, hy, ?_⟩
      change r • y = x + -z at hey
      change r • y + z = x
      rw [hey, add_assoc, neg_add_cancel, add_zero]
  rw [he, Measure.real, measure_preimage_add_right, Measure.addHaar_smul]
  simp [Measure.real, Vec, abs_of_pos hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal, hr.le, pow_nonneg hr.le]

private lemma boxAlign_patch {m : ℕ} {K : Set (Vec m)} (hK : ConvexBody K)
    {r : ℝ} (hr : 0 < r) (z : Vec m) (b : ℝ) {f : Vec m → ℝ}
    (hf : Integrable f) (hf0 : ∀ x, 0 ≤ f x)
    (hpatch : ∀ x ∈ K, b * (volume.real K)⁻¹ ≤ f (r • x + z)) :
    b * r ^ m ≤ ∫ x, f x := by
  let D := (fun x => r • x + z) '' K
  let u := b * (volume.real K)⁻¹
  have hD : IsCompact D := hK.compact.image (by fun_prop)
  have hi : IntegrableOn (fun _ : Vec m => u) D volume :=
    integrableOn_const hD.measure_lt_top.ne
  have hle : (∫ x, D.indicator (fun _ => u) x) ≤ ∫ x, f x := by
    apply integral_mono ((integrable_indicator_iff hD.measurableSet).mpr hi) hf
    intro x
    by_cases hx : x ∈ D
    · rw [indicator_of_mem hx]
      obtain ⟨y, hy, rfl⟩ := hx
      exact hpatch y hy
    · rw [indicator_of_notMem hx]
      exact hf0 x
  have hv : volume.real D = r ^ m * volume.real K :=
    boxAlign_scaled_volume K z hr
  rw [integral_indicator hD.measurableSet, setIntegral_const, smul_eq_mul, hv] at hle
  have hpos := (unif_facts hK).1
  calc
    b * r ^ m = r ^ m * volume.real K * u := by
      dsimp [u]
      field_simp
    _ ≤ ∫ x, f x := hle

private lemma boxAlign_overlap_side {m : ℕ} {A B : Set (Vec m)}
    (hA : ConvexBody A) (hB : ConvexBody B)
    (hv : volume.real B ≤ volume.real A) {r : ℝ} (hr : 0 < r) (z : Vec m)
    (hi : ∀ x ∈ A, r • x + z ∈ A ∧ r • x + z ∈ B) :
    tv (unif A) (unif B) ≤ 1 - r ^ m := by
  obtain ⟨_, _, hAi, hAm⟩ := unif_facts hA
  obtain ⟨hBv, _, hBi, hBm⟩ := unif_facts hB
  have hinv : (volume.real A)⁻¹ ≤ (volume.real B)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le hBv hv
  let f := fun x => unif A x + unif B x - |unif A x - unif B x|
  have hf : Integrable f := (hAi.add hBi).sub (hAi.sub hBi).abs
  have hf0 : ∀ x, 0 ≤ f x := by
    intro x
    dsimp [f]
    have ha := boxAlign_unif_nonneg A x
    have hb := boxAlign_unif_nonneg B x
    exact sub_nonneg.mpr (abs_le.mpr ⟨by linarith, by linarith⟩)
  have hp : 2 * r ^ m ≤ ∫ x, f x := by
    apply boxAlign_patch hA hr z 2 hf hf0
    intro x hx
    obtain ⟨ha, hb⟩ := hi x hx
    dsimp [f]
    rw [unif, unif, indicator_of_mem ha, indicator_of_mem hb,
      abs_of_nonpos (sub_nonpos.mpr hinv)]
    exact le_of_eq (by ring)
  dsimp [f] at hp
  have hsum : Integrable (fun x => unif A x + unif B x) := hAi.add hBi
  have habs : Integrable (fun x => |unif A x - unif B x|) := (hAi.sub hBi).abs
  rw [integral_sub hsum habs, integral_add hAi hBi, hAm, hBm] at hp
  unfold tv
  linarith

private lemma boxAlign_overlap {m : ℕ} {A B : Set (Vec m)}
    (hA : ConvexBody A) (hB : ConvexBody B)
    {r : ℝ} (hr : 0 < r) (z w : Vec m)
    (hAB : ∀ x ∈ A, r • x + z ∈ A ∧ r • x + z ∈ B)
    (hBA : ∀ x ∈ B, r • x + w ∈ B ∧ r • x + w ∈ A) :
    tv (unif A) (unif B) ≤ (m : ℝ) * (1 - r) := by
  have hp : ∀ n : ℕ, 1 - (n : ℝ) * (1 - r) ≤ r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      nlinarith [mul_le_mul_of_nonneg_right ih hr.le,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg (1 - r))]
  have ht : tv (unif A) (unif B) ≤ 1 - r ^ m := by
    rcases le_total (volume.real B) (volume.real A) with h | h
    · exact boxAlign_overlap_side hA hB h hr z hAB
    · rw [tv_comm]
      exact boxAlign_overlap_side hB hA h hr w hBA
  linarith [hp m]

private lemma boxAlign_compare {m : ℕ} {B K : Set (Vec m)}
    (hB : ConvexBody B) (hK : ConvexBody K)
    (f g : Vec m → ℝ) (hf : Continuous f) (hg : Continuous g)
    {M D : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D)
    (hbound : ∀ x ∈ B ∪ K, |f x| ≤ M)
    (hdiff : ∀ x ∈ K, |g x - f x| ≤ D) :
    |(∫ x, g x * unif K x) - (∫ x, f x * unif B x)| ≤
      M * (2 * tv (unif K) (unif B)) + D := by
  have hi := boxAlign_integrable hB hf
  have hj := boxAlign_integrable hK hg
  have hBi := (unif_facts hB).2.2.1
  have hKi := (unif_facts hK).2.2.1
  have hKm := (unif_facts hK).2.2.2
  have hpoint (x : Vec m) :
      |g x * unif K x - f x * unif B x| ≤
        M * |unif K x - unif B x| + D * unif K x := by
    have h₁ : |f x * (unif K x - unif B x)| ≤ M * |unif K x - unif B x| := by
      by_cases hx : x ∈ B ∪ K
      · rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hbound x hx) (abs_nonneg _)
      · simp only [mem_union, not_or] at hx
        simp [unif, hx.1, hx.2]
    have h₂ : |(g x - f x) * unif K x| ≤ D * unif K x := by
      by_cases hx : x ∈ K
      · rw [abs_mul, abs_of_nonneg (boxAlign_unif_nonneg K x)]
        exact mul_le_mul_of_nonneg_right (hdiff x hx) (boxAlign_unif_nonneg K x)
      · simp [unif, hx]
    rw [show g x * unif K x - f x * unif B x =
      f x * (unif K x - unif B x) + (g x - f x) * unif K x by ring]
    exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
  calc
    _ = |∫ x, (g x * unif K x - f x * unif B x)| := by
      rw [integral_sub hj hi]
    _ ≤ ∫ x, |g x * unif K x - f x * unif B x| := by
      simp only [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ x, M * |unif K x - unif B x| + D * unif K x := by
      exact integral_mono (hj.sub hi).abs
        (((hKi.sub hBi).abs.const_mul M).add (hKi.const_mul D)) hpoint
    _ = M * (2 * tv (unif K) (unif B)) + D := by
      have hiM : Integrable (fun x => M * |unif K x - unif B x|) :=
        (hKi.sub hBi).abs.const_mul M
      have hiD : Integrable (fun x => D * unif K x) := hKi.const_mul D
      rw [integral_add hiM hiD, integral_const_mul, integral_const_mul, hKm, tv]
      ring

private lemma boxAlign_same_moment {m : ℕ} {B K : Set (Vec m)}
    (hB : ConvexBody B) (hK : ConvexBody K)
    (f : Vec m → ℝ) (hf : Continuous f)
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x ∈ B ∪ K, |f x| ≤ M) :
    |(∫ x, f x * unif K x) - (∫ x, f x * unif B x)| ≤
      M * (2 * tv (unif K) (unif B)) := by
  simpa using boxAlign_compare hB hK f f hf hf hM (le_refl (0 : ℝ))
    hbound (by simp)

private lemma boxAlign_radius {m : ℕ} {B K : Set (Vec m)}
    (hB : ConvexBody B) (hK : ConvexBody K)
    (hv : ∀ i, cov (unif B) i i ≤ 5)
    {R : ℝ} (hR : 1 ≤ R) (hRp : 16 ≤ R * (1 / 4 : ℝ) ^ m)
    (ht : tv (unif K) (unif B) ≤ (1 / 4 : ℝ) ^ m / 4) :
    ∀ x ∈ K, ∀ i, |x i - mean (unif B) i| ≤ 2 * R := by
  intro y hy i
  let c := mean (unif B) i
  obtain ⟨x, hx, hmax⟩ := hK.compact.exists_isMaxOn
    (show K.Nonempty from ⟨y, hy⟩)
    (show ContinuousOn (fun z : Vec m => |z i - c|) K by fun_prop)
  have hR0 : 0 ≤ R := by linarith
  have hmain : |x i - c| ≤ 2 * R := by
    by_contra! hbig
    let q := fun z : Vec m => (z i - c) * (z i - c)
    let f := fun z => R * |unif K z - unif B z| + q z * unif B z
    have hKi := (unif_facts hK).2.2.1
    have hBi := (unif_facts hB).2.2.1
    have hq : Integrable (fun z => q z * unif B z) :=
      boxAlign_integrable hB (by unfold q; fun_prop)
    have hf : Integrable f := ((hKi.sub hBi).abs.const_mul R).add hq
    have hf0 : ∀ z, 0 ≤ f z := by
      intro z
      exact add_nonneg (mul_nonneg hR0 (abs_nonneg _))
        (mul_nonneg (mul_self_nonneg _) (boxAlign_unif_nonneg B z))
    have hp : R * (1 / 4 : ℝ) ^ m ≤ ∫ z, f z := by
      apply boxAlign_patch hK (by norm_num : (0 : ℝ) < 1 / 4)
        ((3 / 4 : ℝ) • x) R hf hf0
      intro w hw
      let z := (1 / 4 : ℝ) • w + (3 / 4 : ℝ) • x
      have hz : z ∈ K := hK.convex hw hx (by norm_num) (by norm_num) (by norm_num)
      have hw' : |w i - c| ≤ |x i - c| := hmax hw
      have hz' : R ≤ |z i - c| := by
        change R ≤ |(1 / 4 : ℝ) * w i + (3 / 4 : ℝ) * x i - c|
        rcases le_total 0 (x i - c) with hs | hs
        · rw [abs_of_nonneg hs] at hw' hbig
          apply le_trans _ (le_abs_self _)
          linarith [(abs_le.mp hw').1]
        · rw [abs_of_nonpos hs] at hw' hbig
          apply le_trans _ (neg_le_abs _)
          linarith [(abs_le.mp hw').2]
      have hq' : R ≤ q z := by
        have hs := mul_self_le_mul_self hR0 hz'
        rw [← sq, ← sq, sq_abs] at hs
        dsimp [q]
        nlinarith
      have h₁ := mul_le_mul_of_nonneg_left
        (le_abs_self (unif K z - unif B z)) hR0
      have h₂ := mul_le_mul_of_nonneg_right hq' (boxAlign_unif_nonneg B z)
      change R * (volume.real K)⁻¹ ≤ f z
      have he : unif K z = (volume.real K)⁻¹ := by simp [unif, hz]
      rw [← he]
      dsimp [f]
      linarith
    dsimp [f] at hp
    have hiR : Integrable (fun z => R * |unif K z - unif B z|) :=
      (hKi.sub hBi).abs.const_mul R
    rw [integral_add hiR hq, integral_const_mul] at hp
    have hv' : (∫ z, q z * unif B z) ≤ 5 := hv i
    unfold tv at ht
    nlinarith [mul_le_mul_of_nonneg_left ht hR0]
  exact le_trans (show |y i - c| ≤ |x i - c| from hmax hy) hmain

private lemma boxAlign_prod {ι : Type} [DecidableEq ι] (s : Finset ι)
    (u v : ι → ℝ) {R e : ℝ} (hR : 1 ≤ R) (he : 0 ≤ e)
    (hu : ∀ i, |u i| ≤ R) (hv : ∀ i, |v i| ≤ R)
    (hd : ∀ i, |v i - u i| ≤ e) :
    |∏ i ∈ s, u i| ≤ R ^ s.card ∧
      |(∏ i ∈ s, v i) - ∏ i ∈ s, u i| ≤ (s.card : ℝ) * R ^ s.card * e := by
  have hR0 : 0 ≤ R := by linarith
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha,
      Nat.cast_succ, pow_succ]
    constructor
    · rw [abs_mul, mul_comm (R ^ s.card) R]
      exact mul_le_mul (hu a) ih.1 (abs_nonneg _) hR0
    · let U := ∏ i ∈ s, u i
      let V := ∏ i ∈ s, v i
      change |v a * V - u a * U| ≤ _
      rw [show v a * V - u a * U = v a * (V - U) + (v a - u a) * U by ring]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_mul]
      have h₁ : |v a| * |V - U| ≤ R * ((s.card : ℝ) * R ^ s.card * e) :=
        mul_le_mul (hv a) ih.2 (abs_nonneg _) hR0
      have h₂ : |v a - u a| * |U| ≤ e * R ^ s.card :=
        mul_le_mul (hd a) ih.1 (abs_nonneg _) he
      apply (add_le_add h₁ h₂).trans
      nlinarith [mul_le_mul_of_nonneg_right hR
        (mul_nonneg he (pow_nonneg hR0 s.card))]

private def boxAlign_fourthFactor (m : ℕ) (M : ℝ) : ℝ :=
  Real.sqrt (↑(m ^ 4) : ℝ) * (2 * (4 * M) ^ 4 + 4 * (4 * M) ^ 4 * (2 * M))

private lemma boxAlign_fourth_close {m : ℕ} {B K : Set (Vec m)}
    (hB : ConvexBody B) (hK : ConvexBody K)
    {M : ℝ} (hM : 1 ≤ M)
    (hb : ∀ x ∈ B, ∀ i, |x i| ≤ M)
    (hk : ∀ x ∈ K, ∀ i, |x i| ≤ M)
    (hc : eLen (mean (unif B)) ≤ 1) :
    eLen (fourth K - fourth B) ≤
      boxAlign_fourthFactor m M * tv (unif K) (unif B) := by
  let t := tv (unif K) (unif B)
  have ht : 0 ≤ t := tv_nonneg _ _
  have ht1 : t ≤ 1 := tv_unif_le_one hK hB
  have hM0 : 0 ≤ M := by linarith
  have hbound : ∀ x ∈ B ∪ K, ∀ i, |x i| ≤ M := by
    intro x hx
    rcases hx with hx | hx
    · exact hb x hx
    · exact hk x hx
  have hmean (i : Fin m) :
      |mean (unif K) i - mean (unif B) i| ≤ M * (2 * t) := by
    exact boxAlign_same_moment hB hK (fun x => x i) (by fun_prop) hM0
      (fun x hx => hbound x hx i)
  have hcB (i : Fin m) : |mean (unif B) i| ≤ 1 :=
    (boxAlign_coord _ i).trans hc
  have hcK (i : Fin m) : |mean (unif K) i| ≤ 3 * M := by
    have h := abs_add_le (mean (unif K) i - mean (unif B) i) (mean (unif B) i)
    rw [sub_add_cancel] at h
    nlinarith [hmean i, hcB i, mul_le_mul_of_nonneg_left ht1 hM0]
  let F := (4 * M) ^ 4
  let D := 4 * F * (M * (2 * t))
  have hF : 0 ≤ F := by unfold F; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hcoord (p : Fin (m ^ 4)) :
      |(fourth K - fourth B) p| ≤ F * (2 * t) + D := by
    let j : Fin 4 → Fin m := finFunctionFinEquiv.symm p
    let f := fun x : Vec m => ∏ i : Fin 4, (x (j i) - mean (unif B) (j i))
    let g := fun x : Vec m => ∏ i : Fin 4, (x (j i) - mean (unif K) (j i))
    have hu (x : Vec m) (hx : x ∈ B ∪ K) (i : Fin 4) :
        |x (j i) - mean (unif B) (j i)| ≤ 4 * M := by
      apply (abs_sub _ _).trans
      linarith [hbound x hx (j i), hcB (j i)]
    have hv (x : Vec m) (hx : x ∈ B ∪ K) (i : Fin 4) :
        |x (j i) - mean (unif K) (j i)| ≤ 4 * M := by
      apply (abs_sub _ _).trans
      linarith [hbound x hx (j i), hcK (j i)]
    have hd (x : Vec m) (i : Fin 4) :
        |(x (j i) - mean (unif K) (j i)) -
          (x (j i) - mean (unif B) (j i))| ≤ M * (2 * t) := by
      rw [show (x (j i) - mean (unif K) (j i)) -
          (x (j i) - mean (unif B) (j i)) =
            -(mean (unif K) (j i) - mean (unif B) (j i)) by ring, abs_neg]
      exact hmean (j i)
    have hp (x : Vec m) (hx : x ∈ B ∪ K) :
        |f x| ≤ F ∧ |g x - f x| ≤ D := by
      have h := boxAlign_prod Finset.univ
        (fun i : Fin 4 => x (j i) - mean (unif B) (j i))
        (fun i : Fin 4 => x (j i) - mean (unif K) (j i))
        (R := 4 * M) (e := M * (2 * t))
        (by linarith) (by positivity) (hu x hx) (hv x hx) (hd x)
      simpa [f, g, F, D] using h
    exact boxAlign_compare hB hK f g (by unfold f; fun_prop) (by unfold g; fun_prop)
      hF hD (fun x hx => (hp x hx).1)
      (fun x hx => (hp x (Or.inr hx)).2)
  calc
    eLen (fourth K - fourth B) ≤
        Real.sqrt (↑(m ^ 4) : ℝ) * (F * (2 * t) + D) :=
      boxAlign_length _ (by positivity) hcoord
    _ = boxAlign_fourthFactor m M * tv (unif K) (unif B) := by
      unfold boxAlign_fourthFactor
      dsimp [D, F, t]
      ring

private lemma boxAlign_integral_sum {m : ℕ} (s : Finset (Fin m))
    (f : Fin m → Vec m → ℝ) (hf : ∀ i, Integrable (f i)) :
    Integrable (fun x => ∑ i ∈ s, f i x) ∧
      (∫ x, ∑ i ∈ s, f i x) = ∑ i ∈ s, ∫ x, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨(hf i).add ih.1, by rw [integral_add (hf i) ih.1, ih.2]⟩

private lemma boxAlign_bilinear {m : ℕ} {B : Set (Vec m)} (hB : ConvexBody B)
    (f : Fin m → Vec m → ℝ) (hf : ∀ i, Continuous (f i)) (u v : Vec m) :
    (∫ x, (∑ i, u i * f i x) * (∑ j, v j * f j x) * unif B x) =
      ∑ i, ∑ j, u i * (∫ x, f i x * f j x * unif B x) * v j := by
  let F := fun (i j : Fin m) (x : Vec m) =>
    u i * (f i x * f j x * unif B x) * v j
  have hi (i j : Fin m) : Integrable (F i j) :=
    ((boxAlign_integrable hB ((hf i).mul (hf j))).const_mul (u i)).mul_const (v j)
  have he (x : Vec m) :
      (∑ i, u i * f i x) * (∑ j, v j * f j x) * unif B x =
        ∑ i, ∑ j, F i j x := by
    rw [Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold F
    ring
  simp_rw [he]
  have hrow (i : Fin m) := boxAlign_integral_sum Finset.univ (F i) (hi i)
  rw [(boxAlign_integral_sum Finset.univ
    (fun i x => ∑ j, F i j x) (fun i => (hrow i).1)).2]
  apply Finset.sum_congr rfl
  intro i _
  rw [(hrow i).2]
  apply Finset.sum_congr rfl
  intro j _
  unfold F
  rw [integral_mul_const, integral_const_mul]

private lemma boxAlign_cov_positive {m : ℕ} {B : Set (Vec m)} (hB : ConvexBody B)
    (v : Vec m) (hv : 0 < sqNorm v) : 0 < quad (cov (unif B)) v := by
  let c := mean (unif B)
  let l := fun x : Vec m => ∑ i, v i * (x i - c i)
  have hl : Continuous l := by unfold l; fun_prop
  have he : quad (cov (unif B)) v = ∫ x, l x * l x * unif B x := by
    exact (boxAlign_bilinear hB (fun i x => x i - c i)
      (by intro i; fun_prop) v v).symm
  obtain ⟨y, hy⟩ := hB.interior_nonempty
  have hyB : y ∈ B := interior_subset hy
  obtain ⟨x, hx, hmax⟩ := hB.compact.exists_isMaxOn
    (show B.Nonempty from ⟨y, hyB⟩) hl.abs.continuousOn
  have hpos : 0 < |l x| := by
    by_contra! hn
    have hz (w : Vec m) (hw : w ∈ B) : l w = 0 :=
      abs_nonpos_iff.mp ((show |l w| ≤ |l x| from hmax hw).trans hn)
    have hcont : Continuous (fun t : ℝ => t • v + y) := by fun_prop
    have hmem : (fun t : ℝ => t • v + y) ⁻¹' B ∈ 𝓝 (0 : ℝ) := by
      apply hcont.tendsto 0
      simpa using mem_interior_iff_mem_nhds.mp hy
    obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp hmem
    have hhalf : (r / 2) • v + y ∈ B := by
      apply hrB
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < r / 2)]
      linarith
    have hshift : l ((r / 2) • v + y) = r / 2 * sqNorm v + l y := by
      unfold l sqNorm
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hz _ hhalf, hz _ hyB] at hshift
    linarith [mul_pos (show 0 < r / 2 by positivity) hv]
  let b := (|l x| / 2) ^ 2
  have hb : 0 < b := by unfold b; positivity
  have hi : Integrable (fun w => l w * l w * unif B w) :=
    boxAlign_integrable hB (hl.mul hl)
  have hnonneg (w : Vec m) : 0 ≤ l w * l w * unif B w :=
    mul_nonneg (mul_self_nonneg _) (boxAlign_unif_nonneg B w)
  rw [he]
  apply lt_of_lt_of_le (mul_pos hb
    (pow_pos (by norm_num : (0 : ℝ) < 1 / 4) m))
  apply boxAlign_patch hB (by norm_num : (0 : ℝ) < 1 / 4)
    ((3 / 4 : ℝ) • x) b hi hnonneg
  intro w hw
  let z := (1 / 4 : ℝ) • w + (3 / 4 : ℝ) • x
  have hz : z ∈ B := hB.convex hw hx (by norm_num) (by norm_num) (by norm_num)
  have hw' : |l w| ≤ |l x| := hmax hw
  have hez : l z = 1 / 4 * l w + 3 / 4 * l x := by
    unfold l
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change v i * (1 / 4 * w i + 3 / 4 * x i - c i) = _
    ring
  have hlz : |l x| / 2 ≤ |l z| := by
    rw [hez]
    rcases le_total 0 (l x) with hs | hs
    · rw [abs_of_nonneg hs] at hw' ⊢
      apply le_trans _ (le_abs_self _)
      linarith [(abs_le.mp hw').1]
    · rw [abs_of_nonpos hs] at hw' ⊢
      apply le_trans _ (neg_le_abs _)
      linarith [(abs_le.mp hw').2]
  have hsq : b ≤ l z * l z := by
    have h := mul_self_le_mul_self (by positivity : 0 ≤ |l x| / 2) hlz
    rw [← sq, ← sq, sq_abs] at h
    simpa only [b, sq] using h
  change b * (volume.real B)⁻¹ ≤ l z * l z * unif B z
  rw [show unif B z = (volume.real B)⁻¹ by simp [unif, hz]]
  exact mul_le_mul_of_nonneg_right hsq (by positivity)

private lemma boxAlign_spectral {m : ℕ} (A : Mat m) (hA : A.IsHermitian) :
    ∃ (Q : Mat m) (d : Vec m),
      Q.transpose * Q = 1 ∧ Q * Q.transpose = 1 ∧
      A = Q * Matrix.diagonal d * Q.transpose ∧
      matLog A = Q * Matrix.diagonal (fun i => Real.log (d i)) * Q.transpose := by
  let Q : Mat m := hA.eigenvectorUnitary
  have hstar : star Q = Q.transpose := by
    ext i j
    simp [Matrix.star_eq_conjTranspose]
  have hu : star Q * Q = 1 ∧ Q * star Q = 1 :=
    hA.eigenvectorUnitary.property
  rw [hstar] at hu
  refine ⟨Q, hA.eigenvalues, hu.1, hu.2, ?_, ?_⟩
  · rw [← hstar]
    exact hA.spectral_theorem
  · rw [← hstar]
    exact hA.cfc_eq Real.log

private lemma boxAlign_square {m : ℕ} (Q : Mat m) (hQ : Q.transpose * Q = 1)
    (d : Vec m) :
    Q * Matrix.diagonal d * Q.transpose * (Q * Matrix.diagonal d * Q.transpose) =
      Q * Matrix.diagonal (fun i => d i ^ 2) * Q.transpose := by
  calc
    _ = Q * Matrix.diagonal d * (Q.transpose * Q) *
        Matrix.diagonal d * Q.transpose := by
      simp only [Matrix.mul_assoc]
    _ = _ := by
      rw [hQ, Matrix.mul_one, Matrix.mul_assoc Q, Matrix.diagonal_mul_diagonal]
      simp [sq, Pi.mul_def]

private lemma boxAlign_frob_diag {m : ℕ} (Q : Mat m) (hQ : Q.transpose * Q = 1)
    (d : Vec m) :
    frobSq (Q * Matrix.diagonal d * Q.transpose) = sqNorm d := by
  have htr (A : Mat m) : frobSq A = (A * A.transpose).trace := by
    simp [frobSq, Matrix.trace, Matrix.mul_apply, sq]
  have hs : (Q * Matrix.diagonal d * Q.transpose).transpose =
      Q * Matrix.diagonal d * Q.transpose := by
    simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [htr, hs, boxAlign_square Q hQ,
    Matrix.trace_mul_comm _ Q.transpose, ← Matrix.mul_assoc, hQ, Matrix.one_mul]
  simp [sqNorm, Matrix.trace]

private lemma boxAlign_diag_entry {m : ℕ} (Q A : Mat m) (d : Vec m)
    (hQ : Q.transpose * Q = 1) (hA : A = Q * Matrix.diagonal d * Q.transpose)
    (i : Fin m) :
    d i = quad A (fun k => Q k i) := by
  have he : Q.transpose * A * Q = Matrix.diagonal d := by
    rw [hA]
    calc
      _ = (Q.transpose * Q) * Matrix.diagonal d * (Q.transpose * Q) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hQ, Matrix.one_mul, Matrix.mul_one]
  calc
    d i = (Q.transpose * A * Q) i i := by rw [he]; simp
    _ = quad A (fun k => Q k i) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, quad]
      rw [Finset.sum_comm]

private lemma boxAlign_scalar_log {x : ℝ} (hx : 0 < x)
    (hl : |Real.log x| ≤ 1) : |x - 1| ≤ 4 * |Real.log x| := by
  have hu : x ≤ 4 := by
    calc
      x = Real.exp (Real.log x) := (Real.exp_log hx).symm
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr ((le_abs_self _).trans hl)
      _ ≤ 4 := by linarith [Real.exp_one_lt_d9]
  rcases le_total 1 x with h | h
  · have hp := Real.log_nonneg h
    have he := Real.add_one_le_exp (-Real.log x)
    rw [Real.exp_neg, Real.exp_log hx] at he
    have hh := mul_le_mul_of_nonneg_right he hx.le
    rw [inv_mul_cancel₀ hx.ne'] at hh
    rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg hp]
    nlinarith [mul_le_mul_of_nonneg_right hu hp]
  · have hp := Real.log_nonpos hx.le h
    have he := Real.add_one_le_exp (Real.log x)
    rw [Real.exp_log hx] at he
    rw [abs_of_nonpos (sub_nonpos.mpr h), abs_of_nonpos hp]
    linarith

private lemma boxAlign_cov_control {m : ℕ} {B : Set (Vec m)} (hB : ConvexBody B)
    {h : ℝ} (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hl : Real.sqrt (frobSq (matLog (cov (unif B)))) ≤ h) :
    ∀ i j, |cov (unif B) i j - (1 : Mat m) i j| ≤ 4 * h := by
  let A := cov (unif B)
  have hA : A.IsHermitian := by
    change A.conjTranspose = A
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, A, cov, Matrix.of_apply]
    apply integral_congr_ae
    filter_upwards with x
    ring
  obtain ⟨Q, d, hQ, hQ', hd, hlog⟩ := boxAlign_spectral A hA
  have hpos (i : Fin m) : 0 < d i := by
    rw [boxAlign_diag_entry Q A d hQ hd i]
    apply boxAlign_cov_positive hB
    have he : sqNorm (fun k => Q k i) = 1 := by
      simpa [sqNorm, Matrix.mul_apply, sq] using
        congrArg (fun M : Mat m => M i i) hQ
    rw [he]
    norm_num
  let l := fun i => Real.log (d i)
  have hlen : eLen l ≤ h := by
    change Real.sqrt (frobSq (matLog A)) ≤ h at hl
    rw [hlog, boxAlign_frob_diag Q hQ] at hl
    exact hl
  have hlsq : sqNorm l ≤ h ^ 2 := by
    have hs : 0 ≤ sqNorm l := by unfold sqNorm; positivity
    have he := mul_self_le_mul_self (show 0 ≤ eLen l from Real.sqrt_nonneg _) hlen
    rw [← sq, ← sq, eLen, Real.sq_sqrt hs] at he
    exact he
  let b := fun i => d i - 1
  have hbsq : sqNorm b ≤ (4 * h) ^ 2 := by
    calc
      sqNorm b ≤ ∑ i, 16 * l i ^ 2 := by
        unfold sqNorm
        apply Finset.sum_le_sum
        intro i _
        have hi : |Real.log (d i)| ≤ 1 :=
          (boxAlign_coord l i).trans (hlen.trans hh1)
        have hb : |b i| ≤ 4 * |l i| := boxAlign_scalar_log (hpos i) hi
        have hs := mul_self_le_mul_self (abs_nonneg _) hb
        rw [← sq, ← sq, sq_abs, mul_pow, sq_abs] at hs
        nlinarith
      _ = 16 * sqNorm l := by rw [sqNorm, Finset.mul_sum]
      _ ≤ (4 * h) ^ 2 := by nlinarith
  have hdiag : Matrix.diagonal b = Matrix.diagonal d - (1 : Mat m) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [b]
    · simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
  have he : A - 1 = Q * Matrix.diagonal b * Q.transpose := by
    rw [hdiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hQ', ← hd]
  have hf : frobSq (A - 1) ≤ (4 * h) ^ 2 := by
    rw [he, boxAlign_frob_diag Q hQ]
    exact hbsq
  intro i j
  have hs : ((A - 1) i j) ^ 2 ≤ frobSq (A - 1) := by
    unfold frobSq
    apply le_trans (Finset.single_le_sum
      (f := fun k => ((A - 1) i k) ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ j))
    exact Finset.single_le_sum
      (f := fun k => ∑ l, ((A - 1) k l) ^ 2)
      (fun k _ => Finset.sum_nonneg fun l _ => sq_nonneg _) (Finset.mem_univ i)
  have hr := Real.sqrt_le_sqrt (hs.trans hf)
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity : 0 ≤ 4 * h)] at hr
  exact hr

private def boxAlign_mat {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m) : Mat m :=
  Matrix.of fun i j => T (Pi.single j 1) i

private lemma boxAlign_mat_action {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m) (x : Vec m) :
    (boxAlign_mat T).mulVec x = T x := by
  have he : (∑ j, x j • (Pi.single j 1 : Vec m)) = x := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  calc
    _ = T (∑ j, x j • (Pi.single j 1 : Vec m)) := by
      ext i
      simp [boxAlign_mat, Matrix.mulVec, dotProduct, map_sum, Finset.sum_apply, mul_comm]
    _ = T x := by rw [he]

private lemma boxAlign_mat_inverse {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m) :
    boxAlign_mat T.symm * boxAlign_mat T = 1 := by
  ext i j
  change (boxAlign_mat T.symm).mulVec (T (Pi.single j 1)) i = (1 : Mat m) i j
  rw [boxAlign_mat_action, T.symm_apply_apply]
  simp [Pi.single_apply, Matrix.one_apply, eq_comm]

private lemma boxAlign_weight {m : ℕ} {B : Set (Vec m)} (hB : ConvexBody B)
    (f : Vec m → ℝ) :
    (∫ x, f x * unif B x) * volume.real B = ∫ x in B, f x := by
  have he : (fun x => f x * unif B x) =
      B.indicator (fun x => f x * (volume.real B)⁻¹) := by
    funext x
    by_cases hx : x ∈ B <;> simp [unif, hx]
  rw [he, integral_indicator hB.compact.measurableSet, integral_mul_const,
    mul_assoc, inv_mul_cancel₀ (unif_facts hB).1.ne', mul_one]

private lemma boxAlign_affine_average {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m)
    (c : Vec m) (f : Vec m → ℝ) (hf : Continuous f) :
    (∫ y, f y * unif (boxAlign_rect T c) y) =
      ∫ x, f (T x + c) * unif (cube m) x := by
  let e : Vec m ≃ₜ Vec m :=
    T.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight c)
  let P := boxAlign_rect T c
  have hP : ConvexBody P := boxAlign_rect_body T c
  have hQ := boxAlign_cube m
  let a := ENNReal.ofReal |LinearMap.det T.toLinearMap|
  have hmap : Measure.map e.symm volume = a • (volume : Measure (Vec m)) := by
    ext K hK
    have he : e.symm ⁻¹' K = (fun x : Vec m => x + -c) ⁻¹' (T '' K) := by
      ext x
      constructor
      · intro hx
        change e.symm x ∈ K at hx
        refine ⟨e.symm x, hx, ?_⟩
        have h := e.apply_symm_apply x
        change T (e.symm x) + c = x at h
        change T (e.symm x) = x + -c
        calc
          T (e.symm x) = T (e.symm x) + c + -c := by
            rw [add_assoc, add_neg_cancel, add_zero]
          _ = x + -c := by rw [h]
      · rintro ⟨y, hy, hey⟩
        change T y = x + -c at hey
        have hx : e y = x := by
          change T y + c = x
          rw [hey, add_assoc, neg_add_cancel, add_zero]
        change e.symm x ∈ K
        rw [← hx, e.symm_apply_apply]
        exact hy
    rw [Measure.map_apply e.symm.continuous.measurable hK, he,
      measure_preimage_add_right, Measure.smul_apply]
    exact Measure.addHaar_image_linearMap volume T.toLinearMap K
  have hset (g : Vec m → ℝ) (hg : Continuous g) :
      (∫ y in P, g y) = a.toReal * ∫ x in cube m, g (e x) := by
    let F := (cube m).indicator (fun x => g (e x))
    have hF : Measurable F :=
      (hg.comp e.continuous).measurable.indicator hQ.compact.measurableSet
    have he : P.indicator g = fun y => F (e.symm y) := by
      funext y
      obtain ⟨x, rfl⟩ := e.surjective y
      change (e '' cube m).indicator g (e x) = F (e.symm (e x))
      rw [e.symm_apply_apply]
      by_cases hx : x ∈ cube m
      · rw [indicator_of_mem (mem_image_of_mem e hx)]
        unfold F
        rw [indicator_of_mem hx]
      · have hn : e x ∉ e '' cube m := by
          rintro ⟨z, hz, hez⟩
          exact hx (e.injective hez ▸ hz)
        rw [indicator_of_notMem hn]
        unfold F
        rw [indicator_of_notMem hx]
    rw [← integral_indicator hP.compact.measurableSet, he,
      ← integral_map e.symm.continuous.measurable.aemeasurable hF.aestronglyMeasurable,
      hmap, integral_smul_measure, smul_eq_mul]
    unfold F
    rw [integral_indicator hQ.compact.measurableSet]
  have hv : volume.real P = a.toReal * volume.real (cube m) := by
    simpa [setIntegral_const, smul_eq_mul] using hset (fun _ => 1) continuous_const
  apply mul_right_cancel₀ (unif_facts hP).1.ne'
  change (∫ y, f y * unif P y) * volume.real P =
    (∫ x, f (e x) * unif (cube m) x) * volume.real P
  rw [boxAlign_weight hP, hset f hf, hv,
    ← boxAlign_weight hQ (fun x => f (e x))]
  ring

private lemma boxAlign_cube_product {m : ℕ} (f : Fin m → ℝ → ℝ) :
    (∫ x : Vec m in cube m, ∏ i, f i (x i)) =
      ∏ i, ∫ t in Icc (-1 : ℝ) 1, f i t := by
  let G := fun i => (Icc (-1 : ℝ) 1).indicator (f i)
  have he : (cube m).indicator (fun x => ∏ i, f i (x i)) =
      fun x : Vec m => ∏ i, G i (x i) := by
    funext x
    by_cases hx : x ∈ cube m
    · rw [indicator_of_mem hx]
      apply Finset.prod_congr rfl
      intro i _
      have hi : x i ∈ Icc (-1 : ℝ) 1 := abs_le.mp (hx i)
      exact (indicator_of_mem hi _).symm
    · rw [indicator_of_notMem hx]
      change ¬∀ i, |x i| ≤ 1 at hx
      obtain ⟨i, hi⟩ := not_forall.mp hx
      have hn : x i ∉ Icc (-1 : ℝ) 1 := fun h => hi (abs_le.mpr h)
      exact (Finset.prod_eq_zero (Finset.mem_univ i)
        (show G i (x i) = 0 from indicator_of_notMem hn _)).symm
  rw [← integral_indicator (boxAlign_cube m).compact.measurableSet, he]
  change (∫ x, ∏ i, G i (x i) ∂Measure.pi
    (fun _ : Fin m => (volume : Measure ℝ))) = _
  rw [integral_fintype_prod_eq_prod]
  simp only [G, integral_indicator measurableSet_Icc]

private lemma boxAlign_cube_second {m : ℕ} (i j : Fin m) :
    (∫ x : Vec m, x i * x j * unif (cube m) x) =
      if i = j then (1 : ℝ) / 3 else 0 := by
  have hone : (∫ t in Icc (-1 : ℝ) 1, (1 : ℝ)) = 2 := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    norm_num
  have hid : (∫ t in Icc (-1 : ℝ) 1, t) = 0 := by
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    have h : (∫ t in (-1 : ℝ)..1, t ^ (1 : ℕ)) = 0 := by
      rw [integral_pow]
      norm_num
    simpa using h
  have hsq : (∫ t in Icc (-1 : ℝ) 1, t * t) = 2 / 3 := by
    simp only [← sq]
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_pow]
    norm_num
  let f := fun (k : Fin m) (t : ℝ) =>
    (if k = i then t else 1) * (if k = j then t else 1)
  have he (x : Vec m) : x i * x j = ∏ k, f k (x k) := by
    unfold f
    rw [Finset.prod_mul_distrib]
    simp
  have hvol : volume.real (cube m) =
      ∏ _k : Fin m, ∫ t in Icc (-1 : ℝ) 1, (1 : ℝ) := by
    rw [← boxAlign_cube_product (fun _ : Fin m => fun _ => (1 : ℝ))]
    simp [smul_eq_mul]
  apply mul_right_cancel₀ (unif_facts (boxAlign_cube m)).1.ne'
  rw [boxAlign_weight (boxAlign_cube m) (fun x => x i * x j)]
  simp_rw [he]
  rw [boxAlign_cube_product f]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, hvol]
    calc
      _ = ∏ k : Fin m, (if k = i then (1 : ℝ) / 3 else 1) *
          (∫ t in Icc (-1 : ℝ) 1, (1 : ℝ)) := by
        apply Finset.prod_congr rfl
        intro k _
        by_cases hk : k = i
        · subst k
          simp only [f, if_true, hsq, hone]
          ring
        · simp [f, hk]
      _ = _ := by rw [Finset.prod_mul_distrib]; simp
  · rw [if_neg hij, zero_mul]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa [f, hij] using hid

private lemma boxAlign_rect_second {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m)
    (c : Vec m) (i j : Fin m) :
    (∫ x : Vec m, (x i - c i) * (x j - c j) * unif (boxAlign_rect T c) x) =
      (∑ k, T (Pi.single k 1) i * T (Pi.single k 1) j) / 3 := by
  rw [boxAlign_affine_average T c (fun x => (x i - c i) * (x j - c j))
    (by fun_prop)]
  simp only [Pi.add_apply, add_sub_cancel_right]
  have he (x : Vec m) (k : Fin m) :
      T x k = ∑ l, T (Pi.single l 1) k * x l := by
    exact congrFun (boxAlign_mat_action T x).symm k
  have hex (x : Vec m) :
      T x i * T x j * unif (cube m) x =
        (∑ k, T (Pi.single k 1) i * x k) *
        (∑ k, T (Pi.single k 1) j * x k) * unif (cube m) x := by
    rw [he x i, he x j]
  simp_rw [hex]
  rw [boxAlign_bilinear (boxAlign_cube m) (fun k x => x k)
    (by intro k; fun_prop) (fun k => T (Pi.single k 1) i)
    (fun k => T (Pi.single k 1) j)]
  rw [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_eq_single k]
  · rw [boxAlign_cube_second, if_pos rfl]
    ring
  · intro l _ hl
    rw [boxAlign_cube_second, if_neg (Ne.symm hl)]
    ring
  · simp

private lemma boxAlign_gram_quad {m : ℕ} (A : Mat m) (v : Vec m) :
    quad (A * A.transpose) v = ∑ k, (∑ i, v i * A i k) ^ 2 := by
  unfold quad
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum,
    Finset.sum_mul, sq]
  calc
    _ = ∑ i, ∑ k, ∑ j, v i * (A i k * A j k) * v j := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring

private lemma boxAlign_root {m : ℕ} (A : Mat m) :
    ∃ S : Mat m, S.transpose = S ∧ S * S = A * A.transpose ∧
      ∀ v, 0 ≤ ∑ i, v i * S.mulVec v i := by
  have hA : (A * A.transpose).IsHermitian := by
    change (A * A.transpose).conjTranspose = A * A.transpose
    ext i j
    simp [Matrix.mul_apply, mul_comm]
  obtain ⟨Q, d, hQ, _, hd, _⟩ := boxAlign_spectral _ hA
  have hd0 (i : Fin m) : 0 ≤ d i := by
    rw [boxAlign_diag_entry Q _ d hQ hd i, boxAlign_gram_quad]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  let r := fun i => Real.sqrt (d i)
  let S := Q * Matrix.diagonal r * Q.transpose
  refine ⟨S, ?_, ?_, ?_⟩
  · simp [S, Matrix.transpose_mul, Matrix.mul_assoc]
  · unfold S
    rw [boxAlign_square Q hQ]
    have he : (fun i => r i ^ 2) = d := by
      funext i
      exact Real.sq_sqrt (hd0 i)
    rw [he, ← hd]
  · intro v
    have hdiag (x : Vec m) :
        (Matrix.diagonal r).mulVec x = fun i => r i * x i := by
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    unfold S
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hdiag]
    let w := Q.transpose.mulVec v
    change 0 ≤ ∑ i, v i * ∑ k, Q i k * (r k * w k)
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro k _
    calc
      0 ≤ r k * w k ^ 2 :=
        mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)
      _ = w k * (r k * w k) := by ring
      _ = ∑ i, v i * (Q i k * (r k * w k)) := by
        change (∑ i, Q i k * v i) * (r k * w k) = _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        ring

private lemma boxAlign_orthogonal_norm {m : ℕ} (Q : Mat m)
    (hQ : Q * Q.transpose = 1) (x : Vec m) :
    ‖Q.mulVec x‖ ≤ (m : ℝ) * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (m : ℝ) * ‖x‖)).2
  intro i
  have hsum : ∑ k, Q i k ^ 2 = 1 := by
    simpa [Matrix.mul_apply, sq] using congrArg (fun M : Mat m => M i i) hQ
  have hentry (j : Fin m) : |Q i j| ≤ 1 := by
    have hs : Q i j ^ 2 ≤ ∑ k, Q i k ^ 2 :=
      Finset.single_le_sum (f := fun k => Q i k ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j)
    rw [hsum] at hs
    simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hs
  rw [Real.norm_eq_abs]
  change |∑ j, Q i j * x j| ≤ _
  calc
    _ ≤ ∑ j, |Q i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m, ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      have hx : |x j| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
      exact (mul_le_mul (hentry j) hx (abs_nonneg _) zero_le_one).trans
        (by simp)
    _ = (m : ℝ) * ‖x‖ := by simp

private lemma boxAlign_polar {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m) :
    ∃ O ∈ Matrix.orthogonalGroup (Fin m) ℝ,
      ∃ (U : Vec m ≃ₗ[ℝ] Vec m) (S : Mat m),
        stdCube O = boxAlign_rect U 0 ∧
        (∀ x, ‖U x‖ ≤ (2 * (m : ℝ) + 1) * ‖x‖) ∧
        (∀ x, ‖U.symm x‖ ≤ (2 * (m : ℝ) + 1) * ‖x‖) ∧
        (∀ x, T x = S.mulVec (U x)) ∧
        (∀ v, 0 ≤ ∑ i, v i * S.mulVec v i) ∧
        ∀ i j, (S * S) i j =
          (∑ k, T (Pi.single k 1) i * T (Pi.single k 1) j) / 3 := by
  let A := boxAlign_mat T
  let B := boxAlign_mat T.symm
  have hBA : B * A = 1 := boxAlign_mat_inverse T
  have hAB : A * B = 1 := boxAlign_mat_inverse T.symm
  obtain ⟨R, hR, hRR, hpos⟩ := boxAlign_root A
  let O := (B * R).transpose
  have hO : O.transpose * O = 1 := by
    unfold O
    rw [Matrix.transpose_transpose, Matrix.transpose_mul, hR,
      ← Matrix.mul_assoc, Matrix.mul_assoc B R, hRR,
      ← Matrix.mul_assoc B, hBA, Matrix.one_mul,
      ← Matrix.transpose_mul, hBA, Matrix.transpose_one]
  have hmem : O ∈ Matrix.orthogonalGroup (Fin m) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    exact hO
  have hO' : O * O.transpose = 1 := by
    rw [← Matrix.mem_orthogonalGroup_iff]
    exact hmem
  have hAO : A * O.transpose = R := by
    unfold O
    rw [Matrix.transpose_transpose, ← Matrix.mul_assoc, hAB, Matrix.one_mul]
  have hRO : R * O = A := by
    rw [← hAO, Matrix.mul_assoc, hO, Matrix.mul_one]
  let r := Real.sqrt 3
  have hr : 0 < r := by unfold r; positivity
  have hr2 : r ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hrle : r ≤ 2 := by nlinarith
  have hri : r⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ hr]
    nlinarith
  let U : Vec m ≃ₗ[ℝ] Vec m := {
    toFun := fun x => r • O.mulVec x
    invFun := fun x => r⁻¹ • O.transpose.mulVec x
    map_add' := by
      intro x y
      rw [Matrix.mulVec_add, smul_add]
    map_smul' := by
      intro a x
      change r • O.mulVec (a • x) = a • (r • O.mulVec x)
      rw [Matrix.mulVec_smul, smul_comm]
    left_inv := by
      intro x
      change r⁻¹ • O.transpose.mulVec (r • O.mulVec x) = x
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hO, Matrix.one_mulVec,
        inv_smul_smul₀ hr.ne']
    right_inv := by
      intro x
      change r • O.mulVec (r⁻¹ • O.transpose.mulVec x) = x
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, hO', Matrix.one_mulVec,
        smul_inv_smul₀ hr.ne']
  }
  let S := r⁻¹ • R
  refine ⟨O, hmem, U, S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨r⁻¹ • x, ?_, ?_⟩
      · intro i
        change |r⁻¹ * x i| ≤ 1
        rw [abs_mul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]
        exact hx i
      · change r • O.mulVec (r⁻¹ • x) + 0 = O.mulVec x
        rw [Matrix.mulVec_smul, smul_inv_smul₀ hr.ne', add_zero]
    · rintro ⟨x, hx, rfl⟩
      refine ⟨r • x, ?_, ?_⟩
      · intro i
        change |r * x i| ≤ r
        rw [abs_mul, abs_of_pos hr]
        simpa using mul_le_mul_of_nonneg_left (hx i) hr.le
      · change O.mulVec (r • x) = r • O.mulVec x + 0
        rw [Matrix.mulVec_smul, add_zero]
  · intro x
    change ‖r • O.mulVec x‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have h := boxAlign_orthogonal_norm O hO' x
    have h' := mul_le_mul hrle h (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [norm_nonneg x]
  · intro x
    change ‖r⁻¹ • O.transpose.mulVec x‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    have ht : O.transpose * O.transpose.transpose = 1 := by
      simpa only [Matrix.transpose_transpose] using hO
    have h := boxAlign_orthogonal_norm O.transpose ht x
    have h' := mul_le_mul hri h (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith [norm_nonneg x]
  · intro x
    change T x = (r⁻¹ • R).mulVec (r • O.mulVec x)
    rw [Matrix.smul_mulVec, Matrix.mulVec_smul, inv_smul_smul₀ hr.ne',
      Matrix.mulVec_mulVec, hRO]
    exact (boxAlign_mat_action T x).symm
  · intro v
    change 0 ≤ ∑ i, v i * (r⁻¹ • R).mulVec v i
    rw [Matrix.smul_mulVec]
    calc
      0 ≤ r⁻¹ * (∑ i, v i * R.mulVec v i) :=
        mul_nonneg (inv_nonneg.mpr hr.le) (hpos v)
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        change r⁻¹ * (v i * R.mulVec v i) = v i * (r⁻¹ * R.mulVec v i)
        ring
  · intro i j
    have hSS : S * S = (r⁻¹ * r⁻¹) • (A * A.transpose) := by
      unfold S
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, hRR]
    rw [hSS, Matrix.smul_apply, smul_eq_mul, ← mul_inv, ← sq, hr2]
    change (3 : ℝ)⁻¹ * (∑ k, T (Pi.single k 1) i * T (Pi.single k 1) j) = _
    ring

private lemma boxAlign_sqrt_entries {m : ℕ} (S : Mat m)
    (hS : ∀ v, 0 ≤ ∑ i, v i * S.mulVec v i)
    {η : ℝ} (hη : 0 ≤ η)
    (hSS : ∀ i j, |(S * S) i j - (1 : Mat m) i j| ≤ η) :
    ∀ i j, |S i j - (1 : Mat m) i j| ≤ Real.sqrt m * η := by
  intro i j
  let v : Vec m := fun k => S k j - (1 : Mat m) k j
  have he (k : Fin m) :
      S.mulVec v k + v k = (S * S) k j - (1 : Mat m) k j := by
    have hmul : (∑ l, S k l * (1 : Mat m) l j) = S k j := by
      change (S * (1 : Mat m)) k j = S k j
      rw [Matrix.mul_one]
    change (∑ l, S k l * (S l j - (1 : Mat m) l j)) +
      (S k j - (1 : Mat m) k j) = _
    simp only [mul_sub, Finset.sum_sub_distrib, hmul, Matrix.mul_apply]
    ring
  have hs : sqNorm v ≤ (m : ℝ) * η ^ 2 := by
    calc
      sqNorm v ≤ (∑ k, v k ^ 2) + 2 * (∑ k, v k * S.mulVec v k) := by
        unfold sqNorm
        linarith [hS v]
      _ ≤ ∑ _k : Fin m, η ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro k _
        have h := hSS k j
        rw [← he k] at h
        have hsq := sq_le_sq' (abs_le.mp h).1 (abs_le.mp h).2
        nlinarith [sq_nonneg (S.mulVec v k)]
      _ = (m : ℝ) * η ^ 2 := by simp
  calc
    |S i j - (1 : Mat m) i j| = |v i| := rfl
    _ ≤ eLen v := boxAlign_coord v i
    _ ≤ Real.sqrt ((m : ℝ) * η ^ 2) := Real.sqrt_le_sqrt hs
    _ = Real.sqrt m * η := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hη]

private lemma boxAlign_action {m : ℕ} (S : Mat m) {b : ℝ} (hb : 0 ≤ b)
    (hS : ∀ i j, |S i j - (1 : Mat m) i j| ≤ b) (x : Vec m) :
    ‖S.mulVec x - x‖ ≤ (m : ℝ) * b * ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity :
    0 ≤ (m : ℝ) * b * ‖x‖)).2
  intro i
  have he : (S.mulVec x - x) i =
      ∑ j, (S i j - (1 : Mat m) i j) * x j := by
    have hid : (∑ j, (1 : Mat m) i j * x j) = x i := by
      change (1 : Mat m).mulVec x i = x i
      rw [Matrix.one_mulVec]
    simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hid]
    rfl
  rw [Real.norm_eq_abs, he]
  calc
    _ ≤ ∑ j, |(S i j - (1 : Mat m) i j) * x j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m, b * ‖x‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      have hx : |x j| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm x j
      exact mul_le_mul (hS i j) hx (abs_nonneg _) hb
    _ = (m : ℝ) * b * ‖x‖ := by simp [mul_assoc]

private lemma boxAlign_cube_norm {m : ℕ} (x : Vec m) :
    x ∈ cube m ↔ ‖x‖ ≤ 1 := by
  simp only [cube, mem_setOf_eq, pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1),
    Real.norm_eq_abs]

private lemma boxAlign_near_tv {m : ℕ} (T U : Vec m ≃ₗ[ℝ] Vec m) (c : Vec m)
    {t : ℝ} (ht : 0 ≤ t)
    (hT : ∀ x, ‖U.symm (T x) - x‖ ≤ t * ‖x‖)
    (hc : ‖U.symm c‖ ≤ t) :
    tv (unif (boxAlign_rect T c)) (unif (boxAlign_rect U 0)) ≤
      2 * ((m : ℝ) + 1) * t := by
  have hA := boxAlign_rect_body T c
  have hB := boxAlign_rect_body U 0
  by_cases hlarge : 1 / 2 ≤ t
  · apply (tv_unif_le_one hA hB).trans
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) ht]
  let r := 1 - 2 * t
  have hr : 0 < r := by unfold r; linarith
  have hr1 : r ≤ 1 := by unfold r; linarith
  have hscale (x : Vec m) (hx : x ∈ cube m) : r • x ∈ cube m := by
    rw [boxAlign_cube_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    have hx' := (boxAlign_cube_norm x).mp hx
    exact (mul_le_mul_of_nonneg_left hx' hr.le).trans (by simpa using hr1)
  have hAB : ∀ y ∈ boxAlign_rect T c,
      r • y + (c - r • c) ∈ boxAlign_rect T c ∧
      r • y + (c - r • c) ∈ boxAlign_rect U 0 := by
    rintro _ ⟨x, hx, rfl⟩
    rw [show r • (T x + c) + (c - r • c) = r • T x + c by
      rw [smul_add]; abel]
    constructor
    · exact ⟨r • x, hscale x hx, by simp only [map_smul]⟩
    · refine ⟨U.symm (r • T x + c), ?_, by simp⟩
      rw [boxAlign_cube_norm, map_add, map_smul]
      have hx' := (boxAlign_cube_norm x).mp hx
      have hux : ‖U.symm (T x)‖ ≤ 1 + t := by
        have h := norm_add_le (U.symm (T x) - x) x
        rw [sub_add_cancel] at h
        nlinarith [hT x, mul_le_mul_of_nonneg_left hx' ht]
      apply (norm_add_le _ _).trans
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
      have hmul := mul_le_mul_of_nonneg_left hux hr.le
      unfold r at *
      nlinarith [sq_nonneg t]
  have hBA : ∀ y ∈ boxAlign_rect U 0,
      r • y + (0 : Vec m) ∈ boxAlign_rect U 0 ∧
      r • y + (0 : Vec m) ∈ boxAlign_rect T c := by
    rintro _ ⟨x, hx, rfl⟩
    simp only [add_zero]
    constructor
    · exact ⟨r • x, hscale x hx, by simp⟩
    · let y := T.symm (r • U x - c)
      refine ⟨y, ?_, ?_⟩
      · rw [boxAlign_cube_norm]
        have hx' := (boxAlign_cube_norm x).mp hx
        have he : U.symm (T y) = r • x - U.symm c := by
          simp [y]
        have hnorm : ‖U.symm (T y)‖ ≤ r + t := by
          rw [he]
          apply (norm_sub_le _ _).trans
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr]
          nlinarith [mul_le_mul_of_nonneg_left hx' hr.le]
        have htri := norm_add_le (y - U.symm (T y)) (U.symm (T y))
        rw [sub_add_cancel, norm_sub_rev] at htri
        have hy := hT y
        by_contra! hbig
        have hpos := mul_pos (show 0 < 1 - t by linarith)
          (show 0 < ‖y‖ - 1 by linarith)
        unfold r at hnorm
        nlinarith
      · simp [y]
  apply (boxAlign_overlap hA hB hr (c - r • c) 0 hAB hBA).trans
  unfold r
  nlinarith

private def boxAlign_linearFactor (m : ℕ) : ℝ :=
  let N := 2 * (m : ℝ) + 1
  2 * ((m : ℝ) + 1) * (N * ((m : ℝ) * Real.sqrt m) * N + N)

private lemma boxAlign_normalize {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m) (c : Vec m)
    {η : ℝ} (hη : 0 ≤ η) (hc : eLen c ≤ η)
    (hcov : ∀ i j,
      |(∫ x : Vec m, (x i - c i) * (x j - c j) * unif (boxAlign_rect T c) x) -
        (1 : Mat m) i j| ≤ η) :
    ∃ O ∈ Matrix.orthogonalGroup (Fin m) ℝ,
      ConvexBody (stdCube O) ∧
      tv (unif (boxAlign_rect T c)) (unif (stdCube O)) ≤ boxAlign_linearFactor m * η := by
  obtain ⟨O, hO, U, S, hU, hU₁, hU₂, hT, hS, hSS⟩ := boxAlign_polar T
  refine ⟨O, hO, ?_, ?_⟩
  · rw [hU]
    exact boxAlign_rect_body U 0
  · rw [hU]
    let N := 2 * (m : ℝ) + 1
    let L := N * ((m : ℝ) * Real.sqrt m) * N + N
    have hN : 0 ≤ N := by unfold N; positivity
    have hL : 0 ≤ L := by unfold L; positivity
    have hentry : ∀ i j, |(S * S) i j - (1 : Mat m) i j| ≤ η := by
      intro i j
      rw [hSS, ← boxAlign_rect_second T c i j]
      exact hcov i j
    have hs := boxAlign_sqrt_entries S hS hη hentry
    have hshift : ‖U.symm c‖ ≤ L * η := by
      calc
        ‖U.symm c‖ ≤ N * ‖c‖ := hU₂ c
        _ ≤ N * η := mul_le_mul_of_nonneg_left ((boxAlign_norm_le c).trans hc) hN
        _ ≤ L * η := by
          apply mul_le_mul_of_nonneg_right _ hη
          unfold L
          exact le_add_of_nonneg_left (by positivity)
    have hnear (x : Vec m) : ‖U.symm (T x) - x‖ ≤ L * η * ‖x‖ := by
      have he : U.symm (T x) - x = U.symm (S.mulVec (U x) - U x) := by
        rw [map_sub, U.symm_apply_apply, ← hT x]
      rw [he]
      calc
        _ ≤ N * ‖S.mulVec (U x) - U x‖ := hU₂ _
        _ ≤ N * ((m : ℝ) * (Real.sqrt m * η) * ‖U x‖) :=
          mul_le_mul_of_nonneg_left (boxAlign_action S (by positivity) hs (U x)) hN
        _ ≤ N * ((m : ℝ) * (Real.sqrt m * η) * (N * ‖x‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hU₁ x) (by positivity)) hN
        _ ≤ L * η * ‖x‖ := by
          unfold L
          nlinarith [mul_nonneg (mul_nonneg hN hη) (norm_nonneg x)]
    have ht := boxAlign_near_tv T U c (mul_nonneg hL hη) hnear hshift
    calc
      _ ≤ 2 * ((m : ℝ) + 1) * (L * η) := ht
      _ = boxAlign_linearFactor m * η := by
        unfold boxAlign_linearFactor
        dsimp [L, N]
        ring

private lemma boxAlign_second_close {m : ℕ} {B K : Set (Vec m)}
    (hB : ConvexBody B) (hK : ConvexBody K)
    {M ε : ℝ} (hM : 1 ≤ M) (hε : 0 ≤ ε)
    (hb : ∀ x ∈ B, ∀ i, |x i| ≤ M)
    (hk : ∀ x ∈ K, ∀ i, |x i| ≤ M)
    (hc : eLen (mean (unif B)) ≤ 1)
    (ht : tv (unif K) (unif B) ≤ ε)
    (hl : ∀ i j, |cov (unif B) i j - (1 : Mat m) i j| ≤ 4 * ε) :
    ∀ i j,
      |(∫ x : Vec m, (x i - mean (unif B) i) * (x j - mean (unif B) j) * unif K x) -
        (1 : Mat m) i j| ≤ (2 * (M + 1) ^ 2 + 4) * ε := by
  intro i j
  let c := mean (unif B)
  let f := fun x : Vec m => (x i - c i) * (x j - c j)
  have hM0 : 0 ≤ M := by linarith
  have hbound (x : Vec m) (hx : x ∈ B ∪ K) (k : Fin m) :
      |x k - c k| ≤ M + 1 := by
    have hx' : |x k| ≤ M := by
      rcases hx with hx | hx
      · exact hb x hx k
      · exact hk x hx k
    exact (abs_sub _ _).trans (add_le_add hx' ((boxAlign_coord c k).trans hc))
  have hf (x : Vec m) (hx : x ∈ B ∪ K) : |f x| ≤ (M + 1) ^ 2 := by
    dsimp [f]
    rw [abs_mul, sq]
    exact mul_le_mul (hbound x hx i) (hbound x hx j) (abs_nonneg _) (by positivity)
  have hdiff :
      |(∫ x, f x * unif K x) - cov (unif B) i j| ≤
        (M + 1) ^ 2 * (2 * tv (unif K) (unif B)) :=
    boxAlign_same_moment hB hK f (by unfold f; fun_prop) (sq_nonneg _) hf
  change |(∫ x, f x * unif K x) - (1 : Mat m) i j| ≤ _
  calc
    _ ≤ |(∫ x, f x * unif K x) - cov (unif B) i j| +
          |cov (unif B) i j - (1 : Mat m) i j| := by
      simpa using abs_add_le ((∫ x, f x * unif K x) - cov (unif B) i j)
        (cov (unif B) i j - (1 : Mat m) i j)
    _ ≤ (M + 1) ^ 2 * (2 * tv (unif K) (unif B)) + 4 * ε :=
      add_le_add hdiff (hl i j)
    _ ≤ (2 * (M + 1) ^ 2 + 4) * ε := by
      nlinarith [mul_le_mul_of_nonneg_left ht (sq_nonneg (M + 1))]

private lemma boxAlign_cost {m : ℕ} {B K : Set (Vec m)}
    (hB : ConvexBody B) (hK : ConvexBody K)
    {M p : ℝ} (hM : 1 ≤ M) (hp : 0 < p)
    (hb : ∀ x ∈ B, ∀ i, |x i| ≤ M)
    (hk : tv (unif K) (unif B) ≤ p / 4 → ∀ x ∈ K, ∀ i, |x i| ≤ M)
    (hc : eLen (mean (unif B)) ≤ 1) :
    tv (unif B) (unif K) + min 1 (eLen (fourth K - fourth B)) ≤
      (1 + boxAlign_fourthFactor m M + 4 / p) * tv (unif B) (unif K) := by
  rw [tv_comm (unif B) (unif K)]
  let t := tv (unif K) (unif B)
  have ht : 0 ≤ t := tv_nonneg _ _
  have hM0 : 0 ≤ M := by linarith
  have hF : 0 ≤ boxAlign_fourthFactor m M := by
    unfold boxAlign_fourthFactor
    positivity
  by_cases hs : t ≤ p / 4
  · have hfour := boxAlign_fourth_close hB hK hM hb (hk hs) hc
    have hmin := (min_le_right (1 : ℝ) (eLen (fourth K - fourth B))).trans hfour
    change t + _ ≤ _ * t
    change min 1 (eLen (fourth K - fourth B)) ≤ boxAlign_fourthFactor m M * t at hmin
    nlinarith [mul_nonneg (show 0 ≤ 4 / p by positivity) ht]
  · have hlarge : 1 ≤ 4 / p * t := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]
      linarith
    change t + _ ≤ _ * t
    nlinarith [min_le_left (1 : ℝ) (eLen (fourth K - fourth B)),
      mul_nonneg hF ht]

private lemma boxAlign_large {m : ℕ} {B : Set (Vec m)} (hB : ConvexBody B)
    {b : ℝ} (hb : 2 ≤ b) :
    ∃ O ∈ Matrix.orthogonalGroup (Fin m) ℝ,
      tv (unif B) (unif (stdCube O)) + min 1 (eLen (fourth (stdCube O) - fourth B)) ≤ b := by
  refine ⟨1, (Matrix.orthogonalGroup (Fin m) ℝ).one_mem, ?_⟩
  have ht := tv_unif_le_one hB (boxAlign_std_one m)
  exact (add_le_add ht (min_le_left _ _)).trans (by linarith)

private lemma boxAlign_local (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B : Set (Vec m)) (T : Vec m ≃ₗ[ℝ] Vec m) (ε : ℝ),
      ConvexBody B → 0 ≤ ε →
      Real.sqrt (frobSq (matLog (cov (unif B)))) ≤ ε →
      eLen (mean (unif B)) ≤ ε →
      tv (unif (boxAlign_rect T (mean (unif B)))) (unif B) ≤ ε →
      ∃ O ∈ Matrix.orthogonalGroup (Fin m) ℝ,
        tv (unif B) (unif (stdCube O)) + min 1 (eLen (fourth (stdCube O) - fourth B)) ≤
          C * ε := by
  let p := (1 / 4 : ℝ) ^ m
  let R := 16 / p + 1
  let M := 2 * R + 1
  let D := 2 * (M + 1) ^ 2 + 4
  let H := 1 + boxAlign_fourthFactor m M + 4 / p
  let V := 1 + boxAlign_linearFactor m * D
  let C := 2 + 8 / p + H * V
  have hp : 0 < p := by unfold p; positivity
  have hR : 1 ≤ R := by
    unfold R
    exact le_add_of_nonneg_left (by positivity)
  have hR0 : 0 ≤ R := by linarith
  have hM : 1 ≤ M := by unfold M; linarith
  have hM0 : 0 ≤ M := by linarith
  have hD : 1 ≤ D := by unfold D; nlinarith [sq_nonneg (M + 1)]
  have hD0 : 0 ≤ D := by linarith
  have hH : 0 < H := by
    unfold H boxAlign_fourthFactor
    positivity
  have hV : 0 < V := by
    unfold V boxAlign_linearFactor
    positivity
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C, hC, ?_⟩
  intro B T ε hB hε hl hc ht
  have hC₁ : 2 ≤ C := by
    unfold C
    linarith [show 0 < 8 / p by positivity, mul_pos hH hV]
  have hC₂ : 8 / p ≤ C := by
    unfold C
    linarith [mul_pos hH hV]
  have hC₃ : H * V ≤ C := by
    unfold C
    linarith [show 0 < 8 / p by positivity]
  by_cases hlarge : 1 ≤ ε
  · apply boxAlign_large hB
    exact hC₁.trans (by simpa using mul_le_mul_of_nonneg_left hlarge hC.le)
  by_cases hlarge' : p / 4 ≤ ε
  · apply boxAlign_large hB
    have hs : 2 ≤ 8 / p * ε := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]
      linarith
    exact hs.trans (mul_le_mul_of_nonneg_right hC₂ hε)
  have hε₁ : ε ≤ 1 := by linarith
  have hεp : ε ≤ p / 4 := by linarith
  have hc₁ := hc.trans hε₁
  have hcov := boxAlign_cov_control hB hε hε₁ hl
  have hv : ∀ i, cov (unif B) i i ≤ 5 := by
    intro i
    have h := (abs_le.mp (hcov i i)).2
    simp only [Matrix.one_apply_eq] at h
    linarith
  have hRp : 16 ≤ R * (1 / 4 : ℝ) ^ m := by
    change 16 ≤ (16 / p + 1) * p
    rw [add_mul, div_mul_cancel₀ _ hp.ne']
    linarith
  have hradius : ∀ K : Set (Vec m), ConvexBody K →
      tv (unif K) (unif B) ≤ p / 4 → ∀ x ∈ K, ∀ i, |x i| ≤ M := by
    intro K hK htv x hx i
    have hr := boxAlign_radius hB hK hv hR hRp htv x hx i
    have hci := (boxAlign_coord (mean (unif B)) i).trans hc₁
    have h := abs_add_le (x i - mean (unif B) i) (mean (unif B) i)
    rw [sub_add_cancel] at h
    unfold M
    linarith
  have hb := hradius B hB (by
    have hzero : tv (unif B) (unif B) = 0 := by simp [tv]
    rw [hzero]
    positivity)
  let P := boxAlign_rect T (mean (unif B))
  have hP : ConvexBody P := boxAlign_rect_body T _
  have hpbound := hradius P hP (ht.trans hεp)
  have hsecond := boxAlign_second_close hB hP hM hε hb hpbound hc₁ ht hcov
  have hη : 0 ≤ D * ε := mul_nonneg hD0 hε
  have hcη : eLen (mean (unif B)) ≤ D * ε :=
    hc.trans (le_mul_of_one_le_left hε hD)
  obtain ⟨O, hO, hK, htv⟩ :=
    boxAlign_normalize T (mean (unif B)) hη hcη hsecond
  refine ⟨O, hO, ?_⟩
  have htotal : tv (unif B) (unif (stdCube O)) ≤ V * ε := by
    have htri := tv_triangle (unif_facts hB).2.2.1
      (unif_facts hP).2.2.1 (unif_facts hK).2.2.1
    have ht' : tv (unif B) (unif P) ≤ ε := by
      rw [tv_comm]
      exact ht
    apply htri.trans
    apply (add_le_add ht' htv).trans
    unfold V
    exact le_of_eq (by ring)
  have hcost := boxAlign_cost hB hK hM hp hb (hradius _ hK) hc₁
  calc
    _ ≤ H * tv (unif B) (unif (stdCube O)) := hcost
    _ ≤ H * (V * ε) := mul_le_mul_of_nonneg_left htotal hH.le
    _ = H * V * ε := by ring
    _ ≤ C * ε := mul_le_mul_of_nonneg_right hC₃ hε

/-- Equation (9.9): a body near normal position and near a parallelepiped is near a cube of
covariance one, also in its fourth moments. Their difference is cut at one, because the
fourth moments of `B` are not bounded when its covariance is far from the identity. -/
theorem box_align (m : ℕ) (a : ℝ) (ha : 0 < a) : ∃ C : ℝ, 0 < C ∧ ∀ (B : Set (Vec m)) (g : ℝ),
    ConvexBody B → boxDist B ≤ a * g → ∀ δ : ℝ, 0 < δ →
      ∃ O ∈ Matrix.orthogonalGroup (Fin m) ℝ,
        tv (unif B) (unif (stdCube O)) + min 1 (eLen (fourth (stdCube O) - fourth B)) ≤
          C * (g + Real.sqrt (frobSq (matLog (cov (unif B)))) + eLen (mean (unif B))) + δ := by
  obtain ⟨C, hC, hlocal⟩ := boxAlign_local m
  refine ⟨C * (a + 1), by positivity, ?_⟩
  intro B g hB hg δ hδ
  have hg0 : 0 ≤ g := by
    have h := (boxAlign_dist_nonneg B).trans hg
    by_contra! hn
    exact (not_lt.mpr h) (mul_neg_of_pos_of_neg ha hn)
  let l := Real.sqrt (frobSq (matLog (cov (unif B))))
  let c := eLen (mean (unif B))
  let sizeB := g + l + c
  let ε := (a + 1) * sizeB + δ / C
  have hl : 0 ≤ l := Real.sqrt_nonneg _
  have hc : 0 ≤ c := Real.sqrt_nonneg _
  have hsize : 0 ≤ sizeB := by unfold sizeB; positivity
  have hδC : 0 < δ / C := by positivity
  have hε : 0 ≤ ε := by unfold ε; positivity
  have hsizeε : sizeB ≤ ε := by
    unfold ε
    nlinarith [mul_nonneg ha.le hsize]
  have hdist : boxDist B < ε := by
    apply hg.trans_lt
    have hgw : g ≤ sizeB := by unfold sizeB; linarith
    unfold ε
    nlinarith [mul_le_mul_of_nonneg_left hgw ha.le]
  obtain ⟨T, hT⟩ := boxAlign_approx B hdist
  have hlε : Real.sqrt (frobSq (matLog (cov (unif B)))) ≤ ε := by
    change l ≤ ε
    apply le_trans _ hsizeε
    unfold sizeB
    linarith
  have hcε : eLen (mean (unif B)) ≤ ε := by
    change c ≤ ε
    apply le_trans _ hsizeε
    unfold sizeB
    linarith
  obtain ⟨O, hO, hbound⟩ := hlocal B T ε hB hε hlε hcε hT.le
  refine ⟨O, hO, hbound.trans ?_⟩
  change C * ((a + 1) * sizeB + δ / C) ≤ C * (a + 1) * sizeB + δ
  rw [mul_add, mul_div_cancel₀ _ hC.ne']
  exact le_of_eq (by ring)

end CubeMarginal
