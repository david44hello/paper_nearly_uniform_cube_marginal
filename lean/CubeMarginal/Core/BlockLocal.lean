-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.BlockSmooth
public import CubeMarginal.Core.HessTools

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

/-- A nonnegative second difference gives a nonnegative second derivative. -/
private theorem blockLocal_second {ρ p q : ℝ → ℝ} (h1 : ∀ t, HasDerivAt ρ (p t) t)
    (h2 : ∀ t, HasDerivAt p (q t) t) (hq : ContinuousAt q 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ ρ t + ρ (-t) - 2 * ρ 0) : 0 ≤ q 0 := by
  by_contra hn
  rw [not_le] at hn
  obtain ⟨δ₁, hδ₁, h3⟩ := Metric.eventually_nhds_iff.mp (hq.eventually (gt_mem_nhds hn))
  obtain ⟨δ₂, hδ₂, h4⟩ := Metric.eventually_nhds_iff.mp h
  set δ := min δ₁ δ₂ / 2 with hδ
  have hδ0 : 0 < δ := by have := lt_min hδ₁ hδ₂; positivity
  have hm : δ < min δ₁ δ₂ := by have := lt_min hδ₁ hδ₂; linarith
  have hq' (t : ℝ) (ht : t ∈ Icc (-δ) δ) : q t < 0 := h3 (by
    rw [Real.dist_eq, sub_zero]
    exact (abs_le.mpr ⟨ht.1, ht.2⟩).trans_lt (hm.trans_le (min_le_left _ _)))
  have hp : StrictAntiOn p (Icc (-δ) δ) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (fun t _ => (h2 t).continuousAt.continuousWithinAt) fun t ht => ?_
    rw [(h2 t).deriv]; exact hq' t (interior_subset ht)
  have hc : StrictConcaveOn ℝ (Icc (-δ) δ) ρ := by
    refine StrictAntiOn.strictConcaveOn_of_deriv (convex_Icc _ _)
      (fun t _ => (h1 t).continuousAt.continuousWithinAt) ?_
    have e : deriv ρ = p := funext fun t => (h1 t).deriv
    rw [e]; exact hp.mono interior_subset
  have h5 := hc.2 (right_mem_Icc.mpr (by linarith)) (left_mem_Icc.mpr (by linarith))
    (by linarith : δ ≠ -δ) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  have h6 := h4 (y := δ) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hδ0]; exact hm.trans_le (min_le_right _ _))
  simp only [smul_eq_mul] at h5
  rw [show 1 / 2 * δ + 1 / 2 * -δ = 0 by ring] at h5
  linarith

variable {d : ℕ}

private def moll (φ : ContDiffBump (0 : Vec d)) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  ∫ y, φ.normed volume y * f (x - y)

private theorem moll_int (φ : ContDiffBump (0 : Vec d)) {g : Vec d → ℝ} (hg : Continuous g) :
    Integrable fun y => φ.normed volume y * g y :=
  ((φ.continuous_normed (μ := volume)).mul hg).integrable_of_hasCompactSupport
    ((φ.hasCompactSupport_normed (μ := volume)).mul_right)

private theorem moll_smooth (φ : ContDiffBump (0 : Vec d)) {f : Vec d → ℝ} (hf : Continuous f) :
    ContDiff ℝ 2 (moll φ f) := by
  have h := (φ.hasCompactSupport_normed (μ := volume)).contDiff_convolution_left (μ := volume)
    (n := 2) (ContinuousLinearMap.lsmul ℝ ℝ) (φ.contDiff_normed (μ := volume))
    hf.locallyIntegrable
  have e : moll φ f = convolution (φ.normed volume) f (ContinuousLinearMap.lsmul ℝ ℝ) volume := by
    ext x; simp [moll, convolution_def]
  rw [e]; exact h

private theorem moll_nonneg (φ : ContDiffBump (0 : Vec d)) {g : Vec d → ℝ}
    (h : ∀ y, ‖y‖ < φ.rOut → 0 ≤ g y) : 0 ≤ ∫ y, φ.normed volume y * g y := by
  refine integral_nonneg fun y => ?_
  by_cases hy : y ∈ Function.support (φ.normed volume)
  · rw [φ.support_normed_eq] at hy
    exact mul_nonneg (φ.nonneg_normed _) (h y (by simpa using hy))
  · rw [Function.notMem_support.mp hy, zero_mul]; exact le_rfl

/-- The mean of `g` under the kernel is the number `c`. -/
private def Rep (φ : ContDiffBump (0 : Vec d)) (g : Vec d → ℝ) (c : ℝ) : Prop :=
  Continuous g ∧ (∫ y, φ.normed volume y * g y) = c

private theorem Rep.add {φ : ContDiffBump (0 : Vec d)} {g g' : Vec d → ℝ} {c c' : ℝ}
    (h : Rep φ g c) (h' : Rep φ g' c') : Rep φ (fun y => g y + g' y) (c + c') := by
  refine ⟨h.1.add h'.1, ?_⟩
  simp_rw [mul_add]
  rw [integral_add (moll_int φ h.1) (moll_int φ h'.1), h.2, h'.2]

private theorem Rep.mul {φ : ContDiffBump (0 : Vec d)} {g : Vec d → ℝ} {c : ℝ} (h : Rep φ g c)
    (a : ℝ) : Rep φ (fun y => a * g y) (a * c) := by
  refine ⟨continuous_const.mul h.1, ?_⟩
  rw [← h.2, ← integral_const_mul]
  congr 1; ext y; ring

private theorem Rep.sum {κ : Type} [Fintype κ] {φ : ContDiffBump (0 : Vec d)}
    {g : κ → Vec d → ℝ} {c : κ → ℝ} (h : ∀ j, Rep φ (g j) (c j)) :
    Rep φ (fun y => ∑ j, g j y) (∑ j, c j) := by
  refine ⟨continuous_finsetSum _ fun j _ => (h j).1, ?_⟩
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ fun j _ => moll_int φ (h j).1]
  exact Finset.sum_congr rfl fun j _ => (h j).2

private theorem Rep.const (φ : ContDiffBump (0 : Vec d)) (c : ℝ) : Rep φ (fun _ => c) c := by
  refine ⟨continuous_const, ?_⟩
  rw [integral_mul_const, φ.integral_normed, one_mul]

private theorem Rep.shift (φ : ContDiffBump (0 : Vec d)) {f : Vec d → ℝ} (hf : Continuous f)
    (x : Vec d) : Rep φ (fun y => f (x - y)) (moll φ f x) := ⟨by fun_prop, rfl⟩

private theorem Rep.nonneg {φ : ContDiffBump (0 : Vec d)} {g : Vec d → ℝ} {c : ℝ}
    (h : Rep φ g c) (h0 : ∀ y, ‖y‖ < φ.rOut → 0 ≤ g y) : 0 ≤ c := by
  rw [← h.2]; exact moll_nonneg φ h0

/-- Inequalities for short chords pass to the derivatives of the mollified functions. -/
private theorem moll_ineq {κ : Type} [Fintype κ] (φ : ContDiffBump (0 : Vec d)) {f : Vec d → ℝ}
    {F : κ → Vec d → ℝ} (hf : Continuous f) (hF : ∀ j, Continuous (F j)) (a b : ℝ)
    (e g : κ → ℝ) (x v : Vec d)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ y, ‖y‖ < φ.rOut → 0 ≤
      a * (f (x - y + t • v) + f (x - y - t • v) - 2 * f (x - y)) +
        ∑ j, (e j * (F j (x - y + t • v) + F j (x - y - t • v) - 2 * F j (x - y)) -
          2 * t * (g j * (F j (x - y + t • v) - F j (x - y - t • v)))) + t ^ 2 * b) :
    0 ≤ a * hess (moll φ f) x v v + ∑ j, (e j * hess (moll φ (F j)) x v v -
      4 * (g j * fderiv ℝ (moll φ (F j)) x v)) + b := by
  have sf := moll_smooth φ hf
  have sF (j : κ) := moll_smooth φ (hF j)
  let ρ : ℝ → ℝ := fun t => a * moll φ f (x + t • v) +
    ∑ j, (e j * moll φ (F j) (x + t • v) - 2 * (t * (g j * moll φ (F j) (x + t • v)))) +
      b / 2 * t ^ 2
  have d1 (t : ℝ) : HasDerivAt ρ (a * fderiv ℝ (moll φ f) (x + t • v) v +
      ∑ j, (e j * fderiv ℝ (moll φ (F j)) (x + t • v) v - 2 * (1 * (g j * moll φ (F j) (x + t • v)) +
        t * (g j * fderiv ℝ (moll φ (F j)) (x + t • v) v))) + b * t) t := by
    refine (((hasDerivAt_line sf x v t).const_mul a).fun_add (HasDerivAt.fun_sum (u := Finset.univ)
      fun j _ => ((hasDerivAt_line (sF j) x v t).const_mul (e j)).fun_sub
        (((hasDerivAt_id' t).fun_mul ((hasDerivAt_line (sF j) x v t).const_mul (g j))).const_mul
          2))).fun_add (((hasDerivAt_pow 2 t).const_mul (b / 2)).congr_deriv ?_)
    push_cast; ring
  have d2 (t : ℝ) := (((hasDerivAt_line2 sf x v t).const_mul a).fun_add
    (HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hasDerivAt_line2 (sF j) x v t).const_mul (e j)).fun_sub
        ((((hasDerivAt_line (sF j) x v t).const_mul (g j)).const_mul 1).fun_add
          ((hasDerivAt_id' t).fun_mul ((hasDerivAt_line2 (sF j) x v t).const_mul (g j))) |>.const_mul
            2))).fun_add ((hasDerivAt_id' t).const_mul b)
  have hl : Continuous fun t : ℝ => x + t • v := by fun_prop
  have c1 (f : Vec d → ℝ) (hf : ContDiff ℝ 2 f) : Continuous fun t : ℝ => hess f (x + t • v) v v :=
    (continuous_hess hf v v).comp hl
  have c2 (f : Vec d → ℝ) (hf : ContDiff ℝ 2 f) :
      Continuous fun t : ℝ => fderiv ℝ f (x + t • v) v :=
    ((hf.continuous_fderiv (by norm_num)).clm_apply continuous_const).comp hl
  have key := blockLocal_second d1 d2 (Continuous.continuousAt (by
    have k1 := c1 _ sf
    have k2 := fun j => c1 _ (sF j)
    have k3 := fun j => c2 _ (sF j)
    refine Continuous.add (Continuous.add (by fun_prop) (continuous_finsetSum _ fun j _ => ?_))
      (by fun_prop)
    have k4 := k2 j
    have k5 := k3 j
    fun_prop)) (h.mono fun t ht => by
      have r1 (f : Vec d → ℝ) (hf : Continuous f) := ((Rep.shift φ hf (x + t • v)).add
        (Rep.shift φ hf (x - t • v))).add ((Rep.shift φ hf x).mul (-2))
      have r2 (j : κ) := ((r1 _ (hF j)).mul (e j)).add ((((Rep.shift φ (hF j) (x + t • v)).add
        ((Rep.shift φ (hF j) (x - t • v)).mul (-1))).mul (g j)).mul (-(2 * t)))
      have r3 := (((r1 f hf).mul a).add (Rep.sum r2)).add (Rep.const φ (t ^ 2 * b))
      have r4 := r3.nonneg fun y hy => by
        refine (ht y hy).trans (le_of_eq ?_)
        have q1 : x + t • v - y = x - y + t • v := by abel
        have q2 : x - t • v - y = x - y - t • v := by abel
        rw [q1, q2]
        congr 1
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun j _ => by ring
      refine r4.trans (le_of_eq ?_)
      have q3 : x + -t • v = x - t • v := by rw [neg_smul, sub_eq_add_neg]
      simp only [ρ, q3, zero_smul, add_zero]
      have q5 : ∑ j, (e j * moll φ (F j) (x + t • v) - 2 * (t * (g j * moll φ (F j) (x + t • v)))) +
          ∑ j, (e j * moll φ (F j) (x - t • v) - 2 * (-t * (g j * moll φ (F j) (x - t • v)))) -
          2 * ∑ j, (e j * moll φ (F j) x - 2 * (0 * (g j * moll φ (F j) x))) =
          ∑ j, (e j * (moll φ (F j) (x + t • v) + moll φ (F j) (x - t • v) + -2 * moll φ (F j) x) +
            -(2 * t) * (g j * (moll φ (F j) (x + t • v) + -1 * moll φ (F j) (x - t • v)))) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [← q5]; ring)
  refine key.trans (le_of_eq ?_)
  simp only [zero_smul, add_zero, zero_mul, one_mul, mul_one]
  congr 1
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Length from all linear tests. -/
private theorem eLen_le_of_dual {m : ℕ} {w : Vec m} {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ e : Vec m, ∑ j, e j * w j ≤ K * eLen e) : eLen w ≤ K := by
  have h1 := h w
  have h2 : ∑ j, w j * w j = eLen w ^ 2 := by
    rw [eLen_sq]; exact Finset.sum_congr rfl fun j _ => (sq _).symm
  rw [h2] at h1
  rcases (eLen_nonneg w).eq_or_lt with h3 | h3
  · rw [← h3]; exact hK
  · nlinarith

/-! ### Extension to the whole space -/

private def clamp (r : ℝ) (x : Vec d) : Vec d := fun k => max (-r) (min r (x k))

private theorem clamp_cont (r : ℝ) : Continuous (clamp r : Vec d → Vec d) :=
  continuous_pi fun k => continuous_const.max (continuous_const.min (continuous_apply k))

private theorem clamp_abs {r : ℝ} (hr : 0 ≤ r) (x : Vec d) (k : Fin d) : |clamp r x k| ≤ r :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem clamp_eq {r : ℝ} {x : Vec d} (h : ∀ k, |x k| ≤ r) : clamp r x = x := by
  ext k
  obtain ⟨h1, h2⟩ := abs_le.mp (h k)
  simp only [clamp, min_eq_right h2, max_eq_right h1]

private theorem clamp_neg {r : ℝ} (hr : 0 ≤ r) (x : Vec d) : clamp r (-x) = -clamp r x := by
  ext k
  simp only [clamp, Pi.neg_apply]
  rcases le_total (x k) (-r) with h | h
  · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_right (by linarith),
      max_eq_left h, neg_neg]
  rcases le_total (x k) r with h' | h'
  · rw [min_eq_right (by linarith), max_eq_right (by linarith), min_eq_right h', max_eq_right h]
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_left h',
      max_eq_right (by linarith)]

private theorem ext_cont {β : Type*} [TopologicalSpace β] {r₁ r : ℝ} (h0 : 0 ≤ r₁) (h : r₁ < r)
    {f : Vec d → β} (hf : ContinuousOn f (box d r)) : Continuous fun x => f (clamp r₁ x) :=
  hf.comp_continuous (clamp_cont r₁) fun x k => (clamp_abs h0 x k).trans_lt h

/-! ### Uniform convergence on the cube -/

private def UC (g : ℕ → Vec d → ℝ) (f : Vec d → ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ᶠ n in atTop, ∀ x ∈ cube d, |g n x - f x| ≤ α

private theorem UC.tendsto {g : ℕ → Vec d → ℝ} {f : Vec d → ℝ} (h : UC g f) {x : Vec d}
    (hx : x ∈ cube d) : Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
  refine Metric.tendsto_atTop.mpr fun α hα => ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h (α / 2) (by positivity))
  exact ⟨N, fun n hn => by rw [Real.dist_eq]; linarith [hN n hn x hx]⟩

private theorem UC.sub {g g' : ℕ → Vec d → ℝ} {f f' : Vec d → ℝ} (h : UC g f) (h' : UC g' f') :
    UC (fun n x => g n x - g' n x) (fun x => f x - f' x) := by
  intro α hα
  filter_upwards [h (α / 2) (by positivity), h' (α / 2) (by positivity)] with n h1 h2 x hx
  have a1 := abs_le.mp (h1 x hx)
  have a2 := abs_le.mp (h2 x hx)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem UC.sum {κ : Type} [Fintype κ] {g : κ → ℕ → Vec d → ℝ} {f : κ → Vec d → ℝ}
    (h : ∀ k, UC (g k) (f k)) : UC (fun n x => ∑ k, g k n x) (fun x => ∑ k, f k x) := by
  intro α hα
  have hN : (0 : ℝ) < Fintype.card κ + 1 := by positivity
  have h1 : ∀ᶠ n in atTop, ∀ k, ∀ x ∈ cube d, |g k n x - f k x| ≤ α / (Fintype.card κ + 1) :=
    eventually_all.mpr fun k => h k _ (by positivity)
  filter_upwards [h1] with n h1 x hx
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k _ => h1 k x hx).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ hN]
  nlinarith

private theorem UC.mul {g : ℕ → Vec d → ℝ} {f w : Vec d → ℝ} (h : UC g f) (hw : Continuous w) :
    UC (fun n x => w x * g n x) (fun x => w x * f x) := by
  intro α hα
  obtain ⟨B, hB⟩ := (isCompact_cube d).exists_bound_of_continuousOn hw.continuousOn
  filter_upwards [h (α / (|B| + 1)) (by positivity)] with n h1 x hx
  rw [← mul_sub, abs_mul]
  have h2 : |w x| ≤ |B| + 1 := by have := hB x hx; rw [Real.norm_eq_abs] at this; linarith [le_abs_self B]
  calc |w x| * |g n x - f x| ≤ (|B| + 1) * (α / (|B| + 1)) :=
        mul_le_mul h2 (h1 x hx) (abs_nonneg _) (by positivity)
    _ = α := by field_simp

private theorem UC.number {a : ℕ → ℝ} {b : ℝ} (h : Tendsto a atTop (𝓝 b)) {w : Vec d → ℝ}
    (hw : Continuous w) : UC (fun n x => w x * a n) (fun x => w x * b) := by
  refine UC.mul (g := fun n _ => a n) (f := fun _ => b) (fun α hα => ?_) hw
  filter_upwards [Metric.tendsto_nhds.mp h α hα] with n h1 x _
  rw [← Real.dist_eq]; exact h1.le

private theorem UC.integral {κ : Type} [Fintype κ] {F : ℕ → Vec d → κ → ℝ} {F₀ : Vec d → κ → ℝ}
    (hc : ∀ n, Continuous (F n)) (h0 : ContinuousOn F₀ (cube d))
    (hu : ∀ k, UC (fun n x => F n x k) fun x => F₀ x k) {Ψ : (κ → ℝ) → ℝ} (hΨ : Continuous Ψ) :
    Tendsto (fun n => ∫ x, Ψ (F n x) ∂cubeProb d) atTop (𝓝 (∫ x, Ψ (F₀ x) ∂cubeProb d)) := by
  obtain ⟨B, hB⟩ := (isCompact_cube d).exists_bound_of_continuousOn h0
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : κ → ℝ) (|B| + 1)).exists_bound_of_continuousOn
    hΨ.continuousOn
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M)
    (Eventually.of_forall fun n => (hΨ.comp (hc n)).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · have h1 : ∀ᶠ n in atTop, ∀ k, ∀ x ∈ cube d, |F n x k - F₀ x k| ≤ 1 :=
      eventually_all.mpr fun k => hu k 1 one_pos
    filter_upwards [h1] with n h1
    filter_upwards [ae_mem_cube d] with x hx
    refine hM _ ?_
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    have a1 := abs_le.mp (h1 k x hx)
    have a2 := (norm_le_pi_norm (F₀ x) k).trans ((hB x hx).trans (le_abs_self B))
    rw [Real.norm_eq_abs] at a2 ⊢
    have a3 := abs_le.mp a2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · filter_upwards [ae_mem_cube d] with x hx
    exact (hΨ.tendsto _).comp (tendsto_pi_nhds.mpr fun k => (hu k).tendsto hx)

private theorem UC.integral_one {g : ℕ → Vec d → ℝ} {f : Vec d → ℝ} (hc : ∀ n, Continuous (g n))
    (h0 : ContinuousOn f (cube d)) (hu : UC g f) :
    Tendsto (fun n => ∫ x, g n x ∂cubeProb d) atTop (𝓝 (∫ x, f x ∂cubeProb d)) :=
  UC.integral (κ := Unit) (F := fun n x _ => g n x) (F₀ := fun x _ => f x)
    (fun n => continuous_pi fun _ => hc n) (continuousOn_pi.mpr fun _ => h0) (fun _ => hu)
    (continuous_apply ())

/-- Small shifts change a continuous function little, uniformly over the cube. -/
private theorem shift_close {f : Vec d → ℝ} (hf : Continuous f) {α : ℝ} (hα : 0 < α) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ cube d, ∀ y : Vec d, ‖y‖ < ρ → |f (x - y) - f x| ≤ α := by
  have h1 := (isCompact_closedBall (0 : Vec d) 2).uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨ρ, hρ, h2⟩ := Metric.uniformContinuousOn_iff.mp h1 α hα
  refine ⟨min ρ 1, lt_min hρ one_pos, fun x hx y hy => ?_⟩
  have hx1 : ‖x‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun k => hx k
  have hy1 := hy.trans_le (min_le_right _ _)
  have h3 := h2 (x - y) (by
    rw [mem_closedBall_zero_iff]; linarith [norm_sub_le x y]) x (by
    rw [mem_closedBall_zero_iff]; linarith) (by
    rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact hy.trans_le (min_le_left _ _))
  rw [Real.dist_eq] at h3; exact h3.le

private def bump (d n : ℕ) : ContDiffBump (0 : Vec d) :=
  ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
    apply one_div_lt_one_div_of_lt <;> nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]⟩

private theorem bump_small (d : ℕ) {ρ : ℝ} (hρ : 0 < ρ) : ∀ᶠ n in atTop, (bump d n).rOut < ρ := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact h.eventually (gt_mem_nhds hρ)

private theorem moll_close {f f₀ : Vec d → ℝ} (hf : Continuous f) (h0 : ∀ x ∈ cube d, f x = f₀ x) :
    UC (fun n => moll (bump d n) f) f₀ := by
  intro α hα
  obtain ⟨ρ, hρ, h⟩ := shift_close hf hα
  filter_upwards [bump_small d hρ] with n hn x hx
  rw [← h0 x hx]
  have r1 := ((Rep.shift (bump d n) hf x).add (Rep.const _ (-f x))).add (Rep.const _ α)
  have r2 := (((Rep.shift (bump d n) hf x).add (Rep.const _ (-f x))).mul (-1)).add (Rep.const _ α)
  have h1 := r1.nonneg fun y hy => by linarith [(abs_le.mp (h x hx y (hy.trans hn))).1]
  have h2 := r2.nonneg fun y hy => by linarith [(abs_le.mp (h x hx y (hy.trans hn))).2]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem moll_even (φ : ContDiffBump (0 : Vec d)) {f : Vec d → ℝ}
    (h : ∀ x, f (-x) = f x) (x : Vec d) : moll φ f (-x) = moll φ f x := by
  unfold moll
  rw [← integral_neg_eq_self]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  rw [φ.normed_neg, ← h (x - y)]
  congr 2; abel

private theorem hess_sub_const (f : Vec d → ℝ) (a : ℝ) (x v w : Vec d) :
    hess (fun x => f x - a) x v w = hess f x v w := by
  unfold hess
  have e : fderiv ℝ (fun x => f x - a) = fderiv ℝ f := by ext1 y; exact fderiv_sub_const a
  rw [e]

/-- One chord length for all points near the cube. -/
private theorem uniform_near {r r₁ : ℝ} (h1 : 1 < r₁) (hr : r₁ < r) {P : Vec d → Vec d → Prop}
    (h : ∀ x ∈ box d r, ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ box d r, ∀ b ∈ box d r,
      ‖a - x‖ < δ → ‖b - x‖ < δ → P a b) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ ≤ ρ₀ → ∀ z : Vec d, (∀ k, |z k| ≤ 1 + ρ) → ∀ w : Vec d,
      ‖w‖ < ρ → P (z + w) (z - w) ∧ (∀ k, |z k| ≤ r₁) ∧ (∀ k, |(z + w) k| ≤ r₁) ∧
        ∀ k, |(z - w) k| ≤ r₁ := by
  let S : Set (Vec d) := Icc (fun _ => -r₁) fun _ => r₁
  have hS (x : Vec d) : x ∈ S ↔ ∀ k, |x k| ≤ r₁ := by
    simp only [S, mem_Icc, Pi.le_def, abs_le]
    exact ⟨fun ⟨a, b⟩ k => ⟨a k, b k⟩, fun a => ⟨fun k => (a k).1, fun k => (a k).2⟩⟩
  have hSb (x : Vec d) (hx : x ∈ S) : x ∈ box d r := fun k => ((hS x).mp hx k).trans_lt hr
  choose! δ hδ hP using h
  obtain ⟨L, hL, h2⟩ := lebesgue_number_lemma_of_metric (s := S) isCompact_Icc
    (c := fun x : S => Metric.ball x.1 (δ x.1)) (fun _ => Metric.isOpen_ball) fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hδ x (hSb x hx))⟩
  refine ⟨min ((r₁ - 1) / 2) L, lt_min (by linarith) hL, fun ρ hρ z hz w hw => ?_⟩
  have hρ1 := hρ.trans (min_le_left _ _)
  have hw' (k : Fin d) : |w k| ≤ ρ := (norm_le_pi_norm w k).trans hw.le
  have hzS : ∀ k, |z k| ≤ r₁ := fun k => (hz k).trans (by
    have := (abs_nonneg _).trans (hw' k); linarith)
  have ha : ∀ k, |(z + w) k| ≤ r₁ := fun k => (abs_add_le _ _).trans (by linarith [hz k, hw' k])
  have hb : ∀ k, |(z - w) k| ≤ r₁ := fun k => (abs_sub _ _).trans (by linarith [hz k, hw' k])
  refine ⟨?_, hzS, ha, hb⟩
  obtain ⟨⟨x, hx⟩, h3⟩ := h2 z ((hS z).mpr hzS)
  have hwL : ‖w‖ < L := hw.trans_le (hρ.trans (min_le_right _ _))
  have ha' := h3 (show z + w ∈ Metric.ball z L by simpa [dist_eq_norm] using hwL)
  have hb' := h3 (show z - w ∈ Metric.ball z L by simpa [dist_eq_norm] using hwL)
  rw [Metric.mem_ball, dist_eq_norm] at ha' hb'
  exact hP x (hSb x hx) _ (hSb _ ((hS _).mpr ha)) _ (hSb _ ((hS _).mpr hb)) ha' hb'

private def cen (φ : ContDiffBump (0 : Vec d)) (f : Vec d → ℝ) (x : Vec d) : ℝ :=
  moll φ f x - ∫ y, moll φ f y ∂cubeProb d

private theorem cen_smooth (φ : ContDiffBump (0 : Vec d)) {f : Vec d → ℝ} (hf : Continuous f) :
    ContDiff ℝ 2 (cen φ f) := (moll_smooth φ hf).sub contDiff_const

private theorem cen_mean (φ : ContDiffBump (0 : Vec d)) {f : Vec d → ℝ} (hf : Continuous f) :
    (∫ x, cen φ f x ∂cubeProb d) = 0 := by
  unfold cen
  rw [integral_sub (integrable_cube (moll_smooth φ hf).continuous.continuousOn)
    (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]

private theorem cen_hess (φ : ContDiffBump (0 : Vec d)) (f : Vec d → ℝ) (x v w : Vec d) :
    hess (cen φ f) x v w = hess (moll φ f) x v w := hess_sub_const _ _ _ _ _

private theorem cen_close {f f₀ : Vec d → ℝ} (hf : Continuous f) (h0 : ∀ x ∈ cube d, f x = f₀ x)
    (hc : ContinuousOn f₀ (cube d)) (hm : (∫ x, f₀ x ∂cubeProb d) = 0) :
    UC (fun n => cen (bump d n) f) f₀ ∧
      Tendsto (fun n => ∫ y, moll (bump d n) f y ∂cubeProb d) atTop (𝓝 0) := by
  have h1 := moll_close hf h0
  have h2 := UC.integral_one (fun n => (moll_smooth (bump d n) hf).continuous) hc h1
  rw [hm] at h2
  refine ⟨?_, h2⟩
  have h3 := h1.sub (UC.number h2 (continuous_const (y := (1 : ℝ))))
  have h4 : UC (fun n x => moll (bump d n) f x - ∫ y, moll (bump d n) f y ∂cubeProb d) f₀ := by
    simpa only [one_mul, sub_zero, mul_zero] using h3
  exact h4

private theorem eLen_le_add {m : ℕ} (a b : Vec m) : eLen a ≤ eLen b + ∑ j, |a j - b j| := by
  have hn : 0 ≤ ∑ j, |a j - b j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine eLen_le_of_dual (add_nonneg (eLen_nonneg b) hn) fun e => ?_
  have h1 : ∑ j, e j * a j = ∑ j, e j * b j + ∑ j, e j * (a j - b j) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  have h2 := (le_abs_self _).trans (abs_sum_mul_le e b)
  have h3 : ∑ j, e j * (a j - b j) ≤ eLen e * ∑ j, |a j - b j| := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine Real.abs_le_sqrt ?_
    exact Finset.single_le_sum (f := fun j => e j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  rw [h1]; nlinarith

private theorem mid_shift (z w : Vec d) : mid (z + w, z - w) = z := by
  ext k; simp only [mid, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring

private theorem conc_mid {r : ℝ} {f : Vec d → ℝ} (h : ConcaveOn ℝ (box d r) f) {z w : Vec d}
    (ha : z + w ∈ box d r) (hb : z - w ∈ box d r) : f (z + w) + f (z - w) - 2 * f z ≤ 0 := by
  have h1 := h.2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have e : (1 / 2 : ℝ) • (z + w) + (1 / 2 : ℝ) • (z - w) = z := by
    rw [← smul_add]; exact mid_shift z w
  rw [e] at h1
  simp only [smul_eq_mul] at h1
  linarith

section Data

variable {ι : Type} [Fintype ι] {s q : ι → ℕ} {c ε r r₁ : ℝ} {u : Vec d → ℝ}
  {l : ι → Vec d → ℝ} {T : (i : ι) → Vec d → Vec (s i)} {G : (i : ι) → Vec d → Vec (q i)}

private def Tcen (φ : ContDiffBump (0 : Vec d)) (r₁ : ℝ) (T : (i : ι) → Vec d → Vec (s i)) (i : ι)
    (x : Vec d) : Vec (s i) := fun j => cen φ (fun x => T i (clamp r₁ x) j) x

private def Gmol (φ : ContDiffBump (0 : Vec d)) (r₁ : ℝ) (G : (i : ι) → Vec d → Vec (q i)) (i : ι)
    (x : Vec d) : Vec (q i) := fun j => moll φ (fun x => G i (clamp r₁ x) j) x

set_option maxHeartbeats 1600000 in
/-- The mollified and centered data are smooth blocks. -/
private theorem smooth_data (hc : 0 ≤ c) (h : LocalBlocks c ε r u l T G) (h1 : 1 < r₁)
    (hr : r₁ < r) {ρ : ℝ} (φ : ContDiffBump (0 : Vec d)) (hφ : φ.rOut < ρ)
    (hnear : ∀ i, ∀ z : Vec d, (∀ k, |z k| ≤ 1 + ρ) → ∀ w : Vec d, ‖w‖ < ρ →
      (sqNorm (T i (z + w) - T i (z - w)) ≤ c * midGap (l i) (z + w) (z - w) ∧
      eLen (T i (z + w) + T i (z - w) - (2 : ℝ) • T i (mid (z + w, z - w))) ≤
        c * midGap (l i) (z + w) (z - w) ∧
      eLen (G i (z + w) + G i (z - w) - (2 : ℝ) • G i (mid (z + w, z - w))) ≤
        c * Real.exp (c * eLen (T i (mid (z + w, z - w)))) * midGap (l i) (z + w) (z - w)))
    (hdom : ∀ z : Vec d, (∀ k, |z k| ≤ 1 + ρ) → ∀ w : Vec d, ‖w‖ < ρ →
      (∀ k, |z k| ≤ r₁) ∧ (∀ k, |(z + w) k| ≤ r₁) ∧ ∀ k, |(z - w) k| ≤ r₁)
    {α : ℝ} (hα : |∫ y, moll φ (fun x => u (clamp r₁ x)) y ∂cubeProb d| ≤ α)
    (hexp : ∀ i, ∀ x ∈ cube d, ∀ y : Vec d, ‖y‖ < ρ →
      Real.exp (c * eLen (T i (clamp r₁ (x - y)))) ≤ 2 * Real.exp (c * eLen (Tcen φ r₁ T i x))) :
    SmoothBlocks c (ε + α) (cen φ fun x => u (clamp r₁ x))
      (fun i => cen φ fun x => l i (clamp r₁ x)) (Tcen φ r₁ T) (Gmol φ r₁ G) := by
  have h0 : 0 ≤ r₁ := by linarith
  have hρ : 0 < ρ := φ.rOut_pos.trans hφ
  have cu : Continuous fun x => u (clamp r₁ x) := ext_cont h0 hr h.profile.continuousOn
  have cl (i : ι) : Continuous fun x => l i (clamp r₁ x) :=
    ext_cont h0 hr ((h.concave i).continuousOn (isOpen_box d r))
  have cT (i : ι) (j : Fin (s i)) : Continuous fun x => T i (clamp r₁ x) j :=
    (continuous_apply j).comp (ext_cont h0 hr (h.cont_T i))
  have cG (i : ι) (j : Fin (q i)) : Continuous fun x => G i (clamp r₁ x) j :=
    (continuous_apply j).comp (ext_cont h0 hr (h.cont_G i))
  have cb (x : Vec d) : clamp r₁ x ∈ box d r := fun k => (clamp_abs h0 x k).trans_lt hr
  have hbox {z : Vec d} (hz : ∀ k, |z k| ≤ r₁) : z ∈ box d r := fun k => (hz k).trans_lt hr
  -- points used under the kernel
  have hz {x y : Vec d} (hx : x ∈ cube d) (hy : ‖y‖ < φ.rOut) : ∀ k, |(x - y) k| ≤ 1 + ρ := fun k =>
    (abs_sub _ _).trans (add_le_add (hx k) ((norm_le_pi_norm y k).trans (hy.trans hφ).le))
  have hsmall (v : Vec d) : ∀ᶠ t in 𝓝 (0 : ℝ), ‖t • v‖ < ρ := by
    have : Tendsto (fun t : ℝ => ‖t • v‖) (𝓝 0) (𝓝 ‖(0 : ℝ) • v‖) :=
      (Continuous.tendsto (by fun_prop) 0)
    rw [zero_smul, norm_zero] at this
    exact this.eventually (gt_mem_nhds hρ)
  have hconc (i : ι) (x : Vec d) (hx : x ∈ cube d) (v : Vec d) :
      hess (moll φ fun x => l i (clamp r₁ x)) x v v ≤ 0 := by
    have h2 := moll_ineq (κ := Fin 0) (F := fun j => j.elim0) φ (cl i) (fun j => j.elim0) (-1) 0
      (fun j => j.elim0) (fun j => j.elim0) x v ((hsmall v).mono fun t ht y hy => by
        obtain ⟨d1, d2, d3⟩ := hdom _ (hz hx hy) _ ht
        rw [clamp_eq d1, clamp_eq d2, clamp_eq d3]
        have := conc_mid (h.concave i) (hbox d2) (hbox d3)
        simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
        linarith)
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at h2
    linarith
  -- a common form of the inequalities for vectors
  have hvec {m : ℕ} (i : ι) (F : Vec d → Vec m) (cF : ∀ j, Continuous fun x => F (clamp r₁ x) j)
      (x : Vec d) (hx : x ∈ cube d) (v : Vec d) (Λ : ℝ) (hΛ : 0 ≤ Λ)
      (hF : ∀ y : Vec d, ‖y‖ < φ.rOut → ∀ w : Vec d, ‖w‖ < ρ →
        eLen (F (x - y + w) + F (x - y - w) - (2 : ℝ) • F (x - y)) ≤
          2 * Λ * midGap (l i) (x - y + w) (x - y - w)) :
      eLen (fun j => hess (moll φ fun x => F (clamp r₁ x) j) x v v) ≤
        Λ * -hess (moll φ fun x => l i (clamp r₁ x)) x v v := by
    refine eLen_le_of_dual (mul_nonneg hΛ (neg_nonneg.mpr (hconc i x hx v))) fun e => ?_
    have h2 := moll_ineq (F := fun j x => F (clamp r₁ x) j) φ (cl i) cF (-(Λ * eLen e)) 0
      (fun j => -e j) (fun _ => 0) x v ((hsmall v).mono fun t ht y hy => by
        obtain ⟨d1, d2, d3⟩ := hdom _ (hz hx hy) _ ht
        rw [clamp_eq d1, clamp_eq d2, clamp_eq d3]
        have k1 := (le_abs_self _).trans (abs_sum_mul_le e
          (F (x - y + t • v) + F (x - y - t • v) - (2 : ℝ) • F (x - y)))
        have k2 := mul_le_mul_of_nonneg_left (hF y hy _ ht) (eLen_nonneg e)
        have k3 : ∑ j, (-e j * (F (x - y + t • v) j + F (x - y - t • v) j - 2 * F (x - y) j) -
            2 * t * (0 * (F (x - y + t • v) j - F (x - y - t • v) j))) =
            -∑ j, e j * (F (x - y + t • v) + F (x - y - t • v) - (2 : ℝ) • F (x - y)) j := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [k3]
        unfold midGap at k2
        rw [mid_shift] at k2
        nlinarith)
    have k4 : ∑ j, (-e j * hess (moll φ fun x => F (clamp r₁ x) j) x v v -
        4 * (0 * fderiv ℝ (moll φ fun x => F (clamp r₁ x) j) x v)) =
        -∑ j, e j * hess (moll φ fun x => F (clamp r₁ x) j) x v v := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [k4] at h2
    linarith
  have eT (i : ι) (x v : Vec d) : (fun j => hess (fun y => Tcen φ r₁ T i y j) x v v) =
      fun j => hess (moll φ fun x => T i (clamp r₁ x) j) x v v := by
    ext j; exact cen_hess φ _ x v v
  refine
    { smooth_u := cen_smooth φ cu
      smooth_l := fun i => cen_smooth φ (cl i)
      smooth_T := fun i => contDiff_pi.mpr fun j => cen_smooth φ (cT i j)
      smooth_G := fun i => contDiff_pi.mpr fun j => moll_smooth φ (cG i j)
      even_u := fun x _ => ?_
      even_l := fun i x _ => ?_
      even_T := fun i x _ => ?_
      mean_u := cen_mean φ cu
      mean_l := fun i => cen_mean φ (cl i)
      mean_T := fun i j => cen_mean φ (cT i j)
      lower := fun x _ => ?_
      rest := fun x hx v => ?_
      concave := fun i x hx v => ?_
      first := fun i x hx v => ?_
      second := fun i x hx v => ?_
      third := fun i x hx v => ?_ }
  · unfold cen
    rw [moll_even φ fun x => by rw [clamp_neg h0, h.profile.even _ (cb x)]]
  · unfold cen
    rw [moll_even φ fun x => by rw [clamp_neg h0, h.even_l i _ (cb x)]]
  · ext j
    unfold Tcen cen
    rw [moll_even φ fun x => by rw [clamp_neg h0, h.even_T i _ (cb x)]]
  · have h2 := ((Rep.shift φ cu x).add (Rep.const φ ε)).nonneg fun y _ => by
      linarith [h.profile.lower _ (cb (x - y))]
    unfold cen
    linarith [(abs_le.mp hα).2]
  · rw [cen_hess]
    simp_rw [cen_hess]
    have h2 := moll_ineq (F := fun i x => l i (clamp r₁ x)) φ cu cl (-1) 0 (fun _ => 1) (fun _ => 0)
      x v ((hsmall v).mono fun t ht y hy => by
        obtain ⟨d1, d2, d3⟩ := hdom _ (hz hx hy) _ ht
        rw [clamp_eq d1, clamp_eq d2, clamp_eq d3]
        have k1 := conc_mid h.rest (hbox d2) (hbox d3)
        have k2 : ∑ j, (1 * (l j (x - y + t • v) + l j (x - y - t • v) - 2 * l j (x - y)) -
            2 * t * (0 * (l j (x - y + t • v) - l j (x - y - t • v)))) =
            ∑ j, l j (x - y + t • v) + ∑ j, l j (x - y - t • v) - 2 * ∑ j, l j (x - y) := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
        rw [k2]; linarith)
    simp only [one_mul, zero_mul, mul_zero, sub_zero, add_zero] at h2
    linarith
  · rw [cen_hess]; exact hconc i x hx v
  · -- first derivatives of the shapes
    rw [cen_hess]
    have e1 : fderiv ℝ (Tcen φ r₁ T i) x v =
        fun j => fderiv ℝ (moll φ fun x => T i (clamp r₁ x) j) x v := by
      ext j
      have hs : ContDiff ℝ 2 (Tcen φ r₁ T i) := contDiff_pi.mpr fun j => cen_smooth φ (cT i j)
      rw [fderiv_component hs]
      change fderiv ℝ (fun y => moll φ (fun x => T i (clamp r₁ x) j) y - _) x v = _
      rw [fderiv_sub_const]
    rw [e1]
    set D : Vec (s i) := fun j => fderiv ℝ (moll φ fun x => T i (clamp r₁ x) j) x v with hD
    have h2 := moll_ineq (F := fun j x => T i (clamp r₁ x) j) φ (cl i) (cT i) (-(c / 2))
      (4 * sqNorm D) (fun _ => 0) (fun j => 2 * D j) x v ((hsmall v).mono fun t ht y hy => by
        obtain ⟨d1, d2, d3⟩ := hdom _ (hz hx hy) _ ht
        rw [clamp_eq d1, clamp_eq d2, clamp_eq d3]
        have k1 := (hnear i _ (hz hx hy) _ ht).1
        unfold midGap at k1
        rw [mid_shift] at k1
        have k2 : 0 ≤ ∑ j, ((T i (x - y + t • v) - T i (x - y - t • v)) j - 2 * t * D j) ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have k3 : ∑ j, ((T i (x - y + t • v) - T i (x - y - t • v)) j - 2 * t * D j) ^ 2 =
            sqNorm (T i (x - y + t • v) - T i (x - y - t • v)) + ∑ j, (0 * (T i (x - y + t • v) j +
              T i (x - y - t • v) j - 2 * T i (x - y) j) - 2 * t * (2 * D j *
                (T i (x - y + t • v) j - T i (x - y - t • v) j))) + t ^ 2 * (4 * sqNorm D) := by
          simp only [sqNorm, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Pi.sub_apply]; ring
        rw [k3] at k2
        linarith)
    have k4 : ∑ j, (0 * hess (moll φ fun x => T i (clamp r₁ x) j) x v v -
        4 * (2 * D j * fderiv ℝ (moll φ fun x => T i (clamp r₁ x) j) x v)) = -8 * sqNorm D := by
      simp only [sqNorm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hD]; ring
    rw [k4] at h2
    have k5 := hconc i x hx v
    nlinarith [mul_nonneg hc (neg_nonneg.mpr k5)]
  · -- second derivatives of the shapes
    rw [eT, cen_hess]
    have k5 := hconc i x hx v
    refine (hvec i (T i) (cT i) x hx v (c / 2) (by positivity) fun y hy w hw => ?_).trans
      (mul_le_mul_of_nonneg_right (by linarith) (neg_nonneg.mpr k5))
    have k1 := (hnear i _ (hz hx hy) _ hw).2.1
    rw [mid_shift] at k1
    linarith
  · -- the vectors
    rw [cen_hess]
    refine hvec i (G i) (cG i) x hx v (c * Real.exp (c * eLen (Tcen φ r₁ T i x))) (by positivity)
      fun y hy w hw => ?_
    have k1 := (hnear i _ (hz hx hy) _ hw).2.2
    obtain ⟨d1, d2, d3⟩ := hdom _ (hz hx hy) _ hw
    have k2 := hexp i x hx y (hy.trans hφ)
    have k3 : 0 ≤ midGap (l i) (x - y + w) (x - y - w) := by
      have := conc_mid (h.concave i) (hbox d2) (hbox d3)
      unfold midGap; rw [mid_shift]; linarith
    rw [clamp_eq d1] at k2
    rw [mid_shift] at k1
    refine k1.trans (mul_le_mul_of_nonneg_right ?_ k3)
    calc _ ≤ c * (2 * Real.exp (c * eLen (Tcen φ r₁ T i x))) := mul_le_mul_of_nonneg_left k2 hc
      _ = _ := by ring

end Data

/-- The common bound for all blocks, from short chords. -/
theorem blocks_local (c : ℝ) (hc : 0 ≤ c) : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ (d : ℕ) (ι : Type) [Fintype ι] (s q : ι → ℕ) (u : Vec d → ℝ) (l : ι → Vec d → ℝ)
      (T : (i : ι) → Vec d → Vec (s i)) (G : (i : ι) → Vec d → Vec (q i)) (ε r : ℝ),
      LocalBlocks c ε r u l T G → ε ≤ ε₀ → BlockBound C u l T G := by
  obtain ⟨ε₁, C, hε₁, hC, hS⟩ := blocks_smooth c hc
  refine ⟨ε₁ / 2, C, by positivity, hC, ?_⟩
  intro d ι _ s q u l T G ε r h hε
  have hr1 := h.profile.one_lt
  set r₁ := (1 + r) / 2 with hr₁
  have h1 : 1 < r₁ := by linarith
  have hr : r₁ < r := by linarith
  have h0 : 0 ≤ r₁ := by linarith
  set α := 1 / (4 * (c + 1)) with hα
  have hα0 : 0 < α := by positivity
  have hcα : c * (2 * α) ≤ 1 / 2 := by
    rw [hα, show c * (2 * (1 / (4 * (c + 1)))) = c / (c + 1) / 2 by field_simp; ring]
    have : c / (c + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have cu : Continuous fun x => u (clamp r₁ x) := ext_cont h0 hr h.profile.continuousOn
  have hlc (i : ι) := (h.concave i).continuousOn (isOpen_box d r)
  have cl (i : ι) : Continuous fun x => l i (clamp r₁ x) := ext_cont h0 hr (hlc i)
  have cT (i : ι) (j : Fin (s i)) : Continuous fun x => T i (clamp r₁ x) j :=
    (continuous_apply j).comp (ext_cont h0 hr (h.cont_T i))
  have cG (i : ι) (j : Fin (q i)) : Continuous fun x => G i (clamp r₁ x) j :=
    (continuous_apply j).comp (ext_cont h0 hr (h.cont_G i))
  have cE (i : ι) : Continuous fun x => eLen (T i (clamp r₁ x)) :=
    (continuous_eLen _).comp (ext_cont h0 hr (h.cont_T i))
  have hcl {x : Vec d} (hx : x ∈ cube d) : clamp r₁ x = x := clamp_eq fun k => (hx k).trans h1.le
  have hsub : cube d ⊆ box d r := cube_subset_box hr1
  have kT (i : ι) (j : Fin (s i)) : ContinuousOn (fun x => T i x j) (cube d) :=
    ((continuous_apply j).comp_continuousOn (h.cont_T i)).mono hsub
  have kG (i : ι) (j : Fin (q i)) : ContinuousOn (fun x => G i x j) (cube d) :=
    ((continuous_apply j).comp_continuousOn (h.cont_G i)).mono hsub
  -- one chord length
  choose ρ₁ hρ₁ hn using fun i => uniform_near h1 hr (h.near i)
  obtain ⟨ρ₂, hρ₂, hd⟩ := uniform_near (d := d) h1 hr (P := fun _ _ => True)
    fun _ _ => ⟨1, one_pos, fun _ _ _ _ _ _ => trivial⟩
  choose ρ₃ hρ₃ hs using fun i => shift_close (cE i) hα0
  obtain ⟨ρ, ⟨⟨hρa, hρb⟩, hρc⟩, hρ0⟩ : ∃ ρ : ℝ, (((∀ i, ρ ≤ ρ₁ i) ∧ ρ ≤ ρ₂) ∧ ∀ i, ρ ≤ ρ₃ i) ∧
      ρ ∈ Ioi (0 : ℝ) := by
    have e1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, t ≤ ρ₁ i := eventually_all.mpr fun i =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hρ₁ i))
    have e2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≤ ρ₂ :=
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds hρ₂)
    have e3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i, t ≤ ρ₃ i := eventually_all.mpr fun i =>
      eventually_nhdsWithin_of_eventually_nhds (eventually_le_nhds (hρ₃ i))
    exact (((e1.and e2).and e3).and self_mem_nhdsWithin).exists
  -- convergence
  obtain ⟨uU, uU'⟩ := cen_close cu (fun x hx => by rw [hcl hx]) h.profile.continuousOn_cube
    h.profile.mean_zero
  have uL (i : ι) := (cen_close (cl i) (fun x hx => by rw [hcl hx]) ((hlc i).mono hsub)
    (h.mean_l i)).1
  have uT (i : ι) (j : Fin (s i)) := (cen_close (f₀ := fun x => T i x j) (cT i j)
    (fun x hx => by rw [hcl hx]) (kT i j) (h.mean_T i j)).1
  have uG (i : ι) (j : Fin (q i)) := moll_close (f₀ := fun x => G i x j) (cG i j)
    fun x hx => by rw [hcl hx]
  have hA : ∀ᶠ n in atTop, ∀ i, ∀ x ∈ cube d,
      eLen (T i x) ≤ eLen (Tcen (bump d n) r₁ T i x) + α := by
    refine eventually_all.mpr fun i => ?_
    have hN : (0 : ℝ) < s i + 1 := by positivity
    have e1 : ∀ᶠ n in atTop, ∀ j, ∀ x ∈ cube d,
        |cen (bump d n) (fun x => T i (clamp r₁ x) j) x - T i x j| ≤ α / (s i + 1) :=
      eventually_all.mpr fun j => uT i j _ (by positivity)
    filter_upwards [e1] with n e1 x hx
    refine (eLen_le_add _ (Tcen (bump d n) r₁ T i x)).trans (add_le_add le_rfl ?_)
    have e2 : ∑ j, |T i x j - Tcen (bump d n) r₁ T i x j| ≤ ∑ _j : Fin (s i), α / (s i + 1) :=
      Finset.sum_le_sum fun j _ => by rw [abs_sub_comm]; exact e1 j x hx
    refine e2.trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc',
      div_le_iff₀ hN]
    nlinarith
  have hB : ∀ᶠ n in atTop, BlockBound C (cen (bump d n) fun x => u (clamp r₁ x))
      (fun i => cen (bump d n) fun x => l i (clamp r₁ x)) (Tcen (bump d n) r₁ T)
      (Gmol (bump d n) r₁ G) := by
    have e2 : ∀ᶠ n in atTop,
        |∫ y, moll (bump d n) (fun x => u (clamp r₁ x)) y ∂cubeProb d| ≤ ε₁ / 2 := by
      filter_upwards [Metric.tendsto_nhds.mp uU' (ε₁ / 2) (by positivity)] with n hn
      rw [Real.dist_eq, sub_zero] at hn; exact hn.le
    filter_upwards [bump_small d hρ0, e2, hA] with n a1 a2 a3
    refine hS d ι s q _ _ _ _ _ (smooth_data hc h h1 hr (bump d n) a1
      (fun i z hz w hw => (hn i ρ (hρa i) z hz w hw).1)
      (fun z hz w hw => (hd ρ hρb z hz w hw).2) a2 fun i x hx y hy => ?_) (by linarith)
    have b1 := (abs_le.mp (hs i x hx y (hy.trans_le (hρc i)))).2
    rw [hcl hx] at b1
    have b2 := a3 i x hx
    have b3 : c * eLen (T i (clamp r₁ (x - y))) ≤
        c * eLen (Tcen (bump d n) r₁ T i x) + Real.log 2 := by
      have b4 := mul_le_mul_of_nonneg_left (by linarith :
        eLen (T i (clamp r₁ (x - y))) ≤ eLen (Tcen (bump d n) r₁ T i x) + 2 * α) hc
      linarith [Real.log_two_gt_d9]
    calc _ ≤ Real.exp (c * eLen (Tcen (bump d n) r₁ T i x) + Real.log 2) := Real.exp_le_exp.mpr b3
      _ = _ := by rw [Real.exp_add, Real.exp_log two_pos]; ring
  have cT' (n : ℕ) (i : ι) : Continuous (Tcen (bump d n) r₁ T i) :=
    continuous_pi fun j => (cen_smooth (bump d n) (cT i j)).continuous
  have hD : Tendsto (fun n => C * deltaOf (cen (bump d n) fun x => u (clamp r₁ x))) atTop
      (𝓝 (C * deltaOf u)) := by
    have hsc : Continuous (score : Vec d → ℝ) := by unfold score sqNorm; fun_prop
    exact ((UC.integral_one (fun n => hsc.mul (cen_smooth (bump d n) cu).continuous)
      (hsc.continuousOn.mul h.profile.continuousOn_cube) (uU.mul hsc)).neg).const_mul C
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun i _ => ?_) hD (hB.mono fun n hn => hn.logs)
    exact UC.integral (κ := Unit) (F := fun n x _ => cen (bump d n) (fun x => l i (clamp r₁ x)) x)
      (F₀ := fun x _ => l i x) (Ψ := fun w => |w ()|)
      (fun n => continuous_pi fun _ => (cen_smooth (bump d n) (cl i)).continuous)
      (continuousOn_pi.mpr fun _ => (hlc i).mono hsub) (fun _ => uL i) (by fun_prop)
  · refine le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun i _ => ?_) hD
      (hB.mono fun n hn => hn.shapes)
    exact UC.integral (F := fun n => Tcen (bump d n) r₁ T i) (F₀ := T i) (fun n => cT' n i)
      ((h.cont_T i).mono hsub) (uT i) (continuous_eLen _)
  · refine le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun i _ => ?_) hD
      (hB.mono fun n hn => hn.vectors)
    have cM (n : ℕ) (j : Fin (q i)) := (moll_smooth (bump d n) (cG i j)).continuous
    have w1 (k : Fin d) : Continuous fun x : Vec d => x k * (1 - x k ^ 2) := by fun_prop
    have m1 (j : Fin (q i)) := UC.integral_one (fun n => cM n j) (kG i j) (uG i j)
    have m2 (j : Fin (q i)) (k : Fin d) : Tendsto (fun n =>
        slope (fun y => Gmol (bump d n) r₁ G i y j) k) atTop (𝓝 (slope (fun y => G i y j) k)) :=
      (UC.integral_one (fun n => (w1 k).mul (cM n j)) ((w1 k).continuousOn.mul (kG i j))
        ((uG i j).mul (w1 k))).const_mul _
    have cP (F : Vec d → Vec (q i)) : Continuous fun x => facePart F x := by
      refine continuous_pi fun j => ?_
      unfold facePart; fun_prop
    refine UC.integral (F := fun n x => Gmol (bump d n) r₁ G i x -
      facePart (Gmol (bump d n) r₁ G i) x) (F₀ := fun x => G i x - facePart (G i) x)
      (fun n => (continuous_pi fun j => cM n j).sub (cP _))
      (((h.cont_G i).mono hsub).sub (cP _).continuousOn) (fun j => ?_) (continuous_eLen _)
    have u1 := (uG i j).sub (UC.number (m1 j) (continuous_const (y := (1 : ℝ))))
    have u2 := u1.sub (UC.sum fun k : Fin d => UC.number (m2 j k) (continuous_apply k))
    intro β hβ
    filter_upwards [u2 β hβ] with n hn x hx
    have := hn x hx
    have e1 (F : Vec d → Vec (q i)) : (F x - facePart F x) j = F x j -
        1 * (∫ y, F y j ∂cubeProb d) - ∑ k, x k * slope (fun y => F y j) k := by
      simp only [Pi.sub_apply, facePart, one_mul]
      rw [Finset.sum_congr rfl fun k _ => mul_comm (slope (fun y => F y j) k) (x k)]; ring
    rw [e1, e1]
    exact this
  · have hD2 : Tendsto (fun n => C * deltaOf (cen (bump d n) fun x => u (clamp r₁ x)) ^ 2) atTop
        (𝓝 (C * deltaOf u ^ 2)) := by
      have h2 := ((hD.div_const C).pow 2).const_mul C
      simpa only [mul_div_cancel_left₀ _ hC.ne'] using h2
    refine le_of_tendsto_of_tendsto ?_ hD2 (hB.mono fun n hn => hn.large)
    exact UC.integral (κ := Unit ⊕ (i : ι) × Fin (s i))
        (F := fun n x => Sum.elim (fun _ => cen (bump d n) (fun x => u (clamp r₁ x)) x)
          fun p => Tcen (bump d n) r₁ T p.1 x p.2)
        (F₀ := fun x => Sum.elim (fun _ => u x) fun p => T p.1 x p.2)
        (Ψ := fun w => Real.exp (w (Sum.inl ())) *
          max (Real.sqrt (∑ i, ∑ j, w (Sum.inr ⟨i, j⟩) ^ 2) - 1 / 2) 0 ^ 2)
        (fun n => continuous_pi fun p => by
          rcases p with p | p
          · exact (cen_smooth (bump d n) cu).continuous
          · exact (cen_smooth (bump d n) (cT p.1 p.2)).continuous)
        (continuousOn_pi.mpr fun p => by
          rcases p with p | p
          · exact h.profile.continuousOn_cube
          · exact kT p.1 p.2)
        (fun p => by
          rcases p with p | p
          · exact uU
          · exact uT p.1 p.2) (by fun_prop)

end CubeMarginal
