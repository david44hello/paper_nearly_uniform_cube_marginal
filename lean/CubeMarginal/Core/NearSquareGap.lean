-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.NearSquareDefs
public import CubeLocal.Proofs.DirectFace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

private def nearSquareGap_dir (p : Fin 2 × Bool) (z : ℝ) : Vec 2 :=
  (if p.2 then (1 : ℝ) else -1) •
    (Pi.single p.1 1 + z • Pi.single (1 - p.1) 1 : Vec 2)

private def nearSquareGap_rad (B : Set (Vec 2)) (p : Fin 2 × Bool) (z : ℝ) : ℝ :=
  (1 + faceGauge B p z)⁻¹

private theorem nearSquareGap_dir_main (p : Fin 2 × Bool) (z : ℝ) :
    |nearSquareGap_dir p z p.1| = 1 := by
  rcases p with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    norm_num [nearSquareGap_dir, Pi.single_apply]

private theorem nearSquareGap_dir_bound (p : Fin 2 × Bool) (z : ℝ) (i : Fin 2) :
    |nearSquareGap_dir p z i| ≤ max 1 |z| := by
  rcases p with ⟨j, b⟩
  fin_cases i <;> fin_cases j <;> cases b <;>
    norm_num [nearSquareGap_dir, Pi.single_apply, abs_neg] <;>
    first | exact le_max_left _ _ | exact le_max_right _ _

private theorem nearSquareGap_dir_diff (p : Fin 2 × Bool) (z w : ℝ) (i : Fin 2) :
    |(nearSquareGap_dir p z - nearSquareGap_dir p w) i| ≤ |z - w| := by
  rcases p with ⟨j, b⟩
  fin_cases i <;> fin_cases j <;> cases b <;>
    norm_num [nearSquareGap_dir, Pi.single_apply] <;>
    first
    | positivity
    | (apply abs_le.mpr
       constructor <;> linarith [le_abs_self (z - w), neg_le_abs (z - w)])

private theorem nearSquareGap_dir_sq (p : Fin 2 × Bool) (z r : ℝ) :
    sqNorm (r • nearSquareGap_dir p z) = (1 + z ^ 2) * r ^ 2 := by
  rcases p with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    norm_num [sqNorm, Fin.sum_univ_two, nearSquareGap_dir, Pi.single_apply] <;> ring

private theorem nearSquareGap_dir_affine (p : Fin 2 × Bool)
    (x y a b : ℝ) (hab : a + b = 1) :
    nearSquareGap_dir p (a * x + b * y) =
      a • nearSquareGap_dir p x + b • nearSquareGap_dir p y := by
  ext i
  simp only [nearSquareGap_dir, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  rw [show b = 1 - a by linarith]
  ring

private theorem nearSquareGap_inner {δ : ℝ} {B : Set (Vec 2)}
    (hd : δ ≤ 1 / 8) (h : NearSquare δ B) {x : Vec 2}
    (hx : ∀ i, |x i| ≤ 1 - δ) : x ∈ B := by
  have hp : 0 < 1 - δ := by linarith
  apply h.2.1
  refine ⟨(1 - δ)⁻¹ • x, ?_, ?_⟩
  · intro i
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hp]
    rw [inv_mul_eq_div, div_le_iff₀ hp]
    simpa using hx i
  · change (1 - δ) • ((1 - δ)⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul]

private theorem nearSquareGap_outer {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (h : NearSquare δ B) {x : Vec 2} (hx : x ∈ B) (i : Fin 2) :
    |x i| ≤ 1 + δ := by
  obtain ⟨y, hy, rfl⟩ := h.2.2 hx
  have hp : 0 < 1 + δ := by linarith
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_left (hy i) hp.le).trans (by simp)

private theorem nearSquareGap_zero {δ : ℝ} {B : Set (Vec 2)}
    (hd : δ ≤ 1 / 8) (h : NearSquare δ B) : (0 : Vec 2) ∈ B := by
  apply nearSquareGap_inner hd h
  intro i
  simp only [Pi.zero_apply, abs_zero]
  linarith

private theorem nearSquareGap_gauge_ray {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B)
    (p : Fin 2 × Bool) (z : ℝ) :
    1 / (1 + δ) ≤ gauge B (nearSquareGap_dir p z) ∧
      ∀ t : ℝ, 0 < t →
        (gauge B (nearSquareGap_dir p z) ≤ t ↔
          t⁻¹ • nearSquareGap_dir p z ∈ B) := by
  let v := nearSquareGap_dir p z
  let S : Set ℝ := {r | 0 < r ∧ v ∈ r • B}
  have hg : gauge B v = sInf S := by rfl
  have hc : 0 < 1 + δ := by linarith
  have hm : 0 < max 1 |z| := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hex : S.Nonempty := by
    let t := 2 * max 1 |z|
    have ht : 0 < t := by dsimp [t]; positivity
    refine ⟨t, ht, t⁻¹ • v, ?_, ?_⟩
    · apply nearSquareGap_inner hd' h
      intro i
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos ht]
      rw [inv_mul_eq_div, div_le_iff₀ ht]
      have hi : |v i| ≤ max 1 |z| := nearSquareGap_dir_bound p z i
      dsimp [t]
      nlinarith [mul_nonneg (show 0 ≤ 1 / 8 - δ by linarith) hm.le]
    · change t • (t⁻¹ • v) = v
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hl : ∀ r ∈ S, 1 / (1 + δ) ≤ r := by
    intro r hr
    obtain ⟨hr, y, hy, he⟩ := hr
    have hy' := nearSquareGap_outer hd h hy p.1
    have hv : |v p.1| = 1 := nearSquareGap_dir_main p z
    change r • y = v at he
    rw [← he, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr] at hv
    rw [div_le_iff₀ hc]
    nlinarith [mul_le_mul_of_nonneg_left hy' hr.le]
  have hb : BddBelow S := ⟨1 / (1 + δ), hl⟩
  change 1 / (1 + δ) ≤ gauge B v ∧
    ∀ t : ℝ, 0 < t → (gauge B v ≤ t ↔ t⁻¹ • v ∈ B)
  rw [hg]
  refine ⟨le_csInf hex hl, ?_⟩
  intro t ht
  constructor
  · intro hle
    have hmem : ∀ s : ℝ, t < s → s⁻¹ • v ∈ B := by
      intro s hs
      have hs' : 0 < s := by linarith
      obtain ⟨r, hr, hrs⟩ := exists_lt_of_csInf_lt hex (lt_of_le_of_lt hle hs)
      obtain ⟨hr, y, hy, he⟩ := hr
      have ha : 0 ≤ r / s := div_nonneg hr.le hs'.le
      have hb' : 0 ≤ 1 - r / s := sub_nonneg.mpr ((div_le_one hs').mpr hrs.le)
      have hm' := h.1.convex hy (nearSquareGap_zero hd' h) ha hb'
        (by ring : r / s + (1 - r / s) = 1)
      rw [smul_zero, add_zero] at hm'
      change r • y = v at he
      rw [← he, smul_smul, mul_comm, ← div_eq_mul_inv]
      exact hm'
    have hct : ContinuousAt (fun s : ℝ => s⁻¹ • v) t :=
      (continuousAt_id.inv₀ ht.ne').smul continuousAt_const
    apply h.1.compact.isClosed.mem_of_tendsto
      (hct.continuousWithinAt (s := Ioi t))
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hmem s hs
  · intro hm'
    apply csInf_le hb
    refine ⟨ht, t⁻¹ • v, hm', ?_⟩
    change t • (t⁻¹ • v) = v
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

private theorem nearSquareGap_mix {B : Set (Vec 2)} (h : Convex ℝ B)
    {x y : Vec 2} {r s a b : ℝ}
    (hr : 0 < r) (hs : 0 < s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (ht : 0 < a * r + b * s)
    (hx : r⁻¹ • x ∈ B) (hy : s⁻¹ • y ∈ B) :
    (a * r + b * s)⁻¹ • (a • x + b • y) ∈ B := by
  have hm := h hx hy
    (div_nonneg (mul_nonneg ha hr.le) ht.le)
    (div_nonneg (mul_nonneg hb hs.le) ht.le)
    (by rw [← add_div, div_self ht.ne'] :
      a * r / (a * r + b * s) + b * s / (a * r + b * s) = 1)
  convert hm using 1
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp
  <;> ring

private theorem nearSquareGap_gauge_pos {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B)
    (p : Fin 2 × Bool) (z : ℝ) :
    0 < gauge B (nearSquareGap_dir p z) := by
  exact lt_of_lt_of_le (by positivity : 0 < 1 / (1 + δ))
    (nearSquareGap_gauge_ray hd hd' h p z).1

private theorem nearSquareGap_face_bound {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B)
    (p : Fin 2 × Bool) {z : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1) :
    |faceGauge B p z| ≤ 2 * δ := by
  have hr := nearSquareGap_gauge_ray hd hd' h p z
  have hp : 0 < 1 - δ := by linarith
  have hu : gauge B (nearSquareGap_dir p z) ≤ (1 - δ)⁻¹ := by
    apply (hr.2 _ (inv_pos.mpr hp)).mpr
    rw [inv_inv]
    apply h.2.1
    refine ⟨nearSquareGap_dir p z, ?_, rfl⟩
    intro i
    have hz' : |z| ≤ 1 := abs_le.mpr hz
    exact (nearSquareGap_dir_bound p z i).trans (max_le le_rfl hz')
  have hl : 1 - 2 * δ ≤ 1 / (1 + δ) := by
    rw [le_div_iff₀ (by linarith : 0 < 1 + δ)]
    nlinarith
  have hu' : (1 - δ)⁻¹ ≤ 1 + 2 * δ := by
    rw [← one_div, div_le_iff₀ hp]
    nlinarith
  change |gauge B (nearSquareGap_dir p z) - 1| ≤ 2 * δ
  exact abs_le.mpr ⟨by linarith [hr.1], by linarith⟩

private theorem nearSquareGap_face_convex {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B)
    (p : Fin 2 × Bool) :
    ConvexOn ℝ univ (faceGauge B p) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let r := gauge B (nearSquareGap_dir p x)
  let s := gauge B (nearSquareGap_dir p y)
  have hr : 0 < r := nearSquareGap_gauge_pos hd hd' h p x
  have hs : 0 < s := nearSquareGap_gauge_pos hd hd' h p y
  have ht : 0 < a * r + b * s := by
    rcases ha.eq_or_lt with ha' | ha'
    · rw [← ha', zero_mul, zero_add]
      exact mul_pos (by linarith) hs
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' hr) (mul_nonneg hb hs.le)
  have hx : r⁻¹ • nearSquareGap_dir p x ∈ B :=
    ((nearSquareGap_gauge_ray hd hd' h p x).2 r hr).mp le_rfl
  have hy : s⁻¹ • nearSquareGap_dir p y ∈ B :=
    ((nearSquareGap_gauge_ray hd hd' h p y).2 s hs).mp le_rfl
  have hu : gauge B (nearSquareGap_dir p (a * x + b * y)) ≤ a * r + b * s := by
    apply ((nearSquareGap_gauge_ray hd hd' h p _).2 _ ht).mpr
    rw [nearSquareGap_dir_affine p x y a b hab]
    exact nearSquareGap_mix h.1.convex hr hs ha hb ht hx hy
  change gauge B (nearSquareGap_dir p (a * x + b * y)) - 1 ≤
    a * (r - 1) + b * (s - 1)
  linarith

private theorem nearSquareGap_face_lip_aux {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B)
    (p : Fin 2 × Bool) (x y : ℝ) :
    faceGauge B p x - faceGauge B p y ≤ 2 * |x - y| := by
  by_cases he : x = y
  · simp [he]
  let r := gauge B (nearSquareGap_dir p y)
  let s := 2 * |x - y|
  have hr : 0 < r := nearSquareGap_gauge_pos hd hd' h p y
  have hs : 0 < s := by
    dsimp [s]
    exact mul_pos (by norm_num) (abs_pos.mpr (sub_ne_zero.mpr he))
  have hy : r⁻¹ • nearSquareGap_dir p y ∈ B :=
    ((nearSquareGap_gauge_ray hd hd' h p y).2 r hr).mp le_rfl
  have hdif : s⁻¹ • (nearSquareGap_dir p x - nearSquareGap_dir p y) ∈ B := by
    apply nearSquareGap_inner hd' h
    intro i
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hs,
      inv_mul_eq_div, div_le_iff₀ hs]
    have hi := nearSquareGap_dir_diff p x y i
    rw [Pi.sub_apply] at hi
    dsimp [s]
    nlinarith [mul_nonneg (show 0 ≤ 1 / 8 - δ by linarith) (abs_nonneg (x - y))]
  have ht : 0 < 1 * r + 1 * s := by linarith
  have hm := nearSquareGap_mix h.1.convex hr hs
    (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ 1 by norm_num) ht hy hdif
  simp only [one_mul, one_smul, add_sub_cancel] at hm
  have hu : gauge B (nearSquareGap_dir p x) ≤ r + s := by
    apply ((nearSquareGap_gauge_ray hd hd' h p x).2 _ (add_pos hr hs)).mpr
    convert hm using 2
  change (gauge B (nearSquareGap_dir p x) - 1) - (r - 1) ≤ s
  linarith

private theorem nearSquareGap_face_lip {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B)
    (p : Fin 2 × Bool) :
    LipschitzWith 2 (faceGauge B p) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  norm_num only [NNReal.coe_ofNat]
  refine abs_le.mpr ⟨?_, nearSquareGap_face_lip_aux hd hd' h p x y⟩
  have h' := nearSquareGap_face_lip_aux hd hd' h p y x
  rw [abs_sub_comm y x] at h'
  linarith

private theorem nearSquareGap_line_int {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1)) :
    IntervalIntegrable f volume (-1 : ℝ) 1 := by
  apply ContinuousOn.intervalIntegrable
  rwa [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private theorem nearSquareGap_line_mono {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1))
    (h : ∀ z ∈ Icc (-1 : ℝ) 1, f z ≤ g z) :
    lineMean f ≤ lineMean g := by
  unfold lineMean
  exact div_le_div_of_nonneg_right
    (intervalIntegral.integral_mono_on (by norm_num)
      (nearSquareGap_line_int hf) (nearSquareGap_line_int hg) h) (by norm_num)

private theorem nearSquareGap_line_add {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    lineMean (fun z => f z + g z) = lineMean f + lineMean g := by
  unfold lineMean
  rw [intervalIntegral.integral_add
    (nearSquareGap_line_int hf) (nearSquareGap_line_int hg)]
  ring

private theorem nearSquareGap_line_sub {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    lineMean (fun z => f z - g z) = lineMean f - lineMean g := by
  unfold lineMean
  rw [intervalIntegral.integral_sub
    (nearSquareGap_line_int hf) (nearSquareGap_line_int hg)]
  ring

private theorem nearSquareGap_line_mul (c : ℝ) (f : ℝ → ℝ) :
    lineMean (fun z => c * f z) = c * lineMean f := by
  unfold lineMean
  rw [intervalIntegral.integral_const_mul]
  ring

private theorem nearSquareGap_line_const (c : ℝ) :
    lineMean (fun _ => c) = c := by
  norm_num [lineMean, intervalIntegral.integral_const, smul_eq_mul]
  <;> ring

private theorem nearSquareGap_line_sq :
    lineMean (fun z => z ^ 2) = 1 / 3 := by
  norm_num [lineMean, integral_pow]

private theorem nearSquareGap_line_nonneg {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1 : ℝ) 1))
    (h : ∀ z ∈ Icc (-1 : ℝ) 1, 0 ≤ f z) :
    0 ≤ lineMean f := by
  rw [← nearSquareGap_line_const 0]
  exact nearSquareGap_line_mono continuousOn_const hf h

private theorem nearSquareGap_affine_moment (m b : ℝ) :
    lineMean (fun z => z * (1 - z ^ 2) * (m + b * z)) = 2 / 15 * b := by
  have he : (fun z : ℝ => z * (1 - z ^ 2) * (m + b * z)) =
      (fun z : ℝ => m * (z ^ 1 - z ^ 3) + b * (z ^ 2 - z ^ 4)) := by
    funext z
    ring
  rw [he, nearSquareGap_line_add, nearSquareGap_line_mul,
    nearSquareGap_line_mul, nearSquareGap_line_sub, nearSquareGap_line_sub]
  · simp only [lineMean, integral_pow]
    norm_num
    <;> ring
  all_goals fun_prop

private theorem nearSquareGap_slope_compare {f : ℝ → ℝ}
    (hf : Continuous f) (m b : ℝ) :
    |15 / 2 * lineMean (fun z => z * (1 - z ^ 2) * f z) - b| ≤
      15 / 2 * lineMean (fun z => |f z - m - b * z|) := by
  let e := fun z => f z - m - b * z
  let w := fun z : ℝ => z * (1 - z ^ 2)
  have ce : Continuous e := by dsimp [e]; fun_prop
  have cw : Continuous w := by dsimp [w]; fun_prop
  have hpoint : ∀ z ∈ Icc (-1 : ℝ) 1, |w z * e z| ≤ |e z| := by
    intro z hz
    have hz' : |z| ≤ 1 := abs_le.mpr hz
    have hz2 : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
    have hw : |w z| ≤ 1 := by
      dsimp [w]
      rw [abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - z ^ 2)]
      nlinarith [mul_nonneg (abs_nonneg z) (sq_nonneg z)]
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hw (abs_nonneg _)).trans (by simp)
  have hupper : lineMean (fun z => w z * e z) ≤ lineMean (fun z => |e z|) := by
    apply nearSquareGap_line_mono (by fun_prop) (by fun_prop)
    intro z hz
    exact (le_abs_self _).trans (hpoint z hz)
  have hlower : lineMean (fun z => (-1 : ℝ) * |e z|) ≤
      lineMean (fun z => w z * e z) := by
    apply nearSquareGap_line_mono (by fun_prop) (by fun_prop)
    intro z hz
    have ht := (abs_le.mp (hpoint z hz)).1
    linarith
  rw [nearSquareGap_line_mul] at hlower
  have heq : lineMean (fun z => w z * e z) =
      lineMean (fun z => z * (1 - z ^ 2) * f z) - 2 / 15 * b := by
    have he : (fun z => w z * e z) =
        (fun z => z * (1 - z ^ 2) * f z - z * (1 - z ^ 2) * (m + b * z)) := by
      funext z
      dsimp [w, e]
      ring
    rw [he, nearSquareGap_line_sub, nearSquareGap_affine_moment]
    all_goals fun_prop
  rw [heq] at hupper hlower
  change |15 / 2 * lineMean (fun z => z * (1 - z ^ 2) * f z) - b| ≤
    15 / 2 * lineMean (fun z => |e z|)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem nearSquareGap_change_slope {f : ℝ → ℝ}
    (hf : Continuous f) (m b : ℝ) :
    lineMean (fun z => |f z - m -
      (15 / 2 * lineMean (fun t => t * (1 - t ^ 2) * f t)) * z|) ≤
        9 * lineMean (fun z => |f z - m - b * z|) := by
  let s := 15 / 2 * lineMean (fun t => t * (1 - t ^ 2) * f t)
  have hs : |s - b| ≤ 15 / 2 * lineMean (fun z => |f z - m - b * z|) :=
    nearSquareGap_slope_compare hf m b
  have hm : lineMean (fun z => |f z - m - s * z|) ≤
      lineMean (fun z => |f z - m - b * z| + |s - b|) := by
    apply nearSquareGap_line_mono (by fun_prop) (by fun_prop)
    intro z hz
    have hz' : |z| ≤ 1 := abs_le.mpr hz
    calc
      |f z - m - s * z| = |(f z - m - b * z) + (-(s - b) * z)| := by
        congr 1
        ring
      _ ≤ |f z - m - b * z| + |-(s - b) * z| := abs_add_le _ _
      _ ≤ |f z - m - b * z| + |s - b| := by
        rw [abs_mul, abs_neg]
        exact add_le_add_right
          ((mul_le_mul_of_nonneg_left hz' (abs_nonneg _)).trans (by simp)) _
  rw [nearSquareGap_line_add, nearSquareGap_line_const] at hm
  · have hn : 0 ≤ lineMean (fun z => |f z - m - b * z|) :=
      nearSquareGap_line_nonneg (by fun_prop) (fun _ _ => abs_nonneg _)
    change lineMean (fun z => |f z - m - s * z|) ≤ _
    linarith
  all_goals fun_prop

private theorem nearSquareGap_coord {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x : Vec 1, f (x 0) ∂CubeLocal.Face.μ 1) = lineMean f := by
  rw [CubeLocal.Face.int_coord (0 : Fin 1) hf]
  unfold lineMean
  ring

private theorem nearSquareGap_faces {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B)
    (p : Fin 2 × Bool) :
    0 ≤ faceCost B p ∧
    lineMean (fun z => |faceGauge B p z - lineMean (faceGauge B p) -
      faceSlope B p * z|) ≤ 111375000 * faceCost B p := by
  let f := faceGauge B p
  let F : Vec 1 → ℝ := fun x => f (x 0)
  have hl : LipschitzWith 2 f := nearSquareGap_face_lip hd hd' h p
  have hf : Continuous f := hl.continuous
  have hc : ConvexOn ℝ univ f := nearSquareGap_face_convex hd hd' h p
  have hF : ConvexOn ℝ (CubeLocal.cube 1) F := by
    refine ⟨(CubeLocal.cube_body 1).convex, ?_⟩
    intro x _ y _ a b ha hb hab
    exact hc.2 (mem_univ (x 0)) (mem_univ (y 0)) ha hb hab
  have hproj : LipschitzWith 1 (fun x : Vec 1 => x 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    exact norm_le_pi_norm (x - y) 0
  have hFL : LipschitzWith 2 F := by
    simpa [F, Function.comp_def] using hl.comp hproj
  have ho : CubeLocal.Face.Osc F (4 * δ) := by
    intro x hx y hy
    have hx' := (CubeLocal.Face.bounds hx 0).1
    have hy' := (CubeLocal.Face.bounds hy 0).1
    have h1 := nearSquareGap_face_bound hd hd' h p (abs_le.mp hx')
    have h2 := nearSquareGap_face_bound hd hd' h p (abs_le.mp hy')
    change faceGauge B p (y 0) - faceGauge B p (x 0) ≤ _
    linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]
  have he := CubeLocal.Face.face_estimates_direct hF hFL.lipschitzOnWith ho
  have hL : CubeLocal.Face.L F = faceCost B p := by
    unfold CubeLocal.Face.L
    simp only [CubeLocal.Face.D, CubeLocal.sqNorm, Fin.sum_univ_one, Nat.cast_one]
    exact nearSquareGap_coord (f := fun z => (3 * z ^ 2 - 1) * f z) (by fun_prop)
  have hn : 0 ≤ faceCost B p := hL ▸ he.nonneg
  refine ⟨hn, ?_⟩
  let b := CubeLocal.Face.β F 0
  have hm : (∫ x, F x ∂CubeLocal.Face.μ 1) = lineMean f :=
    nearSquareGap_coord hf
  have herr : (∫ x, |CubeLocal.Face.error F x| ∂CubeLocal.Face.μ 1) =
      lineMean (fun z => |f z - lineMean f - b * z|) := by
    simp only [CubeLocal.Face.error, Fin.sum_univ_one, hm]
    exact nearSquareGap_coord
      (f := fun z => |f z - lineMean f - b * z|) (by fun_prop)
  have hgr : 0 ≤ ∫ x, CubeLocal.Face.len (CubeLocal.Face.residual F x)
      ∂CubeLocal.Face.μ 1 :=
    integral_nonneg (fun _ => CubeLocal.Face.len_nn _)
  have hfirst := he.first
  rw [herr, hL] at hfirst
  have hh := nearSquareGap_change_slope hf (lineMean f) b
  change lineMean (fun z => |f z - lineMean f -
    (15 / 2 * lineMean (fun t => t * (1 - t ^ 2) * f t)) * z|) ≤ _
  linarith

private theorem nearSquareGap_rad_bounds {δ f : ℝ}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (hf : |f| ≤ 2 * δ) :
    0 < 1 + f ∧ 1 / 2 ≤ (1 + f)⁻¹ ∧ (1 + f)⁻¹ ≤ 2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hf
  have hp : 0 < 1 + f := by linarith
  refine ⟨hp, ?_, ?_⟩
  · rw [← one_div, le_div_iff₀ hp]
    linarith
  · rw [← one_div, div_le_iff₀ hp]
    linarith

private theorem nearSquareGap_rad_cont {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B)
    (p : Fin 2 × Bool) :
    ContinuousOn (nearSquareGap_rad B p) (Icc (-1 : ℝ) 1) := by
  have hf := (nearSquareGap_face_lip hd hd' h p).continuous
  unfold nearSquareGap_rad
  apply ContinuousOn.inv₀ (by fun_prop)
  intro z hz
  exact (nearSquareGap_rad_bounds hd hd'
    (nearSquareGap_face_bound hd hd' h p hz)).1.ne'

private theorem nearSquareGap_rad_mem {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B)
    (p : Fin 2 × Bool) (z r : ℝ) (hr : 0 < r) :
    r • nearSquareGap_dir p z ∈ B ↔ r ≤ nearSquareGap_rad B p z := by
  have hp := nearSquareGap_gauge_pos hd hd' h p z
  have he := (nearSquareGap_gauge_ray hd hd' h p z).2 r⁻¹ (inv_pos.mpr hr)
  rw [inv_inv] at he
  rw [← he]
  have hrad : nearSquareGap_rad B p z = (gauge B (nearSquareGap_dir p z))⁻¹ := by
    unfold nearSquareGap_rad
    change (1 + (gauge B (nearSquareGap_dir p z) - 1))⁻¹ = _
    congr 1
    ring
  rw [hrad, ← one_div, ← one_div, le_div_iff₀ hr, le_div_iff₀ hp, mul_comm]

private theorem nearSquareGap_cube_eq : cube 2 = CubeLocal.cube 2 := by
  ext x
  change (∀ i, |x i| ≤ 1) ↔
    ((fun _ => (-1 : ℝ)) ≤ x ∧ x ≤ fun _ => (1 : ℝ))
  constructor
  · intro hx
    exact ⟨fun i => (abs_le.mp (hx i)).1, fun i => (abs_le.mp (hx i)).2⟩
  · rintro ⟨hl, hu⟩ i
    exact abs_le.mpr ⟨hl i, hu i⟩

private theorem nearSquareGap_cube_vol : volume.real (cube 2) = 4 := by
  rw [nearSquareGap_cube_eq]
  change CubeLocal.vol (CubeLocal.cube 2) = 4
  rw [CubeLocal.cube_vol]
  norm_num

private theorem nearSquareGap_cube_compact : IsCompact (cube 2) := by
  rw [nearSquareGap_cube_eq]
  exact (CubeLocal.cube_body 2).compact

private theorem nearSquareGap_cube_ray (p : Fin 2 × Bool) (z : ℝ)
    (hz : z ∈ Icc (-1 : ℝ) 1) (r : ℝ) (hr : 0 < r) :
    r • nearSquareGap_dir p z ∈ cube 2 ↔ r ≤ 1 := by
  constructor
  · intro hm
    have ht := hm p.1
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr,
      nearSquareGap_dir_main, mul_one] at ht
    exact ht
  · intro hr' i
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hr]
    have hv := (nearSquareGap_dir_bound p z i).trans
      (max_le le_rfl (abs_le.mpr hz))
    exact (mul_le_mul_of_nonneg_left hv hr.le).trans (by simpa using hr')

private def nearSquareGap_domain : Set (Vec 2) :=
  {x | 0 < x 0 ∧ x 1 ∈ Ioc (-1 : ℝ) 1}

private theorem nearSquareGap_domain_meas :
    MeasurableSet nearSquareGap_domain := by
  exact (measurableSet_lt measurable_const (measurable_pi_apply 0)).inter
    (measurableSet_Ioc.preimage (measurable_pi_apply 1))

private theorem nearSquareGap_iterated_aux
    (e : (ℝ × ℝ) ≃ᵐ Vec 2)
    (he : MeasurePreserving e (volume.prod volume) volume)
    (he0 : ∀ w, e w 0 = w.1) (he1 : ∀ w, e w 1 = w.2)
    (g : Vec 2 → ℝ) (hg : IntegrableOn g nearSquareGap_domain) :
    (∫ x in nearSquareGap_domain, g x) =
      ∫ z in (-1 : ℝ)..1, ∫ r in Ioi (0 : ℝ), g (e (r, z)) := by
  have hd := nearSquareGap_domain_meas
  have hi : Integrable (fun w => nearSquareGap_domain.indicator g (e w))
      (volume.prod volume) := by
    have hi' : Integrable (nearSquareGap_domain.indicator g)
        (Measure.map e (volume.prod volume)) := by
      rw [he.map_eq]
      exact hg.integrable_indicator hd
    rw [e.measurableEmbedding.integrable_map_iff] at hi'
    exact hi'
  rw [← integral_indicator hd,
    ← he.integral_comp e.measurableEmbedding,
    integral_prod_symm _ hi,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← integral_indicator measurableSet_Ioc]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ Ioc (-1 : ℝ) 1
  · rw [Set.indicator_of_mem hz, ← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae
    filter_upwards with r
    by_cases hr : 0 < r
    · have hx : e (r, z) ∈ nearSquareGap_domain := by
        simpa [nearSquareGap_domain, he0, he1] using And.intro hr hz
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show r ∈ Ioi (0 : ℝ) from hr)]
    · have hx : e (r, z) ∉ nearSquareGap_domain := by
        simp [nearSquareGap_domain, he0, hr]
      rw [Set.indicator_of_notMem hx,
        Set.indicator_of_notMem (show r ∉ Ioi (0 : ℝ) from hr)]
  · rw [Set.indicator_of_notMem hz]
    have hz' : ∀ r : ℝ, e (r, z) ∉ nearSquareGap_domain := by
      intro r hr
      apply hz
      have ht := hr.2
      rw [he1] at ht
      exact ht
    simp [Set.indicator_of_notMem, hz']

private theorem nearSquareGap_det (A : Vec 2 →L[ℝ] Vec 2) :
    A.det = A (Pi.single 0 1) 0 * A (Pi.single 1 1) 1 -
      A (Pi.single 1 1) 0 * A (Pi.single 0 1) 1 := by
  change LinearMap.det (A : Vec 2 →ₗ[ℝ] Vec 2) = _
  rw [← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp [LinearMap.toMatrix'_apply]

private theorem nearSquareGap_deriv (u v : Vec 2)
    (huv : |u 0 * v 1 - u 1 * v 0| = 1) (x : Vec 2) :
    ∃ A : Vec 2 →L[ℝ] Vec 2,
      HasFDerivAt (fun y : Vec 2 => y 0 • u + (y 0 * y 1) • v) A x ∧
        |A.det| = |x 0| := by
  let l : Vec 2 →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let m : Vec 2 →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  have hl : HasFDerivAt (fun y : Vec 2 => y 0) l x := l.hasFDerivAt
  have hm : HasFDerivAt (fun y : Vec 2 => y 1) m x := m.hasFDerivAt
  refine ⟨_, (hl.smul_const u).add ((hl.mul hm).smul_const v), ?_⟩
  rw [nearSquareGap_det]
  conv_rhs => rw [← mul_one |x 0|, ← huv, ← abs_mul]
  congr 1
  simp [l, m, Pi.single_apply, smul_eq_mul]
  <;> ring

private theorem nearSquareGap_sector (f : Vec 2 → ℝ) (hf : Integrable f)
    (u v : Vec 2) (L M : Vec 2 → ℝ)
    (huv : |u 0 * v 1 - u 1 * v 0| = 1)
    (hl : ∀ r s : ℝ, L (r • u + s • v) = r)
    (hm : ∀ r s : ℝ, M (r • u + s • v) = s)
    (hr : ∀ x, L x • u + M x • v = x) :
    (∫ x in {x | -L x < M x ∧ M x ≤ L x}, f x) =
      ∫ z in (-1 : ℝ)..1, ∫ r in Ioi (0 : ℝ),
        r * f (r • u + (r * z) • v) := by
  let F : Vec 2 → Vec 2 := fun x => x 0 • u + (x 0 * x 1) • v
  have hL (x : Vec 2) : L (F x) = x 0 := hl _ _
  have hM (x : Vec 2) : M (F x) = x 0 * x 1 := hm _ _
  have him : F '' nearSquareGap_domain = {x | -L x < M x ∧ M x ≤ L x} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change -L (F y) < M (F y) ∧ M (F y) ≤ L (F y)
      rw [hL, hM]
      obtain ⟨hy0, hy1, hy2⟩ := hy
      constructor
      · nlinarith [mul_lt_mul_of_pos_left hy1 hy0]
      · nlinarith [mul_le_mul_of_nonneg_left hy2 hy0.le]
    · rintro ⟨hx, hx'⟩
      have hp : 0 < L x := by linarith
      let y : Vec 2 := ![L x, M x / L x]
      have hy0 : y 0 = L x := rfl
      have hy1 : y 1 = M x / L x := rfl
      refine ⟨y, ?_, ?_⟩
      · change 0 < y 0 ∧ -1 < y 1 ∧ y 1 ≤ 1
        rw [hy0, hy1, lt_div_iff₀ hp, div_le_iff₀ hp]
        exact ⟨hp, by linarith, by linarith⟩
      · dsimp only [F]
        rw [hy0, hy1, mul_div_cancel₀ _ hp.ne']
        exact hr x
  have hinj : InjOn F nearSquareGap_domain := by
    intro x hx y _ hxy
    have h0 := congrArg L hxy
    have h1 := congrArg M hxy
    rw [hL, hL] at h0
    rw [hM, hM, ← h0] at h1
    have h1' := mul_left_cancel₀ hx.1.ne' h1
    funext i
    fin_cases i
    · exact h0
    · exact h1'
  choose A hA hdet using nearSquareGap_deriv u v huv
  have hd := nearSquareGap_domain_meas
  have hder : ∀ x ∈ nearSquareGap_domain,
      HasFDerivWithinAt F (A x) nearSquareGap_domain x :=
    fun x _ => (hA x).hasFDerivWithinAt
  have hi : IntegrableOn (fun x => |(A x).det| • f (F x)) nearSquareGap_domain := by
    exact (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume hd hder hinj f).mp hf.integrableOn
  let g : Vec 2 → ℝ := fun x => x 0 * f (F x)
  have heq : (fun x => |(A x).det| • f (F x)) =ᵐ[volume.restrict nearSquareGap_domain] g := by
    filter_upwards [ae_restrict_mem hd] with x hx
    simp only [g, hdet, abs_of_pos hx.1, smul_eq_mul]
  have hg : IntegrableOn g nearSquareGap_domain := Integrable.congr hi heq
  rw [← him, integral_image_eq_integral_abs_det_fderiv_smul volume hd hder hinj f,
    integral_congr_ae heq]
  have he := (volume_preserving_finTwoArrow ℝ).symm
  exact nearSquareGap_iterated_aux _ he (fun _ => rfl) (fun _ => rfl) g hg

set_option maxHeartbeats 800000 in
private theorem nearSquareGap_polar (f : Vec 2 → ℝ) (hf : Integrable f) :
    (∫ x, f x) = ∑ p : Fin 2 × Bool,
      ∫ z in (-1 : ℝ)..1, ∫ r in Ioi (0 : ℝ),
        r * f (r • nearSquareGap_dir p z) := by
  let A : Set (Vec 2) := {x | -x 0 < x 1 ∧ x 1 ≤ x 0}
  let B : Set (Vec 2) := {x | -(-x 0) < -x 1 ∧ -x 1 ≤ -x 0}
  let C : Set (Vec 2) := {x | -x 1 < -x 0 ∧ -x 0 ≤ x 1}
  let D : Set (Vec 2) := {x | -(-x 1) < x 0 ∧ x 0 ≤ -x 1}
  have h0 : Measurable (fun x : Vec 2 => x 0) := measurable_pi_apply 0
  have h1 : Measurable (fun x : Vec 2 => x 1) := measurable_pi_apply 1
  have ma : MeasurableSet A :=
    (measurableSet_lt h0.neg h1).inter (measurableSet_le h1 h0)
  have mb : MeasurableSet B :=
    (measurableSet_lt h0.neg.neg h1.neg).inter (measurableSet_le h1.neg h0.neg)
  have mc : MeasurableSet C :=
    (measurableSet_lt h1.neg h0.neg).inter (measurableSet_le h0.neg h1)
  have md : MeasurableSet D :=
    (measurableSet_lt h1.neg.neg h0).inter (measurableSet_le h0 h1.neg)
  have hsplit : (∫ x, f x) =
      ((∫ x in A, f x) + ∫ x in B, f x) +
      ((∫ x in C, f x) + ∫ x in D, f x) := by
    have hab : Integrable (fun x => A.indicator f x + B.indicator f x) :=
      (hf.indicator ma).add (hf.indicator mb)
    have hcd : Integrable (fun x => C.indicator f x + D.indicator f x) :=
      (hf.indicator mc).add (hf.indicator md)
    rw [← integral_indicator ma, ← integral_indicator mb,
      ← integral_indicator mc, ← integral_indicator md,
      ← integral_add (hf.indicator ma) (hf.indicator mb),
      ← integral_add (hf.indicator mc) (hf.indicator md),
      ← integral_add hab hcd]
    apply integral_congr_ae
    have hn : ∀ᵐ x : Vec 2, x ≠ 0 := by
      rw [ae_iff]
      simp
    filter_upwards [hn] with x hx
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      apply hx
      funext i
      fin_cases i
      · exact h.1
      · exact h.2
    simp only [Set.indicator, A, B, C, D, mem_setOf_eq]
    split_ifs <;> first | ring1 | (exfalso; grind)
  let u : Vec 2 := Pi.single 0 1
  let v : Vec 2 := Pi.single 1 1
  let J := fun (p : Fin 2 × Bool) (z : ℝ) =>
    ∫ r in Ioi (0 : ℝ), r * f (r • nearSquareGap_dir p z)
  have ht (a b : Vec 2) (p : Fin 2 × Bool) (k : ℝ)
      (hk : k = 1 ∨ k = -1)
      (he : ∀ r z : ℝ, r • a + (r * z) • b = r • nearSquareGap_dir p (k * z)) :
      (∫ z in (-1 : ℝ)..1, ∫ r in Ioi (0 : ℝ), r * f (r • a + (r * z) • b)) =
        ∫ z in (-1 : ℝ)..1, J p z := by
    calc
      _ = ∫ z in (-1 : ℝ)..1, J p (k * z) := by
        apply intervalIntegral.integral_congr
        intro z _
        dsimp only [J]
        apply integral_congr_ae
        filter_upwards with r
        rw [he]
      _ = _ := by
        rcases hk with rfl | rfl
        · simp
        · simp only [neg_one_mul]
          rw [intervalIntegral.integral_comp_neg, neg_neg]
  have ha : (∫ x in A, f x) = ∫ z in (-1 : ℝ)..1, J (0, true) z := by
    refine (nearSquareGap_sector f hf u v (fun x => x 0) (fun x => x 1)
      ?_ ?_ ?_ ?_).trans (ht u v (0, true) 1 (Or.inl rfl) ?_)
    · norm_num [u, v, Pi.single_apply]
    · intro r s
      norm_num [u, v, Pi.single_apply]
    · intro r s
      norm_num [u, v, Pi.single_apply]
    · intro x
      funext i
      fin_cases i <;> norm_num [u, v, Pi.single_apply]
    · intro r z
      funext i
      fin_cases i <;> norm_num [u, v, nearSquareGap_dir, Pi.single_apply] <;> ring
  have hb : (∫ x in B, f x) = ∫ z in (-1 : ℝ)..1, J (0, false) z := by
    refine (nearSquareGap_sector f hf (-u) (-v) (fun x => -x 0) (fun x => -x 1)
      ?_ ?_ ?_ ?_).trans (ht (-u) (-v) (0, false) 1 (Or.inl rfl) ?_)
    · norm_num [u, v, Pi.single_apply]
    · intro r s
      norm_num [u, v, Pi.single_apply]
    · intro r s
      norm_num [u, v, Pi.single_apply]
    · intro x
      funext i
      fin_cases i <;> norm_num [u, v, Pi.single_apply]
    · intro r z
      funext i
      fin_cases i <;> norm_num [u, v, nearSquareGap_dir, Pi.single_apply] <;> ring
  have hc : (∫ x in C, f x) = ∫ z in (-1 : ℝ)..1, J (1, true) z := by
    refine (nearSquareGap_sector f hf v (-u) (fun x => x 1) (fun x => -x 0)
      ?_ ?_ ?_ ?_).trans (ht v (-u) (1, true) (-1) (Or.inr rfl) ?_)
    · norm_num [u, v, Pi.single_apply]
    · intro r s
      norm_num [u, v, Pi.single_apply]
    · intro r s
      norm_num [u, v, Pi.single_apply]
    · intro x
      funext i
      fin_cases i <;> norm_num [u, v, Pi.single_apply]
    · intro r z
      funext i
      fin_cases i <;> norm_num [u, v, nearSquareGap_dir, Pi.single_apply] <;> ring
  have hd : (∫ x in D, f x) = ∫ z in (-1 : ℝ)..1, J (1, false) z := by
    refine (nearSquareGap_sector f hf (-v) u (fun x => -x 1) (fun x => x 0)
      ?_ ?_ ?_ ?_).trans (ht (-v) u (1, false) (-1) (Or.inr rfl) ?_)
    · norm_num [u, v, Pi.single_apply]
    · intro r s
      norm_num [u, v, Pi.single_apply]
    · intro r s
      norm_num [u, v, Pi.single_apply]
    · intro x
      funext i
      fin_cases i <;> norm_num [u, v, Pi.single_apply]
    · intro r z
      funext i
      fin_cases i <;> norm_num [u, v, nearSquareGap_dir, Pi.single_apply] <;> ring
  rw [hsplit, ha, hb, hc, hd]
  change _ = ∑ p : Fin 2 × Bool, ∫ z in (-1 : ℝ)..1, J p z
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fintype.sum_bool]
  <;> ring

private theorem nearSquareGap_radial_inner {K : Set (Vec 2)}
    (p : Fin 2 × Bool) (z R : ℝ) (hR : 0 ≤ R)
    (hm : ∀ r : ℝ, 0 < r → (r • nearSquareGap_dir p z ∈ K ↔ r ≤ R))
    (g : Vec 2 → ℝ) :
    (∫ r in Ioi (0 : ℝ), r * K.indicator g (r • nearSquareGap_dir p z)) =
      ∫ r in (0 : ℝ)..R, r * g (r • nearSquareGap_dir p z) := by
  rw [intervalIntegral.integral_of_le hR]
  have he : Ioc (0 : ℝ) R = Iic R ∩ Ioi (0 : ℝ) := by
    ext r
    simp only [mem_Ioc, mem_inter_iff, mem_Iic, mem_Ioi, and_comm]
  rw [he, ← Measure.restrict_restrict measurableSet_Iic,
    ← integral_indicator measurableSet_Iic]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr' : 0 < r := hr
  by_cases ht : r ≤ R
  · simp [Set.indicator_of_mem ((hm r hr').mpr ht), ht]
  · simp [Set.indicator_of_notMem (mt (hm r hr').mp ht), ht]

private theorem nearSquareGap_radial_volume {K : Set (Vec 2)}
    (hk : IsCompact K) (R : Fin 2 × Bool → ℝ → ℝ)
    (hp : ∀ p z, z ∈ Icc (-1 : ℝ) 1 → 0 ≤ R p z)
    (hm : ∀ p z, z ∈ Icc (-1 : ℝ) 1 → ∀ r : ℝ, 0 < r →
      (r • nearSquareGap_dir p z ∈ K ↔ r ≤ R p z)) :
    volume.real K = ∑ p, lineMean (fun z => R p z ^ 2) := by
  have hi : Integrable (K.indicator (fun _ => (1 : ℝ))) :=
    (integrableOn_const hk.measure_lt_top.ne).integrable_indicator hk.measurableSet
  have he := nearSquareGap_polar _ hi
  rw [integral_indicator hk.measurableSet, setIntegral_const,
    smul_eq_mul, mul_one] at he
  rw [he]
  apply Finset.sum_congr rfl
  intro p _
  unfold lineMean
  rw [← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
  dsimp only
  rw [nearSquareGap_radial_inner p z (R p z) (hp p z hz) (hm p z hz)]
  simp only [mul_one]
  rw [show (fun r : ℝ => r) = (fun r : ℝ => r ^ 1) by funext r; ring,
    integral_pow]
  norm_num

private theorem nearSquareGap_radial_moment {K : Set (Vec 2)}
    (hk : IsCompact K) (R : Fin 2 × Bool → ℝ → ℝ)
    (hp : ∀ p z, z ∈ Icc (-1 : ℝ) 1 → 0 ≤ R p z)
    (hm : ∀ p z, z ∈ Icc (-1 : ℝ) 1 → ∀ r : ℝ, 0 < r →
      (r • nearSquareGap_dir p z ∈ K ↔ r ≤ R p z)) :
    2 * (∫ x in K, sqNorm x) =
      ∑ p, lineMean (fun z => (1 + z ^ 2) * R p z ^ 4) := by
  have hc : Continuous (sqNorm (n := 2)) := by
    unfold sqNorm
    fun_prop
  have hi : Integrable (K.indicator sqNorm) :=
    (hc.continuousOn.integrableOn_compact hk).integrable_indicator hk.measurableSet
  have he := nearSquareGap_polar _ hi
  rw [integral_indicator hk.measurableSet] at he
  rw [he, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  unfold lineMean
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hz
  dsimp only
  rw [nearSquareGap_radial_inner p z (R p z) (hp p z hz) (hm p z hz)]
  have heq : (fun r : ℝ => r * sqNorm (r • nearSquareGap_dir p z)) =
      (fun r : ℝ => (1 + z ^ 2) * r ^ 3) := by
    funext r
    rw [nearSquareGap_dir_sq]
    ring
  rw [heq, intervalIntegral.integral_const_mul, integral_pow]
  norm_num
  <;> ring

private theorem nearSquareGap_volume {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B) :
    volume.real B = ∑ p, lineMean (fun z => nearSquareGap_rad B p z ^ 2) := by
  apply nearSquareGap_radial_volume h.1.compact (nearSquareGap_rad B)
  · intro p z hz
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (nearSquareGap_rad_bounds hd hd' (nearSquareGap_face_bound hd hd' h p hz)).2.1
  · intro p z _ r hr
    exact nearSquareGap_rad_mem hd hd' h p z r hr

private theorem nearSquareGap_moment {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B) :
    2 * (∫ x in B, sqNorm x) =
      ∑ p, lineMean (fun z => (1 + z ^ 2) * nearSquareGap_rad B p z ^ 4) := by
  apply nearSquareGap_radial_moment h.1.compact (nearSquareGap_rad B)
  · intro p z hz
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (nearSquareGap_rad_bounds hd hd' (nearSquareGap_face_bound hd hd' h p hz)).2.1
  · intro p z _ r hr
    exact nearSquareGap_rad_mem hd hd' h p z r hr

private theorem nearSquareGap_inter_volume {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B) :
    volume.real (B ∩ cube 2) =
      ∑ p, lineMean (fun z => (min (nearSquareGap_rad B p z) 1) ^ 2) := by
  apply nearSquareGap_radial_volume
    (h.1.compact.inter_right nearSquareGap_cube_compact.isClosed)
    (fun p z => min (nearSquareGap_rad B p z) 1)
  · intro p z hz
    apply le_min _ zero_le_one
    exact le_trans (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (nearSquareGap_rad_bounds hd hd' (nearSquareGap_face_bound hd hd' h p hz)).2.1
  · intro p z hz r hr
    rw [mem_inter_iff, nearSquareGap_rad_mem hd hd' h p z r hr,
      nearSquareGap_cube_ray p z hz r hr, le_min_iff]

private theorem nearSquareGap_volume_bound {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B) :
    1 ≤ volume.real B ∧ volume.real B ≤ 16 := by
  have hl : ∀ p, 1 / 4 ≤ lineMean (fun z => nearSquareGap_rad B p z ^ 2) := by
    intro p
    rw [← nearSquareGap_line_const (1 / 4)]
    have hc := nearSquareGap_rad_cont hd hd' h p
    apply nearSquareGap_line_mono continuousOn_const (hc.pow 2)
    intro z hz
    change 1 / 4 ≤ nearSquareGap_rad B p z ^ 2
    have hr : 1 / 2 ≤ nearSquareGap_rad B p z :=
      (nearSquareGap_rad_bounds hd hd' (nearSquareGap_face_bound hd hd' h p hz)).2.1
    nlinarith
  have hu : ∀ p, lineMean (fun z => nearSquareGap_rad B p z ^ 2) ≤ 4 := by
    intro p
    rw [← nearSquareGap_line_const 4]
    have hc := nearSquareGap_rad_cont hd hd' h p
    apply nearSquareGap_line_mono (hc.pow 2) continuousOn_const
    intro z hz
    change nearSquareGap_rad B p z ^ 2 ≤ 4
    have hr : 1 / 2 ≤ nearSquareGap_rad B p z ∧ nearSquareGap_rad B p z ≤ 2 :=
      (nearSquareGap_rad_bounds hd hd' (nearSquareGap_face_bound hd hd' h p hz)).2
    nlinarith [hr.1, hr.2]
  rw [nearSquareGap_volume hd hd' h]
  constructor
  · calc
      (1 : ℝ) = ∑ _p : Fin 2 × Bool, (1 / 4 : ℝ) := by norm_num
      _ ≤ _ := Finset.sum_le_sum (fun p _ => hl p)
  · calc
      _ ≤ ∑ _p : Fin 2 × Bool, (4 : ℝ) := Finset.sum_le_sum (fun p _ => hu p)
      _ = 16 := by norm_num

private theorem nearSquareGap_size_nonneg {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B) :
    0 ≤ faceSize B := by
  unfold faceSize
  apply Finset.sum_nonneg
  intro p _
  have hc := (nearSquareGap_face_lip hd hd' h p).continuous
  exact nearSquareGap_line_nonneg hc.abs.continuousOn (fun _ _ => abs_nonneg _)

private theorem nearSquareGap_size_point {f r : ℝ}
    (hr : 1 / 2 ≤ r) (he : (1 + f) * r = 1) :
    |f| ≤ 4 * (r ^ 2 + 1 - 2 * (min r 1) ^ 2) := by
  have hp : 0 < r := by linarith
  have he' : |f| * r = |1 - r| := by
    calc
      |f| * r = |f| * |r| := by rw [abs_of_pos hp]
      _ = |f * r| := (abs_mul _ _).symm
      _ = |1 - r| := by
        congr 1
        linarith
  have h1 : |f| ≤ 2 * |1 - r| := by
    nlinarith [mul_le_mul_of_nonneg_left hr (abs_nonneg f)]
  rcases le_total r 1 with h | h
  · rw [min_eq_left h]
    rw [abs_of_nonneg (by linarith : 0 ≤ 1 - r)] at h1
    nlinarith
  · rw [min_eq_right h]
    rw [abs_of_nonpos (by linarith : 1 - r ≤ 0)] at h1
    nlinarith

private theorem nearSquareGap_size_volume {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B) :
    faceSize B ≤ 4 * (volume.real B + 4 - 2 * volume.real (B ∩ cube 2)) := by
  have hp : ∀ p, lineMean (fun z => |faceGauge B p z|) ≤
      4 * (lineMean (fun z => nearSquareGap_rad B p z ^ 2) + 1 -
        2 * lineMean (fun z => (min (nearSquareGap_rad B p z) 1) ^ 2)) := by
    intro p
    have hc := (nearSquareGap_face_lip hd hd' h p).continuous
    have hr := nearSquareGap_rad_cont hd hd' h p
    have hm : ContinuousOn (fun z => min (nearSquareGap_rad B p z) 1)
        (Icc (-1 : ℝ) 1) := by fun_prop
    have ha : lineMean (fun z => |faceGauge B p z|) ≤
        lineMean (fun z => 4 * (nearSquareGap_rad B p z ^ 2 + 1 -
          2 * (min (nearSquareGap_rad B p z) 1) ^ 2)) := by
      apply nearSquareGap_line_mono hc.abs.continuousOn
        (continuousOn_const.mul (((hr.pow 2).add continuousOn_const).sub
          (continuousOn_const.mul (hm.pow 2))))
      intro z hz
      have hb := nearSquareGap_rad_bounds hd hd'
        (nearSquareGap_face_bound hd hd' h p hz)
      apply nearSquareGap_size_point hb.2.1
      exact mul_inv_cancel₀ hb.1.ne'
    rw [nearSquareGap_line_mul, nearSquareGap_line_sub,
      nearSquareGap_line_add, nearSquareGap_line_const,
      nearSquareGap_line_mul] at ha
    · exact ha
    all_goals fun_prop
  rw [nearSquareGap_volume hd hd' h, nearSquareGap_inter_volume hd hd' h]
  unfold faceSize
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hp p)
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum] at hs
  norm_num at hs
  exact hs

private theorem nearSquareGap_indicator_int {K : Set (Vec 2)}
    (hk : IsCompact K) (c : ℝ) :
    Integrable (K.indicator (fun _ => c)) :=
  (integrableOn_const hk.measure_lt_top.ne).integrable_indicator hk.measurableSet

private theorem nearSquareGap_indicator_one {K : Set (Vec 2)}
    (hk : IsCompact K) :
    (∫ x, K.indicator (fun _ => (1 : ℝ)) x) = volume.real K := by
  rw [integral_indicator hk.measurableSet, setIntegral_const, smul_eq_mul, mul_one]

private theorem nearSquareGap_tv_volume {B : Set (Vec 2)}
    (hk : IsCompact B) (hv : 1 ≤ volume.real B) (hv' : volume.real B ≤ 16) :
    volume.real B + 4 - 2 * volume.real (B ∩ cube 2) ≤
      32 * tv (unif B) (unif (cube 2)) := by
  let Q := cube 2
  let u : Set (Vec 2) → Vec 2 → ℝ := fun K => K.indicator (fun _ => 1)
  have hq : IsCompact Q := nearSquareGap_cube_compact
  have hi : IsCompact (B ∩ Q) := hk.inter_right hq.isClosed
  have hu : Integrable (unif B) := nearSquareGap_indicator_int hk _
  have hw : Integrable (unif Q) := nearSquareGap_indicator_int hq _
  have h1 : Integrable (u B) := nearSquareGap_indicator_int hk 1
  have h2 : Integrable (u Q) := nearSquareGap_indicator_int hq 1
  have h3 : Integrable (u (B ∩ Q)) := nearSquareGap_indicator_int hi 1
  have hv0 : 0 < volume.real B := by linarith
  have hvq : volume.real Q = 4 := nearSquareGap_cube_vol
  have hpoint : ∀ x, u B x + u Q x - 2 * u (B ∩ Q) x ≤
      16 * |unif B x - unif Q x| := by
    intro x
    by_cases hb : x ∈ B
    · by_cases hq' : x ∈ Q
      · have hi' : x ∈ B ∩ Q := ⟨hb, hq'⟩
        simp only [u, Set.indicator_of_mem hb, Set.indicator_of_mem hq',
          Set.indicator_of_mem hi']
        linarith [abs_nonneg (unif B x - unif Q x)]
      · have hinv : 1 ≤ 16 * (volume.real B)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ hv0]
          linarith
        simpa [u, unif, hb, hq', abs_of_pos (inv_pos.mpr hv0)] using hinv
    · by_cases hq' : x ∈ Q
      · norm_num [u, unif, hb, hq', hvq]
      · simp [u, unif, hb, hq']
  have ht := integral_mono ((h1.add h2).sub (h3.const_mul 2))
    ((hu.sub hw).abs.const_mul 16) hpoint
  change (∫ x, u B x + u Q x - 2 * u (B ∩ Q) x) ≤
    ∫ x, 16 * |unif B x - unif Q x| at ht
  have h12 : Integrable (fun x => u B x + u Q x) := h1.add h2
  have h23 : Integrable (fun x => 2 * u (B ∩ Q) x) := h3.const_mul 2
  rw [integral_sub h12 h23, integral_add h1 h2,
    integral_const_mul, integral_const_mul] at ht
  have he1 : (∫ x, u B x) = volume.real B := nearSquareGap_indicator_one hk
  have he2 : (∫ x, u Q x) = 4 := (nearSquareGap_indicator_one hq).trans hvq
  have he3 : (∫ x, u (B ∩ Q) x) = volume.real (B ∩ Q) :=
    nearSquareGap_indicator_one hi
  rw [he1, he2, he3] at ht
  change volume.real B + 4 - 2 * volume.real (B ∩ Q) ≤
    32 * ((∫ x, |unif B x - unif Q x|) / 2)
  linarith

private theorem nearSquareGap_tv {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B) :
    faceSize B ≤ 128 * tv (unif B) (unif (cube 2)) := by
  obtain ⟨hv, hv'⟩ := nearSquareGap_volume_bound hd hd' h
  have h1 := nearSquareGap_size_volume hd hd' h
  have h2 := nearSquareGap_tv_volume h.1.compact hv hv'
  linarith

private theorem nearSquareGap_unif_int {B : Set (Vec 2)}
    (hk : IsCompact B) (f : Vec 2 → ℝ) :
    (∫ x, f x * unif B x) = (∫ x in B, f x) * (volume.real B)⁻¹ := by
  have he : (fun x => f x * unif B x) =
      B.indicator (fun x => f x * (volume.real B)⁻¹) := by
    funext x
    by_cases hx : x ∈ B <;> simp [unif, hx]
  rw [he, integral_indicator hk.measurableSet, integral_mul_const]

private theorem nearSquareGap_entropy {B : Set (Vec 2)}
    (hk : IsCompact B) (hv : 0 < volume.real B) :
    entropy (unif B) = Real.log (volume.real B) := by
  have he : (fun x => unif B x * Real.log (unif B x)) =
      B.indicator (fun _ => (volume.real B)⁻¹ * Real.log ((volume.real B)⁻¹)) := by
    funext x
    by_cases hx : x ∈ B <;> simp [unif, hx]
  unfold entropy
  rw [he, integral_indicator hk.measurableSet, setIntegral_const, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ hv.ne', one_mul, Real.log_inv, neg_neg]

private theorem nearSquareGap_cov_trace {B : Set (Vec 2)}
    (hk : IsCompact B) (hv : 0 < volume.real B) :
    cov (unif B) 0 0 + cov (unif B) 1 1 ≤
      (∫ x in B, sqNorm x) * (volume.real B)⁻¹ := by
  have hdiag : ∀ i : Fin 2, cov (unif B) i i =
      (∫ x in B, x i ^ 2) * (volume.real B)⁻¹ - mean (unif B) i ^ 2 := by
    intro i
    let m := mean (unif B) i
    have hi : IntegrableOn (fun x : Vec 2 => x i) B :=
      (continuous_apply i).continuousOn.integrableOn_compact hk
    have hi2 : IntegrableOn (fun x : Vec 2 => x i ^ 2) B :=
      ((continuous_apply i).pow 2).continuousOn.integrableOn_compact hk
    have hc : IntegrableOn (fun _ : Vec 2 => m ^ 2) B :=
      integrableOn_const hk.measure_lt_top.ne
    have hm : m = (∫ x in B, x i) * (volume.real B)⁻¹ :=
      nearSquareGap_unif_int hk (fun x => x i)
    change (∫ x, (x i - m) * (x i - m) * unif B x) =
      (∫ x in B, x i ^ 2) * (volume.real B)⁻¹ - m ^ 2
    rw [nearSquareGap_unif_int hk (fun x => (x i - m) * (x i - m))]
    have he : (fun x : Vec 2 => (x i - m) * (x i - m)) =
        (fun x : Vec 2 => x i ^ 2 - (2 * m) * x i + m ^ 2) := by
      funext x
      ring
    have hil : IntegrableOn (fun x : Vec 2 => (2 * m) * x i) B :=
      hi.const_mul (2 * m)
    have his : IntegrableOn (fun x : Vec 2 => x i ^ 2 - (2 * m) * x i) B :=
      hi2.sub hil
    rw [he, integral_add his hc, integral_sub hi2 hil, integral_const_mul,
      setIntegral_const, smul_eq_mul]
    have hmv : (∫ x in B, x i) = m * volume.real B := by
      rw [hm, mul_assoc, inv_mul_cancel₀ hv.ne', mul_one]
    rw [hmv]
    field_simp
    <;> ring
  have h0 : IntegrableOn (fun x : Vec 2 => x 0 ^ 2) B :=
    ((continuous_apply (0 : Fin 2)).pow 2).continuousOn.integrableOn_compact hk
  have h1 : IntegrableOn (fun x : Vec 2 => x 1 ^ 2) B :=
    ((continuous_apply (1 : Fin 2)).pow 2).continuousOn.integrableOn_compact hk
  have he : (fun x : Vec 2 => sqNorm x) =
      (fun x : Vec 2 => x 0 ^ 2 + x 1 ^ 2) := by
    funext x
    simp [sqNorm, Fin.sum_univ_two]
  rw [hdiag 0, hdiag 1, he, integral_add h0 h1, add_mul]
  linarith [sq_nonneg (mean (unif B) 0), sq_nonneg (mean (unif B) 1)]

private theorem nearSquareGap_affine_sq_pos {B : Set (Vec 2)}
    (hb : ConvexBody B) (i j : Fin 2) (hij : i ≠ j) (a b t : ℝ) :
    0 < ∫ x in B, ((x i - a) - t * (x j - b)) ^ 2 := by
  let F : Vec 2 → ℝ := fun x => (x i - a) - t * (x j - b)
  have hc : Continuous F := by dsimp [F]; fun_prop
  have hi : IntegrableOn (fun x => F x ^ 2) B :=
    (hc.pow 2).continuousOn.integrableOn_compact hb.compact
  have hex : ∃ x ∈ interior B, F x ≠ 0 := by
    obtain ⟨x, hx⟩ := hb.interior_nonempty
    by_cases hfx : F x = 0
    · let P : ℝ → Vec 2 := fun s => x + s • Pi.single i 1
      have hp : Continuous P := by dsimp [P]; fun_prop
      have hp0 : P 0 ∈ interior B := by simpa [P] using hx
      have hn : P ⁻¹' interior B ∈ 𝓝 (0 : ℝ) :=
        hp.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hp0)
      obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hn
      have hm : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity : 0 < ε / 2)]
        linarith
      refine ⟨P (ε / 2), hsub hm, ?_⟩
      have he : F (P (ε / 2)) = F x + ε / 2 := by
        simp [P, F, Pi.single_apply, hij, Ne.symm hij]
        <;> ring
      rw [he, hfx, zero_add]
      positivity
    · exact ⟨x, hx, hfx⟩
  let U := {x : Vec 2 | 0 < F x ^ 2} ∩ interior B
  have hu : IsOpen U := (isOpen_lt continuous_const (hc.pow 2)).inter isOpen_interior
  have hne : U.Nonempty := by
    obtain ⟨x, hx, hfx⟩ := hex
    exact ⟨x, sq_pos_of_ne_zero hfx, hx⟩
  have hsub : U ⊆ B := fun _ hx => interior_subset hx.2
  have hs : U ⊆ Function.support (fun x => F x ^ 2) := by
    intro x hx
    exact ne_of_gt hx.1
  change 0 < ∫ x in B, F x ^ 2
  apply (integral_pos_iff_support_of_nonneg (fun x => sq_nonneg (F x)) hi).mpr
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [Measure.restrict_apply hu.measurableSet, inter_eq_self_of_subset_left hsub]
  exact hu.measure_pos volume hne

private theorem nearSquareGap_cov_quadratic {B : Set (Vec 2)}
    (hb : ConvexBody B) (hv : 0 < volume.real B)
    (i j : Fin 2) (hij : i ≠ j) (t : ℝ) :
    0 < cov (unif B) i i - 2 * t * cov (unif B) i j +
      t ^ 2 * cov (unif B) j j := by
  let m := mean (unif B)
  let g : Fin 2 → Vec 2 → ℝ := fun k x => x k - m k
  have hc (k : Fin 2) : Continuous (g k) := by dsimp [g]; fun_prop
  have hi (k l : Fin 2) : IntegrableOn (fun x => g k x * g l x) B :=
    ((hc k).mul (hc l)).continuousOn.integrableOn_compact hb.compact
  have he (k l : Fin 2) : cov (unif B) k l =
      (∫ x in B, g k x * g l x) * (volume.real B)⁻¹ :=
    nearSquareGap_unif_int hb.compact (fun x => g k x * g l x)
  have hp : 0 < ∫ x in B, (g i x - t * g j x) ^ 2 :=
    nearSquareGap_affine_sq_pos hb i j hij (m i) (m j) t
  have hf : (fun x => (g i x - t * g j x) ^ 2) =
      (fun x => g i x * g i x - 2 * t * (g i x * g j x) +
        t ^ 2 * (g j x * g j x)) := by
    funext x
    ring
  have hl : IntegrableOn (fun x => 2 * t * (g i x * g j x)) B :=
    (hi i j).const_mul (2 * t)
  have hs : IntegrableOn (fun x => g i x * g i x - 2 * t * (g i x * g j x)) B :=
    (hi i i).sub hl
  have hr : IntegrableOn (fun x => t ^ 2 * (g j x * g j x)) B :=
    (hi j j).const_mul (t ^ 2)
  rw [hf, integral_add hs hr, integral_sub (hi i i) hl,
    integral_const_mul, integral_const_mul] at hp
  rw [he i i, he i j, he j j]
  convert mul_pos hp (inv_pos.mpr hv) using 1
  <;> ring

private theorem nearSquareGap_cov_pos {B : Set (Vec 2)}
    (hb : ConvexBody B) (hv : 0 < volume.real B) :
    0 < (cov (unif B)).det := by
  let S := cov (unif B)
  have hs : S 1 0 = S 0 1 := by
    change (∫ x, (x 1 - mean (unif B) 1) * (x 0 - mean (unif B) 0) * unif B x) =
      ∫ x, (x 0 - mean (unif B) 0) * (x 1 - mean (unif B) 1) * unif B x
    apply integral_congr_ae
    filter_upwards with x
    ring
  have h11 : 0 < S 1 1 := by
    simpa [S] using nearSquareGap_cov_quadratic hb hv 1 0 (by decide) 0
  have hp := nearSquareGap_cov_quadratic hb hv 0 1 (by decide) (S 0 1 / S 1 1)
  change 0 < S 0 0 - 2 * (S 0 1 / S 1 1) * S 0 1 +
    (S 0 1 / S 1 1) ^ 2 * S 1 1 at hp
  have he : S 0 0 - 2 * (S 0 1 / S 1 1) * S 0 1 +
      (S 0 1 / S 1 1) ^ 2 * S 1 1 = S.det / S 1 1 := by
    rw [Matrix.det_fin_two, hs]
    field_simp
    <;> ring
  rw [he, lt_div_iff₀ h11, zero_mul] at hp
  exact hp

private theorem nearSquareGap_gap_moment {B : Set (Vec 2)}
    (hb : ConvexBody B) (hv : 0 < volume.real B) :
    4 * Real.log (volume.real B / 4) -
      2 * Real.log (3 / 8 * (∫ x in B, sqNorm x)) ≤ bodyGap B := by
  let v := volume.real B
  let J := ∫ x in B, sqNorm x
  let A := v / 4
  let M := 3 / 8 * J
  let S := cov (unif B)
  have hv' : 0 < v := hv
  have ha : 0 < A := by dsimp [A]; positivity
  have hd : 0 < S.det := nearSquareGap_cov_pos hb hv
  have hs : S 1 0 = S 0 1 := by
    change (∫ x, (x 1 - mean (unif B) 1) * (x 0 - mean (unif B) 0) * unif B x) =
      ∫ x, (x 0 - mean (unif B) 0) * (x 1 - mean (unif B) 1) * unif B x
    apply integral_congr_ae
    filter_upwards with x
    ring
  have hnn : ∀ i : Fin 2, 0 ≤ S i i := by
    intro i
    change 0 ≤ ∫ x, (x i - mean (unif B) i) *
      (x i - mean (unif B) i) * unif B x
    apply integral_nonneg
    intro x
    apply mul_nonneg (mul_self_nonneg _)
    by_cases hx : x ∈ B
    · simp [unif, hx, hv.le]
      <;> positivity
    · simp [unif, hx]
  have hdet : S.det ≤ ((S 0 0 + S 1 1) / 2) ^ 2 := by
    rw [Matrix.det_fin_two, hs]
    nlinarith [sq_nonneg (S 0 0 - S 1 1), sq_nonneg (S 0 1)]
  have ht : S 0 0 + S 1 1 ≤ J * v⁻¹ :=
    nearSquareGap_cov_trace hb.compact hv
  have ht0 : 0 < S 0 0 + S 1 1 := by
    have hh := add_nonneg (hnn 0) (hnn 1)
    by_contra! he
    have hz : S 0 0 + S 1 1 = 0 := le_antisymm he hh
    rw [hz] at hdet
    norm_num at hdet
    exact (not_lt_of_ge hdet) hd
  have hj : 0 < J := by
    by_contra! hj'
    have hj'' := mul_nonpos_of_nonpos_of_nonneg hj' (inv_nonneg.mpr hv'.le)
    linarith
  have hm : 0 < M := by dsimp [M]; positivity
  have he : J * v⁻¹ / 2 = M / (3 * A) := by
    dsimp [M, A]
    field_simp
    <;> ring
  have hd' : S.det ≤ (M / (3 * A)) ^ 2 := by
    rw [← he]
    exact hdet.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  have hl := Real.log_le_log hd hd'
  rw [Real.log_pow, Real.log_div hm.ne' (by positivity),
    Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) ha.ne'] at hl
  have hva : Real.log v = Real.log 4 + Real.log A := by
    rw [← Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) ha.ne']
    congr 1
    dsimp [A]
    ring
  have h12 : Real.log 12 = Real.log 4 + Real.log 3 := by
    rw [← Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)]
    norm_num
  unfold bodyGap gap
  rw [nearSquareGap_entropy hb.compact hv, h12]
  change 4 * Real.log A - 2 * Real.log M ≤
    2 * Real.log v - (↑(2 : ℕ) : ℝ) * (Real.log 4 + Real.log 3) - Real.log S.det
  rw [hva]
  norm_num only [Nat.cast_ofNat] at hl ⊢
  linarith

private theorem nearSquareGap_rad_fourth {δ f : ℝ}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (hf : |f| ≤ 2 * δ) :
    ((1 + f)⁻¹) ^ 4 ≤ 1 - 4 * f + 128 * δ * |f| := by
  let r := (1 + f)⁻¹
  obtain ⟨hp, hl, hu⟩ := nearSquareGap_rad_bounds hd hd' hf
  have hr : 1 / 2 ≤ r := hl
  have hr' : r ≤ 2 := hu
  have hr0 : 0 < r := by linarith
  have he : (1 + f) * r = 1 := mul_inv_cancel₀ hp.ne'
  have hdif : r - 1 = -(f * r) := by linarith
  have he2 : r - 1 + f = f ^ 2 * r := by
    nlinarith [congrArg (fun t : ℝ => f * t) he]
  have hf2 : f ^ 2 ≤ 2 * δ * |f| := by
    have h1 := mul_le_mul_of_nonneg_right hf (abs_nonneg f)
    rw [← sq_abs, sq] 
    exact h1
  have hd2 : (r - 1) ^ 2 ≤ 8 * δ * |f| := by
    rw [hdif, neg_sq, mul_pow]
    have hr2 : r ^ 2 ≤ 4 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hr2 (sq_nonneg f)]
  have hlin : r - 1 + f ≤ 4 * δ * |f| := by
    rw [he2]
    nlinarith [mul_le_mul_of_nonneg_left hr' (sq_nonneg f)]
  have hcoef : r ^ 2 + 2 * r + 3 ≤ 11 := by nlinarith
  have ht := mul_le_mul_of_nonneg_left hcoef (sq_nonneg (r - 1))
  have hex : r ^ 4 = 1 + 4 * (r - 1) +
      (r - 1) ^ 2 * (r ^ 2 + 2 * r + 3) := by ring
  change r ^ 4 ≤ _
  linarith [mul_nonneg hd (abs_nonneg f)]

private theorem nearSquareGap_log_point {A f : ℝ}
    (ha : 0 < A) (hf : 0 < 1 + f) :
    -2 * f ≤ Real.log A + ((1 + f)⁻¹) ^ 2 / A - 1 := by
  have hr : 0 < (1 + f)⁻¹ := inv_pos.mpr hf
  have hl := Real.log_le_sub_one_of_pos (div_pos (pow_pos hr 2) ha)
  rw [Real.log_div (pow_pos hr 2).ne' ha.ne', Real.log_pow, Real.log_inv] at hl
  have hf' := Real.log_le_sub_one_of_pos hf
  norm_num only [Nat.cast_ofNat] at hl
  linarith

private theorem nearSquareGap_expansion_point {δ A z f : ℝ}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (ha : 0 < A)
    (hz : z ∈ Icc (-1 : ℝ) 1) (hf : |f| ≤ 2 * δ) :
    2 * ((3 * z ^ 2 - 1) * f) - (400 * δ) * |f| ≤
      (4 * Real.log A - 5 / 2) + 3 / 2 * z ^ 2 +
        (4 / A) * ((1 + f)⁻¹) ^ 2 -
        3 / 2 * ((1 + z ^ 2) * ((1 + f)⁻¹) ^ 4) := by
  have hz2 : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
  have hr := nearSquareGap_rad_fourth hd hd' hf
  have hl := nearSquareGap_log_point ha (nearSquareGap_rad_bounds hd hd' hf).1
  have hm := mul_le_mul_of_nonneg_left hr (show 0 ≤ 1 + z ^ 2 by positivity)
  have hn := mul_le_mul_of_nonneg_right hz2 (mul_nonneg hd (abs_nonneg f))
  have he : (4 / A) * ((1 + f)⁻¹) ^ 2 = 4 * (((1 + f)⁻¹) ^ 2 / A) := by
    ring
  rw [he]
  linarith [mul_nonneg hd (abs_nonneg f)]

private theorem nearSquareGap_expansion_face {δ A : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B) (ha : 0 < A)
    (p : Fin 2 × Bool) :
    2 * faceCost B p - (400 * δ) * lineMean (fun z => |faceGauge B p z|) ≤
      (4 * Real.log A - 2) +
        (4 / A) * lineMean (fun z => nearSquareGap_rad B p z ^ 2) -
        3 / 2 * lineMean (fun z => (1 + z ^ 2) * nearSquareGap_rad B p z ^ 4) := by
  let f := faceGauge B p
  let r := nearSquareGap_rad B p
  let I := Icc (-1 : ℝ) 1
  have cf : Continuous f := (nearSquareGap_face_lip hd hd' h p).continuous
  have cr : ContinuousOn r I := nearSquareGap_rad_cont hd hd' h p
  have c1 : ContinuousOn (fun z => (3 * z ^ 2 - 1) * f z) I := by fun_prop
  have c2 : ContinuousOn (fun z => |f z|) I := cf.abs.continuousOn
  have c3 : ContinuousOn (fun z : ℝ => z ^ 2) I := by fun_prop
  have c4 : ContinuousOn (fun z => r z ^ 2) I := cr.pow 2
  have c5 : ContinuousOn (fun z => (1 + z ^ 2) * r z ^ 4) I :=
    (continuousOn_const.add c3).mul (cr.pow 4)
  have hc : ContinuousOn (fun z => (4 * Real.log A - 5 / 2) + 3 / 2 * z ^ 2) I :=
    continuousOn_const.add (continuousOn_const.mul c3)
  have hm : lineMean (fun z => 2 * ((3 * z ^ 2 - 1) * f z) -
      (400 * δ) * |f z|) ≤
      lineMean (fun z => (4 * Real.log A - 5 / 2) + 3 / 2 * z ^ 2 +
        (4 / A) * r z ^ 2 - 3 / 2 * ((1 + z ^ 2) * r z ^ 4)) := by
    apply nearSquareGap_line_mono
      ((continuousOn_const.mul c1).sub (continuousOn_const.mul c2))
      ((hc.add (continuousOn_const.mul c4)).sub (continuousOn_const.mul c5))
    intro z hz
    exact nearSquareGap_expansion_point hd hd' ha hz
      (nearSquareGap_face_bound hd hd' h p hz)
  rw [nearSquareGap_line_sub, nearSquareGap_line_mul, nearSquareGap_line_mul,
    nearSquareGap_line_sub, nearSquareGap_line_add, nearSquareGap_line_add,
    nearSquareGap_line_const, nearSquareGap_line_mul, nearSquareGap_line_sq,
    nearSquareGap_line_mul, nearSquareGap_line_mul] at hm
  · change 2 * lineMean (fun z => (3 * z ^ 2 - 1) * f z) -
      (400 * δ) * lineMean (fun z => |f z|) ≤
        (4 * Real.log A - 2) + (4 / A) * lineMean (fun z => r z ^ 2) -
          3 / 2 * lineMean (fun z => (1 + z ^ 2) * r z ^ 4)
    linarith
  all_goals
    change ContinuousOn _ I
    fun_prop

private theorem nearSquareGap_moment_pos {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B) :
    0 < ∫ x in B, sqNorm x := by
  have hp : ∀ p, (1 / 16 : ℝ) ≤
      lineMean (fun z => (1 + z ^ 2) * nearSquareGap_rad B p z ^ 4) := by
    intro p
    have hc := nearSquareGap_rad_cont hd hd' h p
    rw [← nearSquareGap_line_const (1 / 16)]
    apply nearSquareGap_line_mono continuousOn_const
      ((continuousOn_const.add (by fun_prop : ContinuousOn (fun z : ℝ => z ^ 2)
        (Icc (-1 : ℝ) 1))).mul (hc.pow 4))
    intro z hz
    have hr : 1 / 2 ≤ nearSquareGap_rad B p z :=
      (nearSquareGap_rad_bounds hd hd'
        (nearSquareGap_face_bound hd hd' h p hz)).2.1
    have hr4 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hr 4
    change 1 / 16 ≤ (1 + z ^ 2) * nearSquareGap_rad B p z ^ 4
    nlinarith [mul_nonneg (sq_nonneg z) (pow_nonneg
      (show 0 ≤ nearSquareGap_rad B p z by linarith) 4)]
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun p _ => hp p)
  rw [← nearSquareGap_moment hd hd' h] at hs
  norm_num at hs
  linarith

private theorem nearSquareGap_expansion {δ : ℝ} {B : Set (Vec 2)}
    (hd : 0 ≤ δ) (hd' : δ ≤ 1 / 8) (h : NearSquare δ B) :
    1 / 2 * ∑ p, faceCost B p - 100 * δ * faceSize B ≤ bodyGap B := by
  let A := volume.real B / 4
  let J := ∫ x in B, sqNorm x
  let M := 3 / 8 * J
  have hv : 0 < volume.real B := by
    linarith [(nearSquareGap_volume_bound hd hd' h).1]
  have ha : 0 < A := by dsimp [A]; positivity
  have hj : 0 < J := nearSquareGap_moment_pos hd hd' h
  have hm : 0 < M := by dsimp [M]; positivity
  have hs := Finset.sum_le_sum (s := Finset.univ)
    (fun p _ => nearSquareGap_expansion_face hd hd' h ha p)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib] at hs
  simp only [← Finset.mul_sum] at hs
  rw [← nearSquareGap_volume hd hd' h, ← nearSquareGap_moment hd hd' h] at hs
  have hc : (∑ _p : Fin 2 × Bool, (4 * Real.log A - 2)) =
      4 * (4 * Real.log A - 2) := by norm_num <;> ring
  rw [hc] at hs
  have he : (4 / A) * volume.real B = 16 := by
    dsimp [A]
    field_simp
    <;> ring
  rw [he] at hs
  have hg : 4 * Real.log A - 2 * Real.log M ≤ bodyGap B :=
    nearSquareGap_gap_moment h.1 hv
  have hl := Real.log_le_sub_one_of_pos hm
  change 2 * (∑ p, faceCost B p) - (400 * δ) * faceSize B ≤
    4 * (4 * Real.log A - 2) + 16 - 3 / 2 * (2 * J) at hs
  have hM : M = 3 / 8 * J := rfl
  linarith

/-- The gap of a body near the square, to first order. -/
theorem near_square_gap : ∃ δ₀ C : ℝ, 0 < δ₀ ∧ 0 < C ∧ ∀ (δ : ℝ) (B : Set (Vec 2)),
    0 ≤ δ → δ ≤ δ₀ → NearSquare δ B →
      (∀ p, 0 ≤ faceCost B p) ∧ (∀ p, lineMean (fun z => |faceGauge B p z -
        lineMean (faceGauge B p) - faceSlope B p * z|) ≤ C * faceCost B p) ∧
      faceSize B ≤ C * tv (unif B) (unif (cube 2)) ∧
      1 / 2 * ∑ p, faceCost B p - C * δ * faceSize B ≤ bodyGap B := by
  refine ⟨1 / 8, 111375000, by norm_num, by norm_num, ?_⟩
  intro δ B hd hd' h
  refine ⟨fun p => (nearSquareGap_faces hd hd' h p).1,
    fun p => (nearSquareGap_faces hd hd' h p).2, ?_, ?_⟩
  · have ht : 0 ≤ tv (unif B) (unif (cube 2)) := by
      unfold tv
      exact div_nonneg (integral_nonneg (fun _ => abs_nonneg _)) (by norm_num)
    exact (nearSquareGap_tv hd hd' h).trans
      (mul_le_mul_of_nonneg_right (by norm_num) ht)
  · have hs := nearSquareGap_size_nonneg hd hd' h
    have he := nearSquareGap_expansion hd hd' h
    linarith [mul_nonneg hd hs]

end CubeMarginal
