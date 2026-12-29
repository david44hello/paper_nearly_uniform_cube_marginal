-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.BoxZero
public import CubeMarginal.Core.MovingRegular

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

private lemma boxContinuous_isOpen_box (d : ℕ) (r : ℝ) : IsOpen (box d r) := by
  have h : box d r = ⋂ i : Fin d, (fun x : Vec d => ‖x i‖) ⁻¹' Iio r := by
    ext x
    simp [box, Real.norm_eq_abs]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Iio.preimage (continuous_apply i : Continuous fun x : Vec d => x i).norm

private lemma boxContinuous_entropy_unif {m : ℕ} {B : Set (Vec m)} (hB : ConvexBody B) :
    entropy (unif B) = Real.log (volume.real B) := by
  have hfun : (fun z : Vec m => unif B z * Real.log (unif B z)) =
      fun z : Vec m => unif B z * Real.log (volume.real B)⁻¹ := by
    ext z
    by_cases hz : z ∈ B <;> simp [unif, hz]
  rw [entropy, hfun, integral_mul_const, (unif_facts hB).2.2.2, one_mul, Real.log_inv, neg_neg]

private lemma boxContinuous_bodyGap {d m : ℕ} {r : ℝ} {F : Vec d → Set (Vec m)}
    (hr : 1 < r) (h : MovingBody r F) :
    ContinuousOn (fun x => bodyGap (F x)) (box d r) := by
  rcases moving_facts hr h with ⟨_, hvol, _, _, _, hpt⟩
  rcases moving_regular hr h with ⟨hreg, hfib⟩
  have hcov : ContinuousOn (fun x => cov (unif (F x))) (box d r) :=
    (Regular.cov_continuous hreg).congr fun x hx => congrArg cov (hfib x hx).2.2.symm
  have hdet : ContinuousOn (fun x => (cov (unif (F x))).det) (box d r) :=
    ((continuous_id : Continuous (id : Mat m → Mat m)).matrix_det).comp_continuousOn' hcov
  have hlog : ContinuousOn (fun x => Real.log (cov (unif (F x))).det) (box d r) :=
    hdet.log fun x hx => (hpt x hx).1.det_pos.ne'
  have hcomb : ContinuousOn
      (fun x => 2 * volLog F x - (m : ℝ) * Real.log 12 - Real.log (cov (unif (F x))).det)
      (box d r) :=
    ContinuousOn.sub (ContinuousOn.sub (ContinuousOn.mul continuousOn_const hvol)
      continuousOn_const) hlog
  refine hcomb.congr fun x hx => ?_
  change bodyGap (F x) =
    2 * volLog F x - (m : ℝ) * Real.log 12 - Real.log (cov (unif (F x))).det
  rw [bodyGap, gap, boxContinuous_entropy_unif (h.body x hx), volLog]

private lemma boxContinuous_convexBody_cube (m : ℕ) : ConvexBody (cube m) := by
  have hball : cube m = Metric.closedBall (0 : Vec m) 1 := by
    ext x
    rw [cube, mem_setOf_eq, Metric.mem_closedBall, dist_zero_right,
      pi_norm_le_iff_of_nonneg (x := x) (zero_le_one : (0 : ℝ) ≤ 1)]
    simp only [Real.norm_eq_abs]
  refine ⟨?_, ?_, ⟨0, ?_⟩⟩
  · rw [hball]
    exact isCompact_closedBall (0 : Vec m) 1
  · rw [hball]
    exact convex_closedBall (0 : Vec m) 1
  · rw [hball, mem_interior]
    exact ⟨Metric.ball (0 : Vec m) 1, Metric.ball_subset_closedBall, Metric.isOpen_ball,
      Metric.mem_ball_self zero_lt_one⟩

private lemma boxContinuous_convexBody_affine {m : ℕ} (T : Vec m ≃ₗ[ℝ] Vec m) (c : Vec m)
    {K : Set (Vec m)} (hK : ConvexBody K) : ConvexBody ((fun y => T y + c) '' K) := by
  let e : Vec m ≃ₜ Vec m :=
    { toFun := fun y => T y + c
      invFun := fun y => T.symm (y - c)
      left_inv := fun y => by simp
      right_inv := fun y => by simp
      continuous_toFun := T.toContinuousLinearEquiv.continuous.add continuous_const
      continuous_invFun := T.symm.toContinuousLinearEquiv.continuous.comp
        ((continuous_id : Continuous (id : Vec m → Vec m)).sub continuous_const) }
  refine ⟨hK.compact.image e.continuous, convex_iff_add_mem.2 ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, convex_iff_add_mem.1 hK.convex hx hy ha hb hab, ?_⟩
    calc
      T (a • x + b • y) + c = a • T x + b • T y + (a + b) • c := by
        rw [map_add, map_smul, map_smul, hab, one_smul]
      _ = a • (T x + c) + b • (T y + c) := by
        rw [add_smul, smul_add, smul_add]
        abel
  · change (interior (e '' K)).Nonempty
    rw [← e.image_interior]
    exact hK.interior_nonempty.image e

private lemma boxContinuous_convexBody_center {m : ℕ} {B : Set (Vec m)} (hB : ConvexBody B) :
    ConvexBody ((fun y => y - mean (unif B)) '' B) := by
  have heq : (fun y => y - mean (unif B)) '' B =
      (fun y => LinearEquiv.refl ℝ (Vec m) y + (-mean (unif B))) '' B := by
    simp [sub_eq_add_neg]
  rw [heq]
  exact boxContinuous_convexBody_affine (LinearEquiv.refl ℝ (Vec m)) (-mean (unif B)) hB

private lemma boxContinuous_volume_center {m : ℕ} (B : Set (Vec m)) :
    volume.real ((fun y => y - mean (unif B)) '' B) = volume.real B := by
  have hpre : (fun y => y - mean (unif B)) '' B = (fun y => y + mean (unif B)) ⁻¹' B := by
    ext z
    simp only [mem_image, mem_preimage]
    exact ⟨fun ⟨y, hy, hyz⟩ => by rwa [← hyz, sub_add_cancel],
      fun hz => ⟨z + mean (unif B), hz, add_sub_cancel_right _ _⟩⟩
  rw [measureReal_def, measureReal_def, hpre, measure_preimage_add_right]

private lemma boxContinuous_tv_center_cube {m : ℕ} (B : Set (Vec m)) (T : Vec m ≃ₗ[ℝ] Vec m) :
    tv (unif B) (unif ((fun x => T x + mean (unif B)) '' cube m)) =
      tv (unif ((fun y => y - mean (unif B)) '' B)) (unif (T '' cube m)) := by
  have h1 : (fun y => LinearEquiv.refl ℝ (Vec m) y + mean (unif B)) ''
      ((fun y => y - mean (unif B)) '' B) = B := by
    ext y
    simp only [LinearEquiv.refl_apply, mem_image]
    exact ⟨fun ⟨z, ⟨w, hw, hwz⟩, hzy⟩ => by rwa [← hzy, ← hwz, sub_add_cancel],
      fun hy => ⟨y - mean (unif B), ⟨y, hy, rfl⟩, sub_add_cancel _ _⟩⟩
  have h2 : (fun y => LinearEquiv.refl ℝ (Vec m) y + mean (unif B)) '' (T '' cube m) =
      (fun x => T x + mean (unif B)) '' cube m := by
    ext y
    simp only [LinearEquiv.refl_apply, mem_image]
    exact ⟨fun ⟨z, ⟨x, hx, hxz⟩, hzy⟩ => ⟨x, hx, by rw [hxz, hzy]⟩,
      fun ⟨x, hx, hxy⟩ => ⟨T x, ⟨x, hx, rfl⟩, hxy⟩⟩
  calc
    tv (unif B) (unif ((fun x => T x + mean (unif B)) '' cube m)) =
        tv (unif ((fun y => LinearEquiv.refl ℝ (Vec m) y + mean (unif B)) ''
            ((fun y => y - mean (unif B)) '' B)))
          (unif ((fun y => LinearEquiv.refl ℝ (Vec m) y + mean (unif B)) '' (T '' cube m))) := by
      rw [h1, h2]
    _ = tv (unif ((fun y => y - mean (unif B)) '' B)) (unif (T '' cube m)) :=
      tv_unif_image (LinearEquiv.refl ℝ (Vec m)) (mean (unif B))
        ((fun y => y - mean (unif B)) '' B) (T '' cube m)

private lemma boxContinuous_boxDist_sub_le {m : ℕ} {A B : Set (Vec m)}
    (hA : ConvexBody A) (hB : ConvexBody B) :
    boxDist A - boxDist B ≤
      tv (unif ((fun y => y - mean (unif A)) '' A))
        (unif ((fun y => y - mean (unif B)) '' B)) := by
  haveI : Nonempty (Vec m ≃ₗ[ℝ] Vec m) := ⟨LinearEquiv.refl ℝ (Vec m)⟩
  have hbddA : BddBelow (range fun T : Vec m ≃ₗ[ℝ] Vec m =>
      tv (unif A) (unif ((fun x => T x + mean (unif A)) '' cube m))) :=
    ⟨0, forall_mem_range.2 fun _ => tv_nonneg _ _⟩
  have hintA : Integrable (unif ((fun y => y - mean (unif A)) '' A)) :=
    (unif_facts (boxContinuous_convexBody_center hA)).2.2.1
  have hintB : Integrable (unif ((fun y => y - mean (unif B)) '' B)) :=
    (unif_facts (boxContinuous_convexBody_center hB)).2.2.1
  suffices hle : boxDist A -
      tv (unif ((fun y => y - mean (unif A)) '' A))
        (unif ((fun y => y - mean (unif B)) '' B)) ≤ boxDist B by linarith
  rw [show boxDist B =
      ⨅ T : Vec m ≃ₗ[ℝ] Vec m, tv (unif B) (unif ((fun x => T x + mean (unif B)) '' cube m))
    from rfl]
  refine le_ciInf fun T => ?_
  have hT_body : ConvexBody (T '' cube m) := by
    have heq : T '' cube m = (fun y => T y + 0) '' cube m := by simp
    rw [heq]
    exact boxContinuous_convexBody_affine T 0 (boxContinuous_convexBody_cube m)
  have hintT : Integrable (unif (T '' cube m)) := (unif_facts hT_body).2.2.1
  have h1 : boxDist A ≤ tv (unif A) (unif ((fun x => T x + mean (unif A)) '' cube m)) := by
    rw [boxDist]
    exact ciInf_le hbddA T
  rw [boxContinuous_tv_center_cube A T] at h1
  rw [boxContinuous_tv_center_cube B T]
  have htri : tv (unif ((fun y => y - mean (unif A)) '' A)) (unif (T '' cube m)) ≤
      tv (unif ((fun y => y - mean (unif A)) '' A))
        (unif ((fun y => y - mean (unif B)) '' B)) +
        tv (unif ((fun y => y - mean (unif B)) '' B)) (unif (T '' cube m)) :=
    tv_triangle hintA hintB hintT
  linarith

private lemma boxContinuous_abs_boxDist_sub_le {m : ℕ} {A B : Set (Vec m)}
    (hA : ConvexBody A) (hB : ConvexBody B) :
    |boxDist A - boxDist B| ≤
      tv (unif ((fun y => y - mean (unif A)) '' A))
        (unif ((fun y => y - mean (unif B)) '' B)) := by
  rw [abs_sub_le_iff]
  refine ⟨boxContinuous_boxDist_sub_le hA hB, ?_⟩
  rw [tv_comm]
  exact boxContinuous_boxDist_sub_le hB hA

private lemma boxContinuous_moving_finset {d m : ℕ} {r : ℝ} {F : Vec d → Set (Vec m)}
    (h : MovingBody r F) {ι : Type*} [DecidableEq ι] (s : Finset ι) (hne : s.Nonempty)
    (w : ι → ℝ) (a : ι → Vec d) (y : ι → Vec m)
    (hw0 : ∀ i ∈ s, 0 ≤ w i) (hw1 : ∑ i ∈ s, w i = 1)
    (ha : ∀ i ∈ s, a i ∈ box d r) (hy : ∀ i ∈ s, y i ∈ F (a i)) :
    (∑ i ∈ s, w i • a i) ∈ box d r ∧ (∑ i ∈ s, w i • y i) ∈ F (∑ i ∈ s, w i • a i) := by
  suffices H : ∀ (S : Finset ι) (w : ι → ℝ), S.Nonempty → (∀ i ∈ S, 0 ≤ w i) →
      ∑ i ∈ S, w i = 1 → (∀ i ∈ S, a i ∈ box d r) → (∀ i ∈ S, y i ∈ F (a i)) →
      (∑ i ∈ S, w i • a i) ∈ box d r ∧ (∑ i ∈ S, w i • y i) ∈ F (∑ i ∈ S, w i • a i) from
    H s w hne hw0 hw1 ha hy
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ hne'
    exact absurd hne' Finset.not_nonempty_empty
  | @insert j t hjt ih =>
    intro w _ hw0 hw1 ha hy
    rcases t.eq_empty_or_nonempty with rfl | htne
    · rw [Finset.sum_insert (f := w) hjt, Finset.sum_empty, add_zero] at hw1
      rw [Finset.sum_insert (f := fun i => w i • a i) hjt, Finset.sum_empty, add_zero,
        Finset.sum_insert (f := fun i => w i • y i) hjt, Finset.sum_empty, add_zero,
        hw1, one_smul, one_smul]
      exact ⟨ha j (Finset.mem_insert_self j ∅), hy j (Finset.mem_insert_self j ∅)⟩
    · let W : ℝ := ∑ i ∈ t, w i
      have hwj : w j + W = 1 := by rw [← hw1, Finset.sum_insert (f := w) hjt]
      have hwj0 : 0 ≤ w j := hw0 j (Finset.mem_insert_self j t)
      have hW0 : 0 ≤ W := Finset.sum_nonneg fun i hi => hw0 i (Finset.mem_insert_of_mem hi)
      rcases eq_or_lt_of_le hW0 with hWeq | hWpos
      · have hwt0 : ∀ i ∈ t, w i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
            hw0 i (Finset.mem_insert_of_mem hi)).1 hWeq.symm
        have hwj1 : w j = 1 := by linarith
        have hsa : ∑ i ∈ insert j t, w i • a i = a j := by
          rw [Finset.sum_insert (f := fun i => w i • a i) hjt, hwj1, one_smul,
            Finset.sum_eq_zero fun i hi => by rw [hwt0 i hi, zero_smul], add_zero]
        have hsy : ∑ i ∈ insert j t, w i • y i = y j := by
          rw [Finset.sum_insert (f := fun i => w i • y i) hjt, hwj1, one_smul,
            Finset.sum_eq_zero fun i hi => by rw [hwt0 i hi, zero_smul], add_zero]
        rw [hsa, hsy]
        exact ⟨ha j (Finset.mem_insert_self j t), hy j (Finset.mem_insert_self j t)⟩
      · have hWne : W ≠ 0 := hWpos.ne'
        have hw'0 : ∀ i ∈ t, 0 ≤ w i / W :=
          fun i hi => div_nonneg (hw0 i (Finset.mem_insert_of_mem hi)) hWpos.le
        have hw'1 : ∑ i ∈ t, w i / W = 1 := by
          rw [← Finset.sum_div, div_self hWne]
        obtain ⟨hat, hyt⟩ := ih (fun i => w i / W) htne hw'0 hw'1
          (fun i hi => ha i (Finset.mem_insert_of_mem hi))
          (fun i hi => hy i (Finset.mem_insert_of_mem hi))
        have hsa : ∑ i ∈ insert j t, w i • a i =
            (1 - W) • a j + W • ∑ i ∈ t, (w i / W) • a i := by
          rw [Finset.sum_insert (f := fun i => w i • a i) hjt,
            show 1 - W = w j by linarith, Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, mul_div_cancel₀ _ hWne]
        have hsy : ∑ i ∈ insert j t, w i • y i =
            (1 - W) • y j + W • ∑ i ∈ t, (w i / W) • y i := by
          rw [Finset.sum_insert (f := fun i => w i • y i) hjt,
            show 1 - W = w j by linarith, Finset.smul_sum]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [smul_smul, mul_div_cancel₀ _ hWne]
        rw [hsa, hsy]
        have habox : (1 - W) • a j + W • ∑ i ∈ t, (w i / W) • a i ∈ box d r := by
          intro k
          have hk1 : |(a j) k| < r := ha j (Finset.mem_insert_self j t) k
          have hk2 : |(∑ i ∈ t, (w i / W) • a i) k| < r := hat k
          have h1W : 0 ≤ 1 - W := by linarith
          calc
            |((1 - W) • a j + W • ∑ i ∈ t, (w i / W) • a i) k|
                = |(1 - W) * (a j) k + W * (∑ i ∈ t, (w i / W) • a i) k| := by
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            _ ≤ |(1 - W) * (a j) k| + |W * (∑ i ∈ t, (w i / W) • a i) k| := abs_add_le _ _
            _ = (1 - W) * |(a j) k| + W * |(∑ i ∈ t, (w i / W) • a i) k| := by
                rw [abs_mul, abs_mul, abs_of_nonneg h1W, abs_of_nonneg hWpos.le]
            _ < (1 - W) * r + W * r := by
                have hle1 : (1 - W) * |(a j) k| ≤ (1 - W) * r :=
                  mul_le_mul_of_nonneg_left hk1.le h1W
                have hlt2 : W * |(∑ i ∈ t, (w i / W) • a i) k| < W * r :=
                  mul_lt_mul_of_pos_left hk2 hWpos
                linarith
            _ = r := by ring
        exact ⟨habox, h.moving (a j) (ha j (Finset.mem_insert_self j t)) _ hat W
          ⟨hWpos.le, by linarith⟩ (y j) (hy j (Finset.mem_insert_self j t)) _ hyt⟩

private lemma boxContinuous_local_witness {d m : ℕ} {r : ℝ} {F : Vec d → Set (Vec m)}
    (h : MovingBody r F) {x₀ : Vec d} (hx₀ : x₀ ∈ box d r) :
    ∃ δ > 0, ∃ M₁ : ℝ, 0 ≤ M₁ ∧
      ∀ u : Vec d, ‖u - x₀‖ ≤ δ → u ∈ box d r ∧ ∃ z ∈ F u, ‖z‖ ≤ M₁ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (boxContinuous_isOpen_box d r) x₀ hx₀
  by_cases hd : d = 0
  · subst hd
    obtain ⟨z₀, hz₀⟩ := (h.body x₀ hx₀).interior_nonempty
    refine ⟨1, zero_lt_one, ‖z₀‖, norm_nonneg z₀, fun u _ => ?_⟩
    have hu : u = x₀ := Subsingleton.elim u x₀
    rw [hu]
    exact ⟨hx₀, z₀, interior_subset hz₀, le_rfl⟩
  · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd
    have hd_real : (0 : ℝ) < d := Nat.cast_pos.2 hd_pos
    have hd_ne : (d : ℝ) ≠ 0 := hd_real.ne'
    let δ : ℝ := ε / (2 * (d : ℝ))
    have hδ : 0 < δ := div_pos hε (mul_pos zero_lt_two hd_real)
    have hdδ : (d : ℝ) * δ = ε / 2 := by
      dsimp only [δ]
      field_simp [hd_ne]
    let pPos : Fin d → Vec d := fun i => x₀ + ((d : ℝ) * δ) • Pi.single i (1 : ℝ)
    let pNeg : Fin d → Vec d := fun i => x₀ - ((d : ℝ) * δ) • Pi.single i (1 : ℝ)
    have hsingle_norm : ∀ i : Fin d, ‖(Pi.single i (1 : ℝ) : Vec d)‖ ≤ 1 := by
      intro i
      refine (pi_norm_le_iff_of_nonneg (x := (Pi.single i (1 : ℝ) : Vec d))
        (zero_le_one : (0 : ℝ) ≤ 1)).2 fun j => ?_
      by_cases hij : j = i
      · subst hij
        rw [Pi.single_eq_same, norm_one]
      · rw [Pi.single_eq_of_ne (M := fun _ : Fin d => ℝ) hij (1 : ℝ), norm_zero]
        exact zero_le_one
    have hpPos_dist : ∀ i : Fin d, ‖pPos i - x₀‖ ≤ ε / 2 := by
      intro i
      have hsub : pPos i - x₀ = ((d : ℝ) * δ) • Pi.single i (1 : ℝ) := add_sub_cancel_left _ _
      rw [hsub, norm_smul, hdδ, Real.norm_of_nonneg (by positivity : 0 ≤ ε / 2)]
      exact mul_le_of_le_one_right (by positivity) (hsingle_norm i)
    have hpNeg_dist : ∀ i : Fin d, ‖pNeg i - x₀‖ ≤ ε / 2 := by
      intro i
      have hsub : pNeg i - x₀ = -(((d : ℝ) * δ) • Pi.single i (1 : ℝ)) := by
        dsimp only [pNeg]
        abel
      rw [hsub, norm_neg, norm_smul, hdδ, Real.norm_of_nonneg (by positivity : 0 ≤ ε / 2)]
      exact mul_le_of_le_one_right (by positivity) (hsingle_norm i)
    have hpPos : ∀ i : Fin d, pPos i ∈ box d r := fun i =>
      hball (Metric.mem_ball.2 (by
        rw [dist_eq_norm]
        exact (hpPos_dist i).trans_lt (half_lt_self hε)))
    have hpNeg : ∀ i : Fin d, pNeg i ∈ box d r := fun i =>
      hball (Metric.mem_ball.2 (by
        rw [dist_eq_norm]
        exact (hpNeg_dist i).trans_lt (half_lt_self hε)))
    choose zPos hzPos using fun i => (h.body (pPos i) (hpPos i)).interior_nonempty
    choose zNeg hzNeg using fun i => (h.body (pNeg i) (hpNeg i)).interior_nonempty
    let M₁ : ℝ := ∑ i : Fin d, (1 / (d : ℝ)) * (‖zPos i‖ + ‖zNeg i‖)
    have hM₁ : 0 ≤ M₁ := Finset.sum_nonneg fun i _ => by positivity
    refine ⟨δ, hδ, M₁, hM₁, fun u hu => ?_⟩
    let s : Fin d → ℝ := fun i => (u i - x₀ i + δ) / (2 * δ)
    have hs_mem : ∀ i : Fin d, s i ∈ Icc (0 : ℝ) 1 := by
      intro i
      have hui : |u i - x₀ i| ≤ δ := by
        simpa only [Real.norm_eq_abs, Pi.sub_apply] using (norm_le_pi_norm (u - x₀) i).trans hu
      rcases abs_le.1 hui with ⟨h1, h2⟩
      refine ⟨div_nonneg (by linarith) (by positivity), ?_⟩
      exact (div_le_one (by positivity : 0 < 2 * δ)).2 (by linarith)
    let a : Fin d → Vec d := fun i => (1 - s i) • pNeg i + s i • pPos i
    let y : Fin d → Vec m := fun i => (1 - s i) • zNeg i + s i • zPos i
    have ha_box : ∀ i ∈ (Finset.univ : Finset (Fin d)), a i ∈ box d r := by
      intro i _
      rcases hs_mem i with ⟨hs0, hs1⟩
      have hsub : a i - x₀ = (1 - s i) • (pNeg i - x₀) + s i • (pPos i - x₀) := by
        ext j
        dsimp only [a]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hnorm : ‖a i - x₀‖ ≤ ε / 2 := by
        rw [hsub]
        calc
          ‖(1 - s i) • (pNeg i - x₀) + s i • (pPos i - x₀)‖
              ≤ ‖(1 - s i) • (pNeg i - x₀)‖ + ‖s i • (pPos i - x₀)‖ := norm_add_le _ _
          _ = (1 - s i) * ‖pNeg i - x₀‖ + s i * ‖pPos i - x₀‖ := by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hs0]
          _ ≤ (1 - s i) * (ε / 2) + s i * (ε / 2) :=
              add_le_add (mul_le_mul_of_nonneg_left (hpNeg_dist i) (by linarith))
                (mul_le_mul_of_nonneg_left (hpPos_dist i) hs0)
          _ = ε / 2 := by ring
      exact hball (Metric.mem_ball.2 (by
        rw [dist_eq_norm]
        exact hnorm.trans_lt (half_lt_self hε)))
    have hy_mem : ∀ i ∈ (Finset.univ : Finset (Fin d)), y i ∈ F (a i) := fun i _ =>
      h.moving (pNeg i) (hpNeg i) (pPos i) (hpPos i) (s i) (hs_mem i)
        (zNeg i) (interior_subset (hzNeg i)) (zPos i) (interior_subset (hzPos i))
    haveI : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    have hw0 : ∀ i ∈ (Finset.univ : Finset (Fin d)), 0 ≤ (1 / (d : ℝ)) :=
      fun _ _ => by positivity
    have hw1 : ∑ _i ∈ (Finset.univ : Finset (Fin d)), (1 / (d : ℝ)) = 1 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one_div_cancel hd_ne]
    obtain ⟨hubox', hzmem'⟩ := boxContinuous_moving_finset h Finset.univ Finset.univ_nonempty
      (fun _ => 1 / (d : ℝ)) a y hw0 hw1 ha_box hy_mem
    have hsum_a : (∑ i : Fin d, (1 / (d : ℝ)) • a i) = u := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ i : Fin d, (1 / (d : ℝ)) * a i j =
          (1 / (d : ℝ)) * x₀ j + (u i - x₀ i) * (Pi.single i (1 : ℝ) : Vec d) j := by
        intro i
        have h2s : (2 * s i - 1) * δ = u i - x₀ i := by
          dsimp only [s]
          field_simp [hδ.ne']
          ring
        calc
          (1 / (d : ℝ)) * a i j
              = (1 / (d : ℝ)) * ((1 - s i) * (x₀ j - (d : ℝ) * δ * (Pi.single i (1 : ℝ) : Vec d) j) +
                  s i * (x₀ j + (d : ℝ) * δ * (Pi.single i (1 : ℝ) : Vec d) j)) := by
              dsimp only [a, pNeg, pPos]
              simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          _ = (1 / (d : ℝ)) * x₀ j +
                ((1 / (d : ℝ)) * (d : ℝ)) * ((2 * s i - 1) * δ) *
                  (Pi.single i (1 : ℝ) : Vec d) j := by ring
          _ = (1 / (d : ℝ)) * x₀ j + (u i - x₀ i) * (Pi.single i (1 : ℝ) : Vec d) j := by
              rw [one_div_mul_cancel hd_ne, one_mul, h2s]
      simp_rw [hterm, Finset.sum_add_distrib]
      have h1 : (∑ _i : Fin d, (1 / (d : ℝ)) * x₀ j) = x₀ j := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
          mul_one_div_cancel hd_ne, one_mul]
      have h2 : (∑ i : Fin d, (u i - x₀ i) * (Pi.single i (1 : ℝ) : Vec d) j) = u j - x₀ j := by
        rw [Finset.sum_eq_single j
          (fun i _ hij => by
            rw [Pi.single_eq_of_ne' (M := fun _ : Fin d => ℝ) hij (1 : ℝ), mul_zero])
          (fun hj => absurd (Finset.mem_univ j) hj)]
        rw [Pi.single_eq_same, mul_one]
      rw [h1, h2]
      ring
    rw [hsum_a] at hubox' hzmem'
    refine ⟨hubox', ∑ i : Fin d, (1 / (d : ℝ)) • y i, hzmem', ?_⟩
    calc
      ‖∑ i : Fin d, (1 / (d : ℝ)) • y i‖
          ≤ ∑ i : Fin d, ‖(1 / (d : ℝ)) • y i‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, (1 / (d : ℝ)) * ‖y i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ ∑ i : Fin d, (1 / (d : ℝ)) * (‖zPos i‖ + ‖zNeg i‖) := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rcases hs_mem i with ⟨hs0, hs1⟩
          calc
            ‖y i‖ ≤ ‖(1 - s i) • zNeg i‖ + ‖s i • zPos i‖ := norm_add_le _ _
            _ = (1 - s i) * ‖zNeg i‖ + s i * ‖zPos i‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
                  Real.norm_of_nonneg hs0]
            _ ≤ 1 * ‖zNeg i‖ + 1 * ‖zPos i‖ :=
                add_le_add (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
                  (mul_le_mul_of_nonneg_right hs1 (norm_nonneg _))
            _ = ‖zPos i‖ + ‖zNeg i‖ := by ring

private lemma boxContinuous_local_outer_bound {d m : ℕ} {r : ℝ} {F : Vec d → Set (Vec m)}
    (h : MovingBody r F) {x₀ : Vec d} (hx₀ : x₀ ∈ box d r) {δ M₁ : ℝ} (hM₁ : 0 ≤ M₁)
    (hloc : ∀ u : Vec d, ‖u - x₀‖ ≤ δ → u ∈ box d r ∧ ∃ z ∈ F u, ‖z‖ ≤ M₁) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ u : Vec d, ‖u - x₀‖ ≤ δ → ∀ y ∈ F u, ‖y‖ ≤ R := by
  obtain ⟨M₀, hM₀⟩ := (h.body x₀ hx₀).compact.isBounded.exists_norm_le
  refine ⟨2 * max M₀ 0 + M₁,
    add_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) hM₁, fun u hu y hy => ?_⟩
  have hu_box : u ∈ box d r := (hloc u hu).1
  let u' : Vec d := (2 : ℝ) • x₀ - u
  have hu' : ‖u' - x₀‖ ≤ δ := by
    have heq : u' - x₀ = -(u - x₀) := by
      dsimp only [u']
      rw [two_smul]
      abel
    rw [heq, norm_neg]
    exact hu
  obtain ⟨hu'_box, z', hz', hz'norm⟩ := hloc u' hu'
  have hmid_x : (1 - (1 / 2 : ℝ)) • u + (1 / 2 : ℝ) • u' = x₀ := by
    ext i
    dsimp only [u']
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hmid_y : (1 - (1 / 2 : ℝ)) • y + (1 / 2 : ℝ) • z' ∈ F x₀ := by
    rw [← hmid_x]
    exact h.moving u hu_box u' hu'_box (1 / 2) ⟨by norm_num, by norm_num⟩ y hy z' hz'
  let w : Vec m := (1 - (1 / 2 : ℝ)) • y + (1 / 2 : ℝ) • z'
  have hw : ‖w‖ ≤ max M₀ 0 := (hM₀ w hmid_y).trans (le_max_left _ _)
  have hy_eq : y = (2 : ℝ) • w - z' := by
    ext i
    dsimp only [w]
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  calc
    ‖y‖ = ‖(2 : ℝ) • w - z'‖ := by rw [hy_eq]
    _ ≤ ‖(2 : ℝ) • w‖ + ‖z'‖ := norm_sub_le _ _
    _ = 2 * ‖w‖ + ‖z'‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ ≤ 2 * max M₀ 0 + M₁ := by linarith

private lemma boxContinuous_eventually_mem_center {d m : ℕ} {r : ℝ} {F : Vec d → Set (Vec m)}
    (hr : 1 < r) (h : MovingBody r F) {x₀ : Vec d} (hx₀ : x₀ ∈ box d r) {y₀ : Vec m}
    (hy₀ : y₀ ∈ interior ((fun y => y - mean (unif (F x₀))) '' F x₀)) :
    ∀ᶠ x in 𝓝 x₀, y₀ ∈ (fun y => y - mean (unif (F x))) '' F x := by
  obtain ⟨ε, hε, hball₀⟩ := Metric.isOpen_iff.1 isOpen_interior y₀ hy₀
  let y₁ : Vec m := y₀ + mean (unif (F x₀))
  have hball₁ : Metric.ball y₁ ε ⊆ F x₀ := by
    intro w hw
    have hw₀ : w - mean (unif (F x₀)) ∈ Metric.ball y₀ ε := by
      rw [Metric.mem_ball, dist_eq_norm] at hw ⊢
      have heq : (w - mean (unif (F x₀))) - y₀ = w - y₁ := by
        dsimp only [y₁]
        abel
      rwa [heq]
    rcases interior_subset (hball₀ hw₀) with ⟨v, hvF, hvw⟩
    have hveq : v = w := by
      calc
        v = v - mean (unif (F x₀)) + mean (unif (F x₀)) :=
            (sub_add_cancel v (mean (unif (F x₀)))).symm
        _ = w - mean (unif (F x₀)) + mean (unif (F x₀)) :=
            congrArg (fun u => u + mean (unif (F x₀))) hvw
        _ = w := sub_add_cancel w (mean (unif (F x₀)))
    rwa [← hveq]
  obtain ⟨δ, hδ, M₁, hM₁, hloc⟩ := boxContinuous_local_witness h hx₀
  rcases moving_facts hr h with ⟨_, _, hmean_cont, _, _, _⟩
  have hmean_at : Tendsto (secMean F) (𝓝 x₀) (𝓝 (secMean F x₀)) :=
    hmean_cont.continuousAt ((boxContinuous_isOpen_box d r).mem_nhds hx₀)
  let C : ℝ := ‖y₁‖ + M₁ + 1
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  let η : ℝ := min ((1 / 2 : ℝ) * δ) (δ * (ε / (4 * C)))
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have ev1 : ∀ᶠ x in 𝓝 x₀, x ∈ Metric.ball x₀ η := Metric.ball_mem_nhds x₀ hη
  have ev2 : ∀ᶠ x in 𝓝 x₀, secMean F x ∈ Metric.ball (secMean F x₀) (ε / 4) :=
    hmean_at.eventually (Metric.ball_mem_nhds (secMean F x₀) (by positivity))
  filter_upwards [ev1, ev2] with x hx1 hx2
  rw [Metric.mem_ball, dist_eq_norm] at hx1 hx2
  suffices hyF : y₀ + secMean F x ∈ F x from
    ⟨y₀ + secMean F x, hyF, add_sub_cancel_right y₀ (mean (unif (F x)))⟩
  by_cases hxx₀ : x = x₀
  · subst hxx₀
    exact hball₁ (Metric.mem_ball_self hε)
  · have hn_pos : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hxx₀)
    have hn_ne : ‖x - x₀‖ ≠ 0 := hn_pos.ne'
    have hx_half : ‖x - x₀‖ < (1 / 2 : ℝ) * δ := lt_of_lt_of_le hx1 (min_le_left _ _)
    have hx_C : ‖x - x₀‖ < δ * (ε / (4 * C)) := lt_of_lt_of_le hx1 (min_le_right _ _)
    let t : ℝ := ‖x - x₀‖ / δ
    have ht_pos : 0 < t := div_pos hn_pos hδ
    have ht_half : t < 1 / 2 := (div_lt_iff₀ hδ).2 hx_half
    have htC : t * C < ε / 4 := by
      have h1 : t < ε / (4 * C) := by
        dsimp only [t]
        rw [div_lt_iff₀ hδ, mul_comm]
        exact hx_C
      calc
        t * C < (ε / (4 * C)) * C := mul_lt_mul_of_pos_right h1 hC
        _ = ε / 4 := by
            field_simp [hC.ne']
    let b : Vec d := x₀ + (δ / ‖x - x₀‖) • (x - x₀)
    have hb_norm : ‖b - x₀‖ ≤ δ := by
      have hsub : b - x₀ = (δ / ‖x - x₀‖) • (x - x₀) := add_sub_cancel_left _ _
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn_ne]
    obtain ⟨hb_box, z, hzF, hz_norm⟩ := hloc b hb_norm
    let w : Vec m := (1 - t)⁻¹ • (y₀ + secMean F x - t • z)
    have h1t_pos : 0 < 1 - t := by linarith
    have hxb : (1 - t) • x₀ + t • b = x := by
      have htd : t * (δ / ‖x - x₀‖) = 1 := by
        dsimp only [t]
        field_simp [hδ.ne', hn_ne]
      ext i
      dsimp only [b]
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      calc
        (1 - t) * x₀ i + t * (x₀ i + δ / ‖x - x₀‖ * (x i - x₀ i))
            = x₀ i + (t * (δ / ‖x - x₀‖)) * (x i - x₀ i) := by ring
        _ = x₀ i + 1 * (x i - x₀ i) := by rw [htd]
        _ = x i := by ring
    have hwz : (1 - t) • w + t • z = y₀ + secMean F x := by
      dsimp only [w]
      rw [smul_smul, mul_inv_cancel₀ h1t_pos.ne', one_smul, sub_add_cancel]
    have hw_ball : w ∈ Metric.ball y₁ ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hwy₁ : (1 - t) • (w - y₁) = (secMean F x - secMean F x₀) + t • (y₁ - z) := by
        have h1 : (1 - t) • w = y₀ + secMean F x - t • z := by
          dsimp only [w]
          rw [smul_smul, mul_inv_cancel₀ h1t_pos.ne', one_smul]
        rw [smul_sub, h1]
        ext i
        dsimp only [y₁, secMean]
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hmul : (1 - t) * ‖w - y₁‖ < (1 - t) * ε := by
        calc
          (1 - t) * ‖w - y₁‖ = ‖(1 - t) • (w - y₁)‖ := by
              rw [norm_smul, Real.norm_of_nonneg h1t_pos.le]
          _ = ‖(secMean F x - secMean F x₀) + t • (y₁ - z)‖ := by rw [hwy₁]
          _ ≤ ‖secMean F x - secMean F x₀‖ + ‖t • (y₁ - z)‖ := norm_add_le _ _
          _ = ‖secMean F x - secMean F x₀‖ + t * ‖y₁ - z‖ := by
              rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          _ ≤ ‖secMean F x - secMean F x₀‖ + t * (‖y₁‖ + ‖z‖) :=
              add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_sub_le _ _) ht_pos.le)
          _ ≤ ‖secMean F x - secMean F x₀‖ + t * C := by
              have hleC : ‖y₁‖ + ‖z‖ ≤ C := by
                dsimp only [C]
                linarith
              exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hleC ht_pos.le)
          _ < ε / 4 + ε / 4 := add_lt_add hx2 htC
          _ = (1 / 2) * ε := by ring
          _ < (1 - t) * ε := mul_lt_mul_of_pos_right (by linarith) hε
      exact lt_of_mul_lt_mul_left hmul h1t_pos.le
    rw [← hwz, ← hxb]
    exact h.moving x₀ hx₀ b hb_box t ⟨ht_pos.le, by linarith⟩ w (hball₁ hw_ball) z hzF

private lemma boxContinuous_eventually_notMem_center {d m : ℕ} {r : ℝ} {F : Vec d → Set (Vec m)}
    (hr : 1 < r) (h : MovingBody r F) {x₀ : Vec d} (hx₀ : x₀ ∈ box d r) {y₀ : Vec m}
    (hy₀ : y₀ ∉ closure ((fun y => y - mean (unif (F x₀))) '' F x₀)) :
    ∀ᶠ x in 𝓝 x₀, y₀ ∉ (fun y => y - mean (unif (F x))) '' F x := by
  obtain ⟨ε, hε, hball₀⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl y₀ hy₀
  let y₁ : Vec m := y₀ + secMean F x₀
  have hfar : ∀ w ∈ F x₀, ε ≤ ‖w - y₁‖ := by
    intro w hw
    have hw_cl : w - mean (unif (F x₀)) ∈
        closure ((fun y => y - mean (unif (F x₀))) '' F x₀) :=
      subset_closure ⟨w, hw, rfl⟩
    have hnot : w - mean (unif (F x₀)) ∉ Metric.ball y₀ ε := fun hmem => hball₀ hmem hw_cl
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
    have heq : (w - mean (unif (F x₀))) - y₀ = w - y₁ := by
      dsimp only [y₁, secMean]
      abel
    rwa [heq] at hnot
  obtain ⟨δ, hδ, M₁, hM₁, hloc⟩ := boxContinuous_local_witness h hx₀
  obtain ⟨R, hR₀, hR⟩ := boxContinuous_local_outer_bound h hx₀ hM₁ hloc
  rcases moving_facts hr h with ⟨_, _, hmean_cont, _, _, _⟩
  have hmean_at : Tendsto (secMean F) (𝓝 x₀) (𝓝 (secMean F x₀)) :=
    hmean_cont.continuousAt ((boxContinuous_isOpen_box d r).mem_nhds hx₀)
  let C : ℝ := R + M₁ + 1
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  let η : ℝ := min δ (δ * (ε / (2 * C)))
  have hη : 0 < η := lt_min hδ (by positivity)
  have ev1 : ∀ᶠ x in 𝓝 x₀, x ∈ Metric.ball x₀ η := Metric.ball_mem_nhds x₀ hη
  have ev2 : ∀ᶠ x in 𝓝 x₀, secMean F x ∈ Metric.ball (secMean F x₀) (ε / 2) :=
    hmean_at.eventually (Metric.ball_mem_nhds (secMean F x₀) (by positivity))
  filter_upwards [ev1, ev2] with x hx1 hx2
  rw [Metric.mem_ball, dist_eq_norm] at hx1 hx2
  rintro ⟨y, hyF, hy_eq⟩
  have hy_val : y = y₀ + secMean F x := by
    dsimp only [secMean]
    rw [← hy_eq, sub_add_cancel]
  by_cases hxx₀ : x = x₀
  · subst hxx₀
    have h0 : ε ≤ ‖y - y₁‖ := hfar y hyF
    have heq : y - y₁ = 0 := by
      rw [hy_val]
      exact sub_self y₁
    rw [heq, norm_zero] at h0
    linarith
  · have hn_pos : 0 < ‖x - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hxx₀)
    have hn_ne : ‖x - x₀‖ ≠ 0 := hn_pos.ne'
    have hx_δ : ‖x - x₀‖ ≤ δ := (lt_of_lt_of_le hx1 (min_le_left _ _)).le
    have hx_C : ‖x - x₀‖ < δ * (ε / (2 * C)) := lt_of_lt_of_le hx1 (min_le_right _ _)
    have hx_box : x ∈ box d r := (hloc x hx_δ).1
    have hy_norm : ‖y‖ ≤ R := hR x hx_δ y hyF
    have hden_pos : 0 < ‖x - x₀‖ + δ := by positivity
    let s : ℝ := ‖x - x₀‖ / (‖x - x₀‖ + δ)
    have hs_pos : 0 < s := div_pos hn_pos hden_pos
    have hs_lt1 : s < 1 := (div_lt_one hden_pos).2 (lt_add_of_pos_right _ hδ)
    have hs_le : s ≤ ‖x - x₀‖ / δ :=
      div_le_div_of_nonneg_left hn_pos.le hδ (by linarith)
    have hsC : s * C < ε / 2 := by
      have h1 : (‖x - x₀‖ / δ) < ε / (2 * C) := by
        rw [div_lt_iff₀ hδ, mul_comm]
        exact hx_C
      calc
        s * C ≤ (‖x - x₀‖ / δ) * C := mul_le_mul_of_nonneg_right hs_le hC.le
        _ < (ε / (2 * C)) * C := mul_lt_mul_of_pos_right h1 hC
        _ = ε / 2 := by
            field_simp [hC.ne']
    let b' : Vec d := x₀ - (δ / ‖x - x₀‖) • (x - x₀)
    have hb'_norm : ‖b' - x₀‖ ≤ δ := by
      have hsub : b' - x₀ = -((δ / ‖x - x₀‖) • (x - x₀)) := by
        dsimp only [b']
        abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hn_ne]
    obtain ⟨hb'_box, z', hz'F, hz'_norm⟩ := hloc b' hb'_norm
    have hxb' : (1 - s) • x + s • b' = x₀ := by
      have hsd : (1 - s) - s * (δ / ‖x - x₀‖) = 0 := by
        dsimp only [s]
        field_simp [hn_ne, hden_pos.ne']
        ring
      ext i
      dsimp only [b']
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      calc
        (1 - s) * x i + s * (x₀ i - δ / ‖x - x₀‖ * (x i - x₀ i))
            = x₀ i + ((1 - s) - s * (δ / ‖x - x₀‖)) * (x i - x₀ i) := by ring
        _ = x₀ i + 0 * (x i - x₀ i) := by rw [hsd]
        _ = x₀ i := by ring
    let w : Vec m := (1 - s) • y + s • z'
    have hwF : w ∈ F x₀ := by
      rw [← hxb']
      exact h.moving x hx_box b' hb'_box s ⟨hs_pos.le, hs_lt1.le⟩ y hyF z' hz'F
    have hfar_w : ε ≤ ‖w - y₁‖ := hfar w hwF
    have hwy₁ : w - y₁ = (secMean F x - secMean F x₀) + s • (z' - y) := by
      dsimp only [w, y₁]
      rw [hy_val]
      ext i
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hlt_w : ‖w - y₁‖ < ε := by
      calc
        ‖w - y₁‖ = ‖(secMean F x - secMean F x₀) + s • (z' - y)‖ := by rw [hwy₁]
        _ ≤ ‖secMean F x - secMean F x₀‖ + ‖s • (z' - y)‖ := norm_add_le _ _
        _ = ‖secMean F x - secMean F x₀‖ + s * ‖z' - y‖ := by
            rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
        _ ≤ ‖secMean F x - secMean F x₀‖ + s * (‖z'‖ + ‖y‖) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hs_pos.le)
        _ ≤ ‖secMean F x - secMean F x₀‖ + s * C := by
            have hleC : ‖z'‖ + ‖y‖ ≤ C := by
              dsimp only [C]
              linarith
            exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hleC hs_pos.le)
        _ < ε / 2 + ε / 2 := add_lt_add hx2 hsC
        _ = ε := by ring
    linarith

private lemma boxContinuous_tendsto_vol_center {d m : ℕ} {r : ℝ} {F : Vec d → Set (Vec m)}
    (hr : 1 < r) (h : MovingBody r F) {x₀ : Vec d} (hx₀ : x₀ ∈ box d r) :
    Tendsto (fun x => volume.real ((fun y => y - mean (unif (F x))) '' F x))
      (𝓝 x₀) (𝓝 (volume.real (F x₀))) := by
  rcases moving_facts hr h with ⟨_, hvol_cont, _, _, _, _⟩
  rcases moving_regular hr h with ⟨_, hfib⟩
  have hvol_at : Tendsto (volLog F) (𝓝 x₀) (𝓝 (volLog F x₀)) :=
    hvol_cont.continuousAt ((boxContinuous_isOpen_box d r).mem_nhds hx₀)
  have hexp : Tendsto (fun x => Real.exp (volLog F x)) (𝓝 x₀) (𝓝 (Real.exp (volLog F x₀))) :=
    (Real.continuous_exp.tendsto _).comp hvol_at
  have hexp₀ : Real.exp (volLog F x₀) = volume.real (F x₀) :=
    Real.exp_log (hfib x₀ hx₀).2.1
  rw [hexp₀] at hexp
  refine hexp.congr' ?_
  filter_upwards [(boxContinuous_isOpen_box d r).mem_nhds hx₀] with x hx
  rw [boxContinuous_volume_center, volLog, Real.exp_log (hfib x hx).2.1]

private lemma boxContinuous_tendsto_unif_center_ae {d m : ℕ} {r : ℝ} {F : Vec d → Set (Vec m)}
    (hr : 1 < r) (h : MovingBody r F) {x₀ : Vec d} (hx₀ : x₀ ∈ box d r) :
    ∀ᵐ y ∂(volume : Measure (Vec m)),
      Tendsto (fun x => unif ((fun z => z - mean (unif (F x))) '' F x) y) (𝓝 x₀)
        (𝓝 (unif ((fun z => z - mean (unif (F x₀))) '' F x₀) y)) := by
  have hv₀ : 0 < volume.real (F x₀) := ((moving_regular hr h).2 x₀ hx₀).2.1
  have ht_inv : Tendsto (fun x => (volume.real ((fun z => z - mean (unif (F x))) '' F x))⁻¹)
      (𝓝 x₀) (𝓝 (volume.real ((fun z => z - mean (unif (F x₀))) '' F x₀))⁻¹) := by
    rw [boxContinuous_volume_center (F x₀)]
    exact (boxContinuous_tendsto_vol_center hr h hx₀).inv₀ hv₀.ne'
  let S₀ : Set (Vec m) := (fun z => z - mean (unif (F x₀))) '' F x₀
  have hnull : (volume : Measure (Vec m)) (frontier S₀) = 0 :=
    (boxContinuous_convexBody_center (h.body x₀ hx₀)).convex.addHaar_frontier
      (volume : Measure (Vec m))
  filter_upwards [compl_mem_ae_iff.2 hnull] with y hy
  by_cases hy_int : y ∈ interior S₀
  · have hy_mem : y ∈ S₀ := interior_subset hy_int
    have hu₀ : unif S₀ y = (volume.real S₀)⁻¹ := Set.indicator_of_mem hy_mem _
    change Tendsto (fun x => unif ((fun z => z - mean (unif (F x))) '' F x) y) (𝓝 x₀)
      (𝓝 (unif S₀ y))
    rw [hu₀]
    refine ht_inv.congr' ?_
    filter_upwards [boxContinuous_eventually_mem_center hr h hx₀ hy_int] with x hx
    exact (Set.indicator_of_mem hx fun _ =>
      (volume.real ((fun z => z - mean (unif (F x))) '' F x))⁻¹).symm
  · have hy_cl : y ∉ closure S₀ := fun hcl => hy ⟨hcl, hy_int⟩
    have hy_notMem : y ∉ S₀ := fun hmem => hy_cl (subset_closure hmem)
    have hu₀ : unif S₀ y = 0 := Set.indicator_of_notMem hy_notMem _
    change Tendsto (fun x => unif ((fun z => z - mean (unif (F x))) '' F x) y) (𝓝 x₀)
      (𝓝 (unif S₀ y))
    rw [hu₀]
    refine (tendsto_const_nhds : Tendsto (fun _ : Vec d => (0 : ℝ)) (𝓝 x₀) (𝓝 0)).congr' ?_
    filter_upwards [boxContinuous_eventually_notMem_center hr h hx₀ hy_cl] with x hx
    exact (Set.indicator_of_notMem hx _).symm

private lemma boxContinuous_tendsto_tv_center {d m : ℕ} {r : ℝ} {F : Vec d → Set (Vec m)}
    (hr : 1 < r) (h : MovingBody r F) {x₀ : Vec d} (hx₀ : x₀ ∈ box d r) :
    Tendsto (fun x => tv (unif ((fun z => z - mean (unif (F x))) '' F x))
        (unif ((fun z => z - mean (unif (F x₀))) '' F x₀)))
      (𝓝 x₀) (𝓝 0) := by
  obtain ⟨δ, hδ, M₁, hM₁, hloc⟩ := boxContinuous_local_witness h hx₀
  obtain ⟨R, _, hR⟩ := boxContinuous_local_outer_bound h hx₀ hM₁ hloc
  rcases moving_facts hr h with ⟨_, _, hmean_cont, _, _, _⟩
  have hmean_at : Tendsto (secMean F) (𝓝 x₀) (𝓝 (secMean F x₀)) :=
    hmean_cont.continuousAt ((boxContinuous_isOpen_box d r).mem_nhds hx₀)
  let v₀ : ℝ := volume.real (F x₀)
  have hv₀ : 0 < v₀ := ((moving_regular hr h).2 x₀ hx₀).2.1
  let R_big : ℝ := R + ‖secMean F x₀‖ + 1
  let B_ball : Set (Vec m) := Metric.closedBall 0 R_big
  let bound : Vec m → ℝ := B_ball.indicator fun _ => 4 / v₀
  have hpoint_le : ∀ u : Vec d, ‖u - x₀‖ ≤ δ → ‖secMean F u - secMean F x₀‖ ≤ 1 →
      v₀ / 2 ≤ volume.real ((fun z => z - mean (unif (F u))) '' F u) →
      ∀ y : Vec m, 0 ≤ unif ((fun z => z - mean (unif (F u))) '' F u) y ∧
        unif ((fun z => z - mean (unif (F u))) '' F u) y ≤
          B_ball.indicator (fun _ => 2 / v₀) y := by
    intro u hu_δ hu_mean hu_vol y
    by_cases hy : y ∈ (fun z => z - mean (unif (F u))) '' F u
    · rcases hy with ⟨z, hzF, rfl⟩
      have hz_norm : ‖z‖ ≤ R := hR u hu_δ z hzF
      have hm_norm : ‖mean (unif (F u))‖ ≤ ‖secMean F x₀‖ + 1 := by
        change ‖secMean F u‖ ≤ ‖secMean F x₀‖ + 1
        calc
          ‖secMean F u‖ = ‖(secMean F u - secMean F x₀) + secMean F x₀‖ := by
            rw [sub_add_cancel]
          _ ≤ ‖secMean F u - secMean F x₀‖ + ‖secMean F x₀‖ := norm_add_le _ _
          _ ≤ 1 + ‖secMean F x₀‖ := add_le_add hu_mean le_rfl
          _ = ‖secMean F x₀‖ + 1 := add_comm _ _
      have hy_ball : z - mean (unif (F u)) ∈ B_ball := by
        rw [Metric.mem_closedBall, dist_zero_right]
        calc
          ‖z - mean (unif (F u))‖ ≤ ‖z‖ + ‖mean (unif (F u))‖ := norm_sub_le _ _
          _ ≤ R + (‖secMean F x₀‖ + 1) := add_le_add hz_norm hm_norm
          _ = R_big := by
              dsimp only [R_big]
              ring
      have hy_mem : z - mean (unif (F u)) ∈ (fun w => w - mean (unif (F u))) '' F u :=
        ⟨z, hzF, rfl⟩
      rw [unif, Set.indicator_of_mem hy_mem, Set.indicator_of_mem hy_ball]
      have hvu_pos : 0 < volume.real ((fun w => w - mean (unif (F u))) '' F u) :=
        lt_of_lt_of_le (half_pos hv₀) hu_vol
      refine ⟨inv_nonneg.2 hvu_pos.le, ?_⟩
      calc
        (volume.real ((fun w => w - mean (unif (F u))) '' F u))⁻¹
            ≤ (v₀ / 2)⁻¹ := inv_anti₀ (half_pos hv₀) hu_vol
        _ = 2 / v₀ := inv_div v₀ 2
    · rw [unif, Set.indicator_of_notMem hy]
      exact ⟨le_rfl, Set.indicator_nonneg (fun _ _ => by positivity) y⟩
  have hmeas : ∀ᶠ x in 𝓝 x₀, Integrable
      (fun y : Vec m => |unif ((fun z => z - mean (unif (F x))) '' F x) y -
        unif ((fun z => z - mean (unif (F x₀))) '' F x₀) y|) volume := by
    filter_upwards [(boxContinuous_isOpen_box d r).mem_nhds hx₀] with x hx
    have hint_x : Integrable (unif ((fun z => z - mean (unif (F x))) '' F x)) :=
      (unif_facts (boxContinuous_convexBody_center (h.body x hx))).2.2.1
    have hint_0 : Integrable (unif ((fun z => z - mean (unif (F x₀))) '' F x₀)) :=
      (unif_facts (boxContinuous_convexBody_center (h.body x₀ hx₀))).2.2.1
    simpa only [Real.norm_eq_abs] using (hint_x.sub' hint_0).norm
  have hdom : ∀ᶠ x in 𝓝 x₀, ∀ᵐ y ∂(volume : Measure (Vec m)),
      ‖|unif ((fun z => z - mean (unif (F x))) '' F x) y -
        unif ((fun z => z - mean (unif (F x₀))) '' F x₀) y|‖ ≤ bound y := by
    have ev_δ : ∀ᶠ x in 𝓝 x₀, x ∈ Metric.ball x₀ δ := Metric.ball_mem_nhds x₀ hδ
    have ev_mean : ∀ᶠ x in 𝓝 x₀, secMean F x ∈ Metric.ball (secMean F x₀) 1 :=
      hmean_at.eventually (Metric.ball_mem_nhds (secMean F x₀) zero_lt_one)
    have ev_vol : ∀ᶠ x in 𝓝 x₀,
        volume.real ((fun z => z - mean (unif (F x))) '' F x) ∈ Ioi (v₀ / 2) :=
      (boxContinuous_tendsto_vol_center hr h hx₀).eventually (Ioi_mem_nhds (half_lt_self hv₀))
    filter_upwards [ev_δ, ev_mean, ev_vol] with x hx_δ hx_mean hx_vol
    rw [Metric.mem_ball, dist_eq_norm] at hx_δ hx_mean
    rw [mem_Ioi] at hx_vol
    refine Eventually.of_forall fun y => ?_
    obtain ⟨hx_nn, hx_le⟩ := hpoint_le x hx_δ.le hx_mean.le hx_vol.le y
    have hv₀_le : v₀ / 2 ≤ volume.real ((fun z => z - mean (unif (F x₀))) '' F x₀) := by
      rw [boxContinuous_volume_center]
      exact (half_lt_self hv₀).le
    obtain ⟨h0_nn, h0_le⟩ := hpoint_le x₀
      (by rw [sub_self, norm_zero]; exact hδ.le)
      (by rw [sub_self, norm_zero]; exact zero_le_one) hv₀_le y
    have habs : ‖|unif ((fun z => z - mean (unif (F x))) '' F x) y -
        unif ((fun z => z - mean (unif (F x₀))) '' F x₀) y|‖ ≤
        unif ((fun z => z - mean (unif (F x))) '' F x) y +
          unif ((fun z => z - mean (unif (F x₀))) '' F x₀) y := by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      calc
        |unif ((fun z => z - mean (unif (F x))) '' F x) y -
            unif ((fun z => z - mean (unif (F x₀))) '' F x₀) y|
            ≤ |unif ((fun z => z - mean (unif (F x))) '' F x) y| +
              |unif ((fun z => z - mean (unif (F x₀))) '' F x₀) y| := by
            simpa only [Real.norm_eq_abs] using
              norm_sub_le (unif ((fun z => z - mean (unif (F x))) '' F x) y)
                (unif ((fun z => z - mean (unif (F x₀))) '' F x₀) y)
        _ = unif ((fun z => z - mean (unif (F x))) '' F x) y +
              unif ((fun z => z - mean (unif (F x₀))) '' F x₀) y := by
            rw [abs_of_nonneg hx_nn, abs_of_nonneg h0_nn]
    refine habs.trans ((add_le_add hx_le h0_le).trans ?_)
    by_cases hyB : y ∈ B_ball
    · dsimp only [bound]
      rw [Set.indicator_of_mem hyB, Set.indicator_of_mem hyB]
      exact (by ring : 2 / v₀ + 2 / v₀ = 4 / v₀).le
    · dsimp only [bound]
      rw [Set.indicator_of_notMem hyB, Set.indicator_of_notMem hyB, add_zero]
  have hbound_int : Integrable bound volume := by
    refine IntegrableOn.integrable_indicator ?_ Metric.isClosed_closedBall.measurableSet
    exact integrableOn_const (hs := (isCompact_closedBall (0 : Vec m) R_big).measure_lt_top.ne)
      (hC := enorm_ne_top)
  have hlim : ∀ᵐ y ∂(volume : Measure (Vec m)),
      Tendsto (fun x => |unif ((fun z => z - mean (unif (F x))) '' F x) y -
        unif ((fun z => z - mean (unif (F x₀))) '' F x₀) y|) (𝓝 x₀) (𝓝 ((0 : Vec m → ℝ) y)) := by
    filter_upwards [boxContinuous_tendsto_unif_center_ae hr h hx₀] with y hy
    have hsub := (hy.sub (tendsto_const_nhds :
      Tendsto (fun _ : Vec d => unif ((fun z => z - mean (unif (F x₀))) '' F x₀) y)
        (𝓝 x₀) (𝓝 (unif ((fun z => z - mean (unif (F x₀))) '' F x₀) y)))).norm
    simpa only [Real.norm_eq_abs, sub_self, norm_zero, abs_zero, Pi.zero_apply] using hsub
  have ht_int := tendsto_integral_filter_of_dominated_convergence bound
    (hmeas.mono fun _ hx => hx.aestronglyMeasurable) hdom hbound_int hlim
  simp only [Pi.zero_apply, integral_zero] at ht_int
  simpa only [tv, zero_div] using ht_int.div_const 2

private lemma boxContinuous_boxDist {d m : ℕ} {r : ℝ} {F : Vec d → Set (Vec m)}
    (hr : 1 < r) (h : MovingBody r F) :
    ContinuousOn (fun x => boxDist (F x)) (box d r) := by
  intro x₀ hx₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hle : ∀ᶠ x in 𝓝 x₀, dist (boxDist (F x)) (boxDist (F x₀)) ≤
      tv (unif ((fun z => z - mean (unif (F x))) '' F x))
        (unif ((fun z => z - mean (unif (F x₀))) '' F x₀)) := by
    filter_upwards [(boxContinuous_isOpen_box d r).mem_nhds hx₀] with x hx
    rw [dist_eq_norm, Real.norm_eq_abs]
    exact boxContinuous_abs_boxDist_sub_le (h.body x hx) (h.body x₀ hx₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds : Tendsto (fun _ : Vec d => (0 : ℝ)) (𝓝 x₀) (𝓝 0))
    (boxContinuous_tendsto_tv_center hr h hx₀)
    (Eventually.of_forall fun _ => dist_nonneg) hle

/-- Both quantities of a moving body are continuous in the base point. -/
theorem box_continuous {d m : ℕ} {r : ℝ} {F : Vec d → Set (Vec m)} (hr : 1 < r)
    (h : MovingBody r F) : ContinuousOn (fun x => boxDist (F x)) (box d r) ∧
      ContinuousOn (fun x => bodyGap (F x)) (box d r) :=
  ⟨boxContinuous_boxDist hr h, boxContinuous_bodyGap hr h⟩

end CubeMarginal
