-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Core.BaseDefs
public import CubeLocal.Proofs.DirectFace

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CubeMarginal

private theorem baseFirst_cube_eq (d : ℕ) : CubeLocal.cube d = cube d := by
  ext x
  simp only [CubeLocal.cube, cube, mem_Icc, mem_setOf_eq, Pi.le_def, abs_le]
  exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

private theorem baseFirst_mu_eq (d : ℕ) : CubeLocal.Face.μ d = cubeProb d := by
  rw [CubeLocal.Face.μ_eq, cubeProb, ← ENNReal.inv_pow, baseFirst_cube_eq]

private theorem baseFirst_D_eq {d : ℕ} (x : Vec d) : CubeLocal.Face.D x = score x := rfl

private theorem baseFirst_L_neg {d : ℕ} (u : Vec d → ℝ) :
    CubeLocal.Face.L (-u) = deltaOf u := by
  rw [CubeLocal.Face.L, deltaOf, baseFirst_mu_eq]
  simp_rw [baseFirst_D_eq, Pi.neg_apply, mul_neg]
  exact integral_neg (fun x => score x * u x)

private theorem baseFirst_isOpen_box (d : ℕ) (r : ℝ) : IsOpen (box d r) := by
  have h : box d r = ⋂ i : Fin d, {x : Vec d | |x i| < r} := by
    ext x
    simp [box]
  rw [h]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_apply i).abs continuous_const

private theorem baseFirst_cube_sub_box {d : ℕ} {r : ℝ} (hr : 1 < r) :
    CubeLocal.cube d ⊆ box d r := by
  rw [baseFirst_cube_eq]
  intro x hx i
  exact lt_of_le_of_lt (hx i) hr

private theorem baseFirst_le_zero {d : ℕ} {u : Vec d → ℝ} {ε r : ℝ}
    (hu : EvenProfile u ε r) {x : Vec d} (hx : x ∈ box d r) : u x ≤ u 0 := by
  have hneg : -x ∈ box d r := by
    intro i
    simpa only [Pi.neg_apply, abs_neg] using hx i
  have hmid := hu.concave.2 hx hneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hzero : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • -x = 0 := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]
    ring
  rw [hzero, hu.even x hx] at hmid
  simp only [smul_eq_mul] at hmid
  linarith

private theorem baseFirst_osc {d : ℕ} {u : Vec d → ℝ} {ε r : ℝ}
    (hu : EvenProfile u ε r) : CubeLocal.Face.Osc (-u) (u 0 + ε) := by
  intro x hx y hy
  have hx' : x ∈ box d r := baseFirst_cube_sub_box hu.one_lt hx
  have hy' : y ∈ box d r := baseFirst_cube_sub_box hu.one_lt hy
  have h1 : u x ≤ u 0 := baseFirst_le_zero hu hx'
  have h2 : -ε ≤ u y := hu.lower y hy'
  simp only [Pi.neg_apply]
  linarith

theorem baseFirst_convex_cube {d : ℕ} {u : Vec d → ℝ} {ε r : ℝ}
    (hu : EvenProfile u ε r) : ConvexOn ℝ (CubeLocal.cube d) (-u) :=
  hu.concave.neg.subset (baseFirst_cube_sub_box hu.one_lt) (CubeLocal.cube_body d).convex

theorem baseFirst_lip {d : ℕ} {u : Vec d → ℝ} {ε r : ℝ}
    (hu : EvenProfile u ε r) : ∃ K, LipschitzOnWith K (-u) (CubeLocal.cube d) := by
  have hloc : LocallyLipschitzOn (box d r) (-u) :=
    ConvexOn.locallyLipschitzOn (baseFirst_isOpen_box d r) hu.concave.neg
  exact LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (CubeLocal.cube_body d).compact
    (hloc.mono (baseFirst_cube_sub_box hu.one_lt))

private theorem baseFirst_fderiv_odd_on_box {d : ℕ} {r : ℝ} {f : Vec d → ℝ}
    (hf : ∀ z ∈ box d r, f (-z) = f z) {x : Vec d} (hx : x ∈ box d r) :
    fderiv ℝ f (-x) = -fderiv ℝ f x := by
  have hev : (fun z => f (-z)) =ᶠ[nhds x] f := by
    filter_upwards [(baseFirst_isOpen_box d r).mem_nhds hx] with z hz
    exact hf z hz
  have h1 : fderiv ℝ (fun z => f (-z)) x = fderiv ℝ f x := hev.fderiv_eq
  have h2 : fderiv ℝ (fun z => f ((-1 : ℝ) • z)) x = (-1 : ℝ) • fderiv ℝ f ((-1 : ℝ) • x) :=
    fderiv_comp_smul (-1 : ℝ)
  simp only [neg_smul, one_smul] at h2
  rw [h1] at h2
  rw [h2]
  ext v
  simp

private theorem baseFirst_grad_odd {d : ℕ} {r : ℝ} {f : Vec d → ℝ}
    (hf : ∀ z ∈ box d r, f (-z) = f z) {x : Vec d} (hx : x ∈ box d r) (i : Fin d) :
    CubeLocal.Face.grad f (-x) i = -CubeLocal.Face.grad f x i := by
  simp only [CubeLocal.Face.grad, baseFirst_fderiv_odd_on_box hf hx, neg_apply]

private theorem baseFirst_cube_preimage_neg (d : ℕ) :
    (Neg.neg : Vec d → Vec d) ⁻¹' cube d = cube d := by
  ext x
  simp only [mem_preimage, cube, mem_setOf_eq, Pi.neg_apply, abs_neg]

private theorem baseFirst_cubeProb_map_neg (d : ℕ) :
    (cubeProb d).map Neg.neg = cubeProb d := by
  rw [cubeProb, Measure.map_smul _ measurable_neg.aemeasurable]
  congr 1
  have h1 := (measurableEmbedding_neg (α := Vec d)).restrict_map (volume : Measure (Vec d)) (cube d)
  rw [Measure.map_neg_eq_self (volume : Measure (Vec d)), baseFirst_cube_preimage_neg] at h1
  exact h1.symm

private theorem baseFirst_integral_odd {d : ℕ} (G : Vec d → ℝ)
    (hG : ∀ x ∈ CubeLocal.cube d, G (-x) = -G x) :
    (∫ x, G x ∂CubeLocal.Face.μ d) = 0 := by
  have hmap : (CubeLocal.Face.μ d).map Neg.neg = CubeLocal.Face.μ d := by
    rw [baseFirst_mu_eq]
    exact baseFirst_cubeProb_map_neg d
  have h1 : (∫ x, G x ∂CubeLocal.Face.μ d) = ∫ x, G (-x) ∂CubeLocal.Face.μ d := by
    calc (∫ x, G x ∂CubeLocal.Face.μ d)
      _ = ∫ x, G x ∂((CubeLocal.Face.μ d).map Neg.neg) := by rw [hmap]
      _ = ∫ x, G (-x) ∂CubeLocal.Face.μ d := (measurableEmbedding_neg (α := Vec d)).integral_map G
  have h2 : (∫ x, G (-x) ∂CubeLocal.Face.μ d) = -(∫ x, G x ∂CubeLocal.Face.μ d) := by
    calc (∫ x, G (-x) ∂CubeLocal.Face.μ d)
      _ = ∫ x, -G x ∂CubeLocal.Face.μ d := by
          refine integral_congr_ae ?_
          filter_upwards [CubeLocal.Face.ae_cube d] with x hx
          exact hG x hx
      _ = -(∫ x, G x ∂CubeLocal.Face.μ d) := integral_neg G
  linarith

private theorem baseFirst_beta_zero {d : ℕ} {u : Vec d → ℝ} {ε r : ℝ}
    (hu : EvenProfile u ε r) (i : Fin d) :
    CubeLocal.Face.β (-u) i = 0 := by
  rw [CubeLocal.Face.β]
  have heven : ∀ z ∈ box d r, (-u) (-z) = (-u) z := by
    intro z hz
    simp only [Pi.neg_apply, hu.even z hz]
  have hint : (∫ x, CubeLocal.Face.W x i ^ 2 * CubeLocal.Face.grad (-u) x i
      ∂CubeLocal.Face.μ d) = 0 := by
    refine baseFirst_integral_odd _ fun x hx => ?_
    have hx' : x ∈ box d r := baseFirst_cube_sub_box hu.one_lt hx
    have hW : CubeLocal.Face.W (-x) i = CubeLocal.Face.W x i := by
      simp only [CubeLocal.Face.W, Pi.neg_apply, neg_sq]
    rw [hW, baseFirst_grad_odd heven hx' i, mul_neg]
  rw [hint, mul_zero]

private theorem baseFirst_error_neg {d : ℕ} {u : Vec d → ℝ} {ε r : ℝ}
    (hu : EvenProfile u ε r) (x : Vec d) :
    CubeLocal.Face.error (-u) x = -u x := by
  rw [CubeLocal.Face.error]
  have hmean : (∫ z, (-u) z ∂CubeLocal.Face.μ d) = 0 := by
    rw [baseFirst_mu_eq]
    simp_rw [Pi.neg_apply]
    rw [integral_neg, hu.mean_zero, neg_zero]
  have hsum : (∑ i : Fin d, CubeLocal.Face.β (-u) i * x i) = 0 := by
    simp only [baseFirst_beta_zero hu, zero_mul, Finset.sum_const_zero]
  rw [Pi.neg_apply, hmean, hsum, sub_zero, sub_zero]

private theorem baseFirst_first_and_nonneg {d : ℕ} {u : Vec d → ℝ} {ε r : ℝ}
    (hu : EvenProfile u ε r) :
    0 ≤ deltaOf u ∧ (∫ x, |u x| ∂cubeProb d) ≤ 12375000 * deltaOf u := by
  obtain ⟨K, hK⟩ := baseFirst_lip hu
  have hest := CubeLocal.Face.face_estimates_direct (baseFirst_convex_cube hu) hK (baseFirst_osc hu)
  have hnn : 0 ≤ deltaOf u := by
    simpa only [baseFirst_L_neg] using hest.nonneg
  have hfirst := hest.first
  rw [baseFirst_L_neg] at hfirst
  have hlen_nn : 0 ≤ ∫ x, CubeLocal.Face.len (CubeLocal.Face.residual (-u) x)
      ∂CubeLocal.Face.μ d :=
    integral_nonneg fun x => CubeLocal.Face.len_nn _
  have herr_eq : (∫ x, |CubeLocal.Face.error (-u) x| ∂CubeLocal.Face.μ d) =
      ∫ x, |u x| ∂cubeProb d := by
    rw [baseFirst_mu_eq]
    simp_rw [baseFirst_error_neg hu, abs_neg]
  rw [herr_eq] at hfirst
  exact ⟨hnn, by linarith⟩

theorem baseFirst_smooth_ibp_coord {d : ℕ} {g : Vec d → ℝ} (hg : Continuous g)
    (hgc : ∀ i, Continuous fun x => CubeLocal.Face.grad g x i)
    (hgd : Differentiable ℝ g) (i : Fin d) :
    (∫ x, ((3 * x i ^ 2 - 1) * g x -
        x i * CubeLocal.Face.W x i * CubeLocal.Face.grad g x i)
      ∂CubeLocal.Face.μ d) = 0 := by
  let F : Vec d → ℝ := fun x =>
    (3 * x i ^ 2 - 1) * g x - x i * CubeLocal.Face.W x i * CubeLocal.Face.grad g x i
  have hF_cont : Continuous F :=
    (((continuous_const.mul ((continuous_apply i).pow 2)).sub continuous_const).mul hg).sub
      (((continuous_apply i).mul (CubeLocal.Face.cont_W i)).mul (hgc i))
  refine CubeLocal.Face.slice_zero i hF_cont fun x _ hxi => ?_
  let P : ℝ → ℝ := fun t => (t ^ 3 - t) * g (CubeLocal.Face.ray x (CubeLocal.Face.e i) t)
  have hray_cont : Continuous (CubeLocal.Face.ray x (CubeLocal.Face.e i)) :=
    continuous_iff_continuousAt.2 fun t =>
      (CubeLocal.Face.dray x (CubeLocal.Face.e i) t).continuousAt
  have hP_deriv : ∀ t ∈ uIcc (-1 : ℝ) 1,
      HasDerivAt P (F (CubeLocal.Face.ray x (CubeLocal.Face.e i) t)) t := by
    intro t _
    have ht1 : HasDerivAt (fun u : ℝ => u ^ 3 - u) (((3 : ℕ) : ℝ) * t ^ (3 - 1) - 1) t :=
      (hasDerivAt_pow 3 t).fun_sub (hasDerivAt_id' t)
    have ht2 : HasDerivAt (fun u : ℝ => g (CubeLocal.Face.ray x (CubeLocal.Face.e i) u))
        (CubeLocal.Face.grad g (CubeLocal.Face.ray x (CubeLocal.Face.e i) t) i) t :=
      CubeLocal.Face.along (hgd (CubeLocal.Face.ray x (CubeLocal.Face.e i) t))
    have hmul : HasDerivAt P
        ((((3 : ℕ) : ℝ) * t ^ (3 - 1) - 1) * g (CubeLocal.Face.ray x (CubeLocal.Face.e i) t) +
          (t ^ 3 - t) * CubeLocal.Face.grad g (CubeLocal.Face.ray x (CubeLocal.Face.e i) t) i) t :=
      ht1.fun_mul ht2
    have heq : (((3 : ℕ) : ℝ) * t ^ (3 - 1) - 1) * g (CubeLocal.Face.ray x (CubeLocal.Face.e i) t) +
        (t ^ 3 - t) * CubeLocal.Face.grad g (CubeLocal.Face.ray x (CubeLocal.Face.e i) t) i =
        F (CubeLocal.Face.ray x (CubeLocal.Face.e i) t) := by
      dsimp only [F]
      simp only [CubeLocal.Face.W, CubeLocal.Face.ray_i hxi, Nat.cast_ofNat]
      ring
    rwa [heq] at hmul
  have hFi_int : IntervalIntegrable
      (fun t => F (CubeLocal.Face.ray x (CubeLocal.Face.e i) t)) volume (-1) 1 :=
    (hF_cont.comp hray_cont).intervalIntegrable (-1) 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP_deriv hFi_int]
  dsimp only [P]
  ring

theorem baseFirst_smooth_L_eq {d : ℕ} {g : Vec d → ℝ} (hg : Continuous g)
    (hgc : ∀ i, Continuous fun x => CubeLocal.Face.grad g x i)
    (hgd : Differentiable ℝ g) :
    CubeLocal.Face.L g =
      ∫ x, (∑ i : Fin d, x i * CubeLocal.Face.W x i * CubeLocal.Face.grad g x i)
        ∂CubeLocal.Face.μ d := by
  let F : Fin d → Vec d → ℝ := fun i x =>
    (3 * x i ^ 2 - 1) * g x - x i * CubeLocal.Face.W x i * CubeLocal.Face.grad g x i
  have hF_cont : ∀ i : Fin d, Continuous (F i) := fun i =>
    (((continuous_const.mul ((continuous_apply i).pow 2)).sub continuous_const).mul hg).sub
      (((continuous_apply i).mul (CubeLocal.Face.cont_W i)).mul (hgc i))
  have hsum_zero : (∫ x, (∑ i : Fin d, F i x) ∂CubeLocal.Face.μ d) = 0 := by
    rw [← CubeLocal.Face.sum_int F hF_cont]
    dsimp only [F]
    simp only [baseFirst_smooth_ibp_coord hg hgc hgd, Finset.sum_const_zero]
  have hD_cont : Continuous (fun x : Vec d => CubeLocal.Face.D x * g x) :=
    (((continuous_const.mul
      (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2)).sub
      continuous_const).mul hg)
  have hG_cont : Continuous (fun x : Vec d =>
      ∑ i : Fin d, x i * CubeLocal.Face.W x i * CubeLocal.Face.grad g x i) :=
    continuous_finsetSum Finset.univ fun i _ =>
      ((continuous_apply i).mul (CubeLocal.Face.cont_W i)).mul (hgc i)
  have hpt : (fun x : Vec d => ∑ i : Fin d, F i x) =
      fun x : Vec d => CubeLocal.Face.D x * g x -
        ∑ i : Fin d, x i * CubeLocal.Face.W x i * CubeLocal.Face.grad g x i := by
    ext x
    have hd : (∑ i : Fin d, (3 * x i ^ 2 - 1) * g x) = CubeLocal.Face.D x * g x := by
      rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
      simp only [CubeLocal.Face.D, CubeLocal.sqNorm, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Finset.card_fin, nsmul_eq_mul, mul_one]
    dsimp only [F]
    simp only [Finset.sum_sub_distrib, hd]
  rw [hpt, integral_sub (CubeLocal.Face.int hD_cont) (CubeLocal.Face.int hG_cont)] at hsum_zero
  have hL : CubeLocal.Face.L g = ∫ x, CubeLocal.Face.D x * g x ∂CubeLocal.Face.μ d := rfl
  rw [← hL] at hsum_zero
  linarith

private theorem baseFirst_fderiv_expand {d : ℕ} (g : Vec d → ℝ) (x v : Vec d) :
    fderiv ℝ g x v = ∑ i : Fin d, v i * CubeLocal.Face.grad g x i := by
  have hv : v = ∑ i : Fin d, v i • CubeLocal.Face.e i := by
    simpa only [CubeLocal.Face.e] using pi_eq_sum_univ' v
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul]
  rfl

theorem baseFirst_smooth_grad_le {d : ℕ} {g : Vec d → ℝ} {B : ℝ}
    (hg : CubeLocal.Face.Smooth g) (hB : ∀ y ∈ CubeLocal.cube d, g y ≤ B)
    {x : Vec d} (hx : x ∈ CubeLocal.cube d) :
    (∑ i : Fin d, CubeLocal.Face.W x i * |CubeLocal.Face.grad g x i|) ≤ 2 * (B - g x) := by
  let v : Vec d := fun i =>
    (1 / 2 : ℝ) * (if 0 ≤ CubeLocal.Face.grad g x i then 1 else -1) * CubeLocal.Face.W x i
  have hxv : x + v ∈ CubeLocal.cube d := by
    have hx_cube : x ∈ cube d := by rwa [← baseFirst_cube_eq]
    rw [baseFirst_cube_eq]
    intro i
    have hxi : -1 ≤ x i ∧ x i ≤ 1 := abs_le.1 (hx_cube i)
    have hW_nn : 0 ≤ 1 - x i ^ 2 := by
      have hb := (CubeLocal.Face.bounds hx i).2.1
      simpa only [CubeLocal.Face.W] using hb
    rw [abs_le]
    simp only [Pi.add_apply]
    dsimp only [v, CubeLocal.Face.W]
    split_ifs
    · constructor
      · linarith
      · have h1 : 1 - (x i + 1 / 2 * 1 * (1 - x i ^ 2)) = 1 / 2 * (1 - x i) ^ 2 := by ring
        have h2 : 0 ≤ (1 - x i) ^ 2 := sq_nonneg (1 - x i)
        linarith
    · constructor
      · have h1 : (x i + 1 / 2 * (-1) * (1 - x i ^ 2)) - (-1) = 1 / 2 * (1 + x i) ^ 2 := by ring
        have h2 : 0 ≤ (1 + x i) ^ 2 := sq_nonneg (1 + x i)
        linarith
      · linarith
  have hslope := (hg.convex_ray x v).le_slope_of_hasDerivAt (mem_univ (0 : ℝ))
    (mem_univ (1 : ℝ)) zero_lt_one (CubeLocal.Face.along (hg.diff (CubeLocal.Face.ray x v 0)))
  rw [slope_def_field] at hslope
  have hray0 : CubeLocal.Face.ray x v 0 = x := by
    simp only [CubeLocal.Face.ray, zero_smul, add_zero]
  have hray1 : CubeLocal.Face.ray x v 1 = x + v := by
    simp only [CubeLocal.Face.ray, one_smul]
  rw [hray0, hray1, sub_zero, div_one] at hslope
  have hfd : fderiv ℝ g x v =
      (1 / 2 : ℝ) * ∑ i : Fin d, CubeLocal.Face.W x i * |CubeLocal.Face.grad g x i| := by
    rw [baseFirst_fderiv_expand, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [v]
    split_ifs with hgi
    · rw [abs_of_nonneg hgi]
      ring
    · rw [abs_of_neg (lt_of_not_ge hgi)]
      ring
  rw [hfd] at hslope
  have hgx_le : g (x + v) ≤ B := hB (x + v) hxv
  linarith

private theorem baseFirst_smooth_L_le {d : ℕ} {g : Vec d → ℝ} {B : ℝ}
    (hg : CubeLocal.Face.Smooth g) (hB : ∀ y ∈ CubeLocal.cube d, g y ≤ B) :
    CubeLocal.Face.L g ≤ ∫ x, 2 * (B - g x) ∂CubeLocal.Face.μ d := by
  rw [baseFirst_smooth_L_eq hg.cont hg.cgrad hg.diff]
  have hG_cont : Continuous (fun x : Vec d =>
      ∑ i : Fin d, x i * CubeLocal.Face.W x i * CubeLocal.Face.grad g x i) :=
    continuous_finsetSum Finset.univ fun i _ =>
      ((continuous_apply i).mul (CubeLocal.Face.cont_W i)).mul (hg.cgrad i)
  have hR_cont : Continuous (fun x : Vec d => 2 * (B - g x)) :=
    continuous_const.mul (continuous_const.sub hg.cont)
  refine CubeLocal.Face.mono hG_cont hR_cont fun x hx => ?_
  have hsum : (∑ i : Fin d, x i * CubeLocal.Face.W x i * CubeLocal.Face.grad g x i) ≤
      ∑ i : Fin d, CubeLocal.Face.W x i * |CubeLocal.Face.grad g x i| := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hb := CubeLocal.Face.bounds hx i
    calc x i * CubeLocal.Face.W x i * CubeLocal.Face.grad g x i
      _ ≤ |x i * CubeLocal.Face.W x i * CubeLocal.Face.grad g x i| := le_abs_self _
      _ = |x i| * (CubeLocal.Face.W x i * |CubeLocal.Face.grad g x i|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg hb.2.1, mul_assoc]
      _ ≤ 1 * (CubeLocal.Face.W x i * |CubeLocal.Face.grad g x i|) :=
          mul_le_mul_of_nonneg_right hb.1 (mul_nonneg hb.2.1 (abs_nonneg _))
      _ = CubeLocal.Face.W x i * |CubeLocal.Face.grad g x i| := one_mul _
  exact le_trans hsum (baseFirst_smooth_grad_le hg hB hx)

private theorem baseFirst_integral_const (d : ℕ) (c : ℝ) :
    (∫ _ : Vec d, c ∂CubeLocal.Face.μ d) = c := by
  simp [measureReal_def]

theorem baseFirst_D_abs_le {d : ℕ} {x : Vec d} (hx : x ∈ CubeLocal.cube d) :
    |CubeLocal.Face.D x| ≤ 3 * (d : ℝ) := by
  have hsq_nn : 0 ≤ CubeLocal.sqNorm x :=
    Finset.sum_nonneg fun i _ => sq_nonneg (x i)
  have hsq_le : CubeLocal.sqNorm x ≤ (d : ℝ) := by
    calc CubeLocal.sqNorm x = ∑ i : Fin d, x i ^ 2 := rfl
      _ ≤ ∑ _ : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hb := (CubeLocal.Face.bounds hx i).2.1
          simp only [CubeLocal.Face.W] at hb
          linarith
      _ = (d : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_fin,
            nsmul_eq_mul, mul_one]
  have hd_nn : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
  rw [CubeLocal.Face.D, abs_le]
  constructor <;> linarith

private theorem baseFirst_delta_le_approx {d : ℕ} {u : Vec d → ℝ} {ε r η : ℝ}
    (hu : EvenProfile u ε r) (hη : 0 < η) :
    deltaOf u ≤ 2 * ε + (4 + 3 * (d : ℝ)) * η := by
  obtain ⟨K, hK⟩ := baseFirst_lip hu
  obtain ⟨g₀, hg₀_cv, hg₀_lip, hg₀_eq⟩ :=
    CubeLocal.Face.extend (baseFirst_convex_cube hu) hK
  obtain ⟨g, hg_smooth, hg_dist⟩ :=
    CubeLocal.Face.mollify hg₀_cv hg₀_lip hη
  have hg₀_cont : Continuous g₀ := hg₀_lip.continuous
  have hL_g0 : CubeLocal.Face.L g₀ = deltaOf u := by
    rw [← baseFirst_L_neg u, CubeLocal.Face.L, CubeLocal.Face.L]
    refine integral_congr_ae ?_
    filter_upwards [CubeLocal.Face.ae_cube d] with x hx
    rw [hg₀_eq hx]
  have hmean_g0 : (∫ x, g₀ x ∂CubeLocal.Face.μ d) = 0 := by
    have h1 : (∫ x, g₀ x ∂CubeLocal.Face.μ d) = ∫ x, -u x ∂CubeLocal.Face.μ d := by
      refine integral_congr_ae ?_
      filter_upwards [CubeLocal.Face.ae_cube d] with x hx
      rw [hg₀_eq hx, Pi.neg_apply]
    rw [h1, baseFirst_mu_eq, integral_neg, hu.mean_zero, neg_zero]
  have hg_upper : ∀ y ∈ CubeLocal.cube d, g y ≤ ε + η := by
    intro y hy
    have hy_box : y ∈ box d r := baseFirst_cube_sub_box hu.one_lt hy
    have hlow : -ε ≤ u y := hu.lower y hy_box
    have hd1 : g y - g₀ y ≤ η := (le_abs_self _).trans (hg_dist y)
    have heq : g₀ y = -u y := by rw [hg₀_eq hy, Pi.neg_apply]
    rw [heq] at hd1
    linarith
  have hLg_le : CubeLocal.Face.L g ≤ 2 * ε + 4 * η := by
    have h1 : CubeLocal.Face.L g ≤
        ∫ x, 2 * ((ε + η) - g x) ∂CubeLocal.Face.μ d :=
      baseFirst_smooth_L_le hg_smooth hg_upper
    have hcont1 : Continuous (fun x : Vec d => 2 * ((ε + η) - g x)) :=
      continuous_const.mul (continuous_const.sub hg_smooth.cont)
    have hcont2 : Continuous (fun x : Vec d => (2 * ε + 4 * η) - 2 * g₀ x) :=
      continuous_const.sub (continuous_const.mul hg₀_cont)
    have h2 : (∫ x, 2 * ((ε + η) - g x) ∂CubeLocal.Face.μ d) ≤
        ∫ x, ((2 * ε + 4 * η) - 2 * g₀ x) ∂CubeLocal.Face.μ d := by
      refine CubeLocal.Face.mono hcont1 hcont2 fun x _ => ?_
      have hd2 : g₀ x - g x ≤ η := by
        calc g₀ x - g x ≤ |g₀ x - g x| := le_abs_self _
          _ = |g x - g₀ x| := abs_sub_comm _ _
          _ ≤ η := hg_dist x
      linarith
    have h3 : (∫ x, ((2 * ε + 4 * η) - 2 * g₀ x) ∂CubeLocal.Face.μ d) = 2 * ε + 4 * η := by
      rw [integral_sub (CubeLocal.Face.int (F := fun _ => 2 * ε + 4 * η) continuous_const)
        (CubeLocal.Face.int (F := fun x => 2 * g₀ x) (continuous_const.mul hg₀_cont))]
      rw [baseFirst_integral_const, integral_const_mul, hmean_g0, mul_zero, sub_zero]
    rw [h3] at h2
    exact h1.trans h2
  have hD_cont : Continuous (fun x : Vec d => CubeLocal.Face.D x) :=
    (continuous_const.mul
      (continuous_finsetSum Finset.univ fun i _ => (continuous_apply i).pow 2)).sub
      continuous_const
  have hLg0_le : CubeLocal.Face.L g₀ ≤ CubeLocal.Face.L g + 3 * (d : ℝ) * η := by
    have h1 : CubeLocal.Face.L g₀ ≤
        ∫ x, (CubeLocal.Face.D x * g x + 3 * (d : ℝ) * η) ∂CubeLocal.Face.μ d := by
      refine CubeLocal.Face.mono (hD_cont.mul hg₀_cont)
        ((hD_cont.mul hg_smooth.cont).add continuous_const) fun x hx => ?_
      have hdiff : CubeLocal.Face.D x * g₀ x - CubeLocal.Face.D x * g x ≤ 3 * (d : ℝ) * η := by
        calc CubeLocal.Face.D x * g₀ x - CubeLocal.Face.D x * g x
          _ = CubeLocal.Face.D x * (g₀ x - g x) := by ring
          _ ≤ |CubeLocal.Face.D x * (g₀ x - g x)| := le_abs_self _
          _ = |CubeLocal.Face.D x| * |g x - g₀ x| := by rw [abs_mul, abs_sub_comm]
          _ ≤ (3 * (d : ℝ)) * η :=
              mul_le_mul (baseFirst_D_abs_le hx) (hg_dist x) (abs_nonneg _)
                (mul_nonneg (by norm_num) (Nat.cast_nonneg d))
      linarith
    have h2 : (∫ x, (CubeLocal.Face.D x * g x + 3 * (d : ℝ) * η) ∂CubeLocal.Face.μ d) =
        CubeLocal.Face.L g + 3 * (d : ℝ) * η := by
      rw [integral_add (CubeLocal.Face.int (F := fun x => CubeLocal.Face.D x * g x)
        (hD_cont.mul hg_smooth.cont)) (CubeLocal.Face.int (F := fun _ => 3 * (d : ℝ) * η)
        continuous_const), baseFirst_integral_const]
      rfl
    exact h1.trans_eq h2
  calc deltaOf u = CubeLocal.Face.L g₀ := hL_g0.symm
    _ ≤ CubeLocal.Face.L g + 3 * (d : ℝ) * η := hLg0_le
    _ ≤ (2 * ε + 4 * η) + 3 * (d : ℝ) * η := add_le_add hLg_le le_rfl
    _ = 2 * ε + (4 + 3 * (d : ℝ)) * η := by ring

private theorem baseFirst_delta_le {d : ℕ} {u : Vec d → ℝ} {ε r : ℝ}
    (hu : EvenProfile u ε r) : deltaOf u ≤ 2 * ε := by
  by_contra hlt
  have hpos : 0 < deltaOf u - 2 * ε := sub_pos.2 (lt_of_not_ge hlt)
  let M : ℝ := 4 + 3 * (d : ℝ)
  have hM_pos : 0 < M := by
    have hd : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    dsimp only [M]
    linarith
  let η : ℝ := (deltaOf u - 2 * ε) / (2 * M)
  have h2M_pos : 0 < 2 * M := mul_pos (by norm_num : (0 : ℝ) < 2) hM_pos
  have hη_pos : 0 < η := div_pos hpos h2M_pos
  have hest : deltaOf u ≤ 2 * ε + M * η := baseFirst_delta_le_approx hu hη_pos
  have hcancel : 2 * (M * η) = deltaOf u - 2 * ε := by
    calc 2 * (M * η) = (2 * M) * η := by ring
      _ = deltaOf u - 2 * ε := mul_div_cancel₀ (deltaOf u - 2 * ε) (ne_of_gt h2M_pos)
  linarith

/-- Lemma 2.2, first estimates. -/
theorem base_first : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧ ∀ (d : ℕ) (u : Vec d → ℝ) (ε r : ℝ),
    EvenProfile u ε r → ε ≤ ε₀ →
      0 ≤ deltaOf u ∧ deltaOf u ≤ 2 * ε ∧ (∫ x, |u x| ∂cubeProb d) ≤ C * deltaOf u := by
  refine ⟨1, 12375000, by norm_num, by norm_num, fun d u ε r hu _ => ?_⟩
  have h1 := baseFirst_first_and_nonneg hu
  exact ⟨h1.1, baseFirst_delta_le hu, h1.2⟩

end CubeMarginal
