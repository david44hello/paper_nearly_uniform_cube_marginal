-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeLocal.Proofs.DirectFace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

open CubeLocal.Face

private theorem smoothFace_cube_eq (d : ℕ) : CubeLocal.cube d = cube d := by
  ext x
  simp only [CubeLocal.cube, cube, mem_Icc, mem_setOf_eq, Pi.le_def, abs_le]
  exact ⟨fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩, fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩⟩

private theorem smoothFace_mu_eq (d : ℕ) : μ d = cubeProb d := by
  rw [CubeLocal.Face.μ_eq, cubeProb, ← ENNReal.inv_pow, smoothFace_cube_eq]

private theorem smoothFace_cube_convex (d : ℕ) : Convex ℝ (cube d) := by
  rw [← smoothFace_cube_eq]
  exact (CubeLocal.cube_body d).convex

private theorem smoothFace_L_neg {d : ℕ} (f : Vec d → ℝ) :
    L (-f) = deltaOf f := by
  have hD (x : Vec d) : D x = score x := rfl
  rw [L, deltaOf, smoothFace_mu_eq]
  simp_rw [hD, Pi.neg_apply, mul_neg]
  exact integral_neg (fun x => score x * f x)

private theorem smoothFace_second {d : ℕ} {f : Vec d → ℝ} (h : ContDiff ℝ 2 f)
    (x v : Vec d) (t : ℝ) :
    HasDerivAt (fun s => fderiv ℝ f (ray x v s) v) (hess f (ray x v t) v v) t := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by decide)
  have hd : HasDerivAt (fun s => fderiv ℝ f (ray x v s))
      (fderiv ℝ (fderiv ℝ f) (ray x v t) v) t :=
    (h1.differentiable (by decide) (ray x v t)).hasFDerivAt.comp_hasDerivAt t (dray x v t)
  simpa only [hess, map_zero, add_zero] using hd.clm_apply (hasDerivAt_const t v)

private theorem smoothFace_ray_concave {d : ℕ} {f : Vec d → ℝ} (h : ContDiff ℝ 2 f)
    (hc : ∀ x ∈ cube d, ∀ v, hess f x v v ≤ 0)
    {x v : Vec d} (hx : x ∈ cube d) (hv : x + v ∈ cube d) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun t => f (ray x v t)) := by
  have hd (t : ℝ) := along (f := f) (x := x) (d := v) (t := t)
    (h.differentiable (by decide) _)
  have hcont : Continuous (fun t => f (ray x v t)) :=
    continuous_iff_continuousAt.2 fun t => (hd t).continuousAt
  refine concaveOn_of_hasDerivWithinAt2_nonpos
    (f' := fun t => fderiv ℝ f (ray x v t) v)
    (f'' := fun t => hess f (ray x v t) v v)
    (convex_Icc _ _) hcont.continuousOn
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t _ => (smoothFace_second h x v t).hasDerivWithinAt) ?_
  intro t ht
  have hm : ray x v t ∈ cube d :=
    (smoothFace_cube_convex d).add_smul_mem hx hv (interior_subset ht)
  exact hc _ hm v

private theorem smoothFace_concave {d : ℕ} {f : Vec d → ℝ} (h : ContDiff ℝ 2 f)
    (hc : ∀ x ∈ cube d, ∀ v, hess f x v v ≤ 0) :
    ConcaveOn ℝ (CubeLocal.cube d) f := by
  rw [smoothFace_cube_eq]
  refine ⟨smoothFace_cube_convex d, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy : x + (y - x) = y := by rw [add_comm, sub_add_cancel]
  have hseg := smoothFace_ray_concave h hc (v := y - x) hx (by rwa [hxy])
  have hj := hseg.2 (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) ha hb hab
  have he : x + b • (y - x) = a • x + b • y := by
    rw [show a = 1 - b by linarith, sub_smul, one_smul, smul_sub]
    abel
  simpa only [smul_eq_mul, mul_zero, mul_one, zero_add, ray, zero_smul, one_smul,
    add_zero, hxy, he] using hj

private theorem smoothFace_estimates {d : ℕ} {f : Vec d → ℝ} (h : ContDiff ℝ 2 f)
    (hc : ∀ x ∈ cube d, ∀ v, hess f x v v ≤ 0) :
    ∃ δ : ℝ, Estimates (-f) δ := by
  have hg : ContDiff ℝ 2 (-f) := h.neg
  obtain ⟨K, hK⟩ := hg.contDiffOn.exists_lipschitzOnWith (by decide)
    (CubeLocal.cube_body d).convex (CubeLocal.cube_body d).compact
  obtain ⟨M, hM⟩ := (CubeLocal.cube_body d).compact.bddAbove_image
    hg.continuous.abs.continuousOn
  refine ⟨M + M, face_estimates_direct (smoothFace_concave h hc).neg hK ?_⟩
  intro x hx y hy
  have h1 : |(-f) x| ≤ M := hM (mem_image_of_mem _ hx)
  have h2 : |(-f) y| ≤ M := hM (mem_image_of_mem _ hy)
  linarith [(abs_le.mp h1).1, (abs_le.mp h2).2]

private theorem smoothFace_map_neg (d : ℕ) :
    (μ d).map Neg.neg = μ d := by
  have hneg : (Neg.neg : Vec d → Vec d) ⁻¹' cube d = cube d := by
    ext x
    simp only [mem_preimage, cube, mem_setOf_eq, Pi.neg_apply, abs_neg]
  rw [smoothFace_mu_eq, cubeProb, Measure.map_smul _ measurable_neg.aemeasurable]
  congr 1
  have h1 := (measurableEmbedding_neg (α := Vec d)).restrict_map
    (volume : Measure (Vec d)) (cube d)
  rw [Measure.map_neg_eq_self (volume : Measure (Vec d)), hneg] at h1
  exact h1.symm

private theorem smoothFace_integral_odd {d : ℕ} (G : Vec d → ℝ)
    (hG : ∀ᵐ x ∂μ d, G (-x) = -G x) :
    (∫ x, G x ∂μ d) = 0 := by
  have h1 : (∫ x, G x ∂μ d) = -(∫ x, G x ∂μ d) := by
    calc
      (∫ x, G x ∂μ d) = ∫ x, G x ∂((μ d).map Neg.neg) := by rw [smoothFace_map_neg]
      _ = ∫ x, G (-x) ∂μ d := (measurableEmbedding_neg (α := Vec d)).integral_map G
      _ = ∫ x, -G x ∂μ d := integral_congr_ae hG
      _ = -(∫ x, G x ∂μ d) := integral_neg G
  linarith

private theorem smoothFace_fderiv_odd {d : ℕ} {g : Vec d → ℝ}
    (he : ∀ z ∈ cube d, g (-z) = g z) {x : Vec d}
    (hx : CubeLocal.cube d ∈ 𝓝 x) :
    fderiv ℝ g (-x) = -fderiv ℝ g x := by
  rw [smoothFace_cube_eq] at hx
  have hev : (fun z => g (-z)) =ᶠ[𝓝 x] g := by
    filter_upwards [hx] with z hz
    exact he z hz
  have h1 : fderiv ℝ (fun z => g (-z)) x = fderiv ℝ g x := hev.fderiv_eq
  have h2 : fderiv ℝ (fun z => g ((-1 : ℝ) • z)) x =
      (-1 : ℝ) • fderiv ℝ g ((-1 : ℝ) • x) :=
    fderiv_comp_smul (-1 : ℝ)
  simp only [neg_smul, one_smul] at h2
  rw [h1] at h2
  rw [h2]
  ext v
  simp

private theorem smoothFace_beta_zero {d : ℕ} {g : Vec d → ℝ}
    (he : ∀ z ∈ cube d, g (-z) = g z) :
    β g = 0 := by
  funext i
  change β g i = 0
  have hz : (∫ x, W x i ^ 2 * grad g x i ∂μ d) = 0 := by
    refine smoothFace_integral_odd _ ?_
    filter_upwards [ae_open_cube d] with x hx
    have hw : W (-x) i = W x i := by
      simp only [W, Pi.neg_apply, neg_sq]
    simp only [hw, grad, smoothFace_fderiv_odd he hx, neg_apply, mul_neg]
  rw [β, hz, mul_zero]

private theorem smoothFace_error {d : ℕ} {f : Vec d → ℝ}
    (hb : β (-f) = 0) (hm : (∫ x, f x ∂cubeProb d) = 0) (x : Vec d) :
    |CubeLocal.Face.error (-f) x| = |f x| := by
  rw [CubeLocal.Face.error, hb, smoothFace_mu_eq, integral_neg', hm, neg_zero]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, Pi.neg_apply, abs_neg]

private theorem smoothFace_residual {d : ℕ} {f : Vec d → ℝ}
    (hb : β (-f) = 0) (x : Vec d) :
    len (CubeLocal.Face.residual (-f) x) =
      eLen (fun i => edge x i * fderiv ℝ f x (Pi.single i 1)) := by
  rw [CubeLocal.Face.residual, hb, sub_zero]
  simp only [len, CubeLocal.sqNorm, CubeLocal.Face.weighted, grad, fderiv_neg,
    neg_apply, mul_neg, neg_sq, eLen, sqNorm, W, edge, e]

/-- The face estimates for a smooth even concave function of mean zero. -/
theorem smooth_even_first : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (f : Vec d → ℝ), ContDiff ℝ 2 f →
    (∀ x ∈ cube d, ∀ v, hess f x v v ≤ 0) → (∀ x ∈ cube d, f (-x) = f x) →
    (∫ x, f x ∂cubeProb d) = 0 →
      0 ≤ deltaOf f ∧ (∫ x, |f x| ∂cubeProb d) ≤ C * deltaOf f ∧
      (∫ x, eLen (fun i => edge x i * fderiv ℝ f x (Pi.single i 1)) ∂cubeProb d) ≤
        C * deltaOf f := by
  refine ⟨12375000, by norm_num, ?_⟩
  intro d f h hc he hm
  obtain ⟨δ, hest⟩ := smoothFace_estimates h hc
  have hb : β (-f) = 0 := by
    apply smoothFace_beta_zero
    intro x hx
    simp only [Pi.neg_apply, he x hx]
  have hfirst := hest.first
  rw [smoothFace_L_neg, smoothFace_mu_eq] at hfirst
  simp_rw [smoothFace_residual hb, smoothFace_error hb hm] at hfirst
  have hv : 0 ≤ ∫ x, |f x| ∂cubeProb d :=
    integral_nonneg fun _ => abs_nonneg _
  have hg : 0 ≤ ∫ x, eLen (fun i => edge x i * fderiv ℝ f x (Pi.single i 1))
      ∂cubeProb d :=
    integral_nonneg fun _ => Real.sqrt_nonneg _
  refine ⟨?_, (le_add_of_nonneg_left hg).trans hfirst,
    (le_add_of_nonneg_right hv).trans hfirst⟩
  simpa only [smoothFace_L_neg] using hest.nonneg

private theorem smoothFace_cont_coord {d : ℕ} {f : Vec d → ℝ}
    (h : ContDiff ℝ 2 f) (i : Fin d) :
    Continuous (fun x => W x i ^ 2 * hess f x (e i) (e i)) := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by decide)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ f)) :=
    h1.continuous_fderiv (by decide)
  have hh : Continuous (fun x => hess f x (e i) (e i)) :=
    (h2.clm_apply continuous_const).clm_apply continuous_const
  exact ((cont_W i).pow 2).mul hh

private theorem smoothFace_trace_coord {d : ℕ} {f : Vec d → ℝ}
    (h : ContDiff ℝ 2 f) (i : Fin d) :
    (∫ x, W x i ^ 2 * hess f x (e i) (e i) ∂μ d) =
      ∫ x, 4 * ((3 * x i ^ 2 - 1) * f x) ∂μ d := by
  have hc := h.continuous
  let F : Vec d → ℝ := fun x =>
    W x i ^ 2 * hess f x (e i) (e i) - 4 * ((3 * x i ^ 2 - 1) * f x)
  have hH := smoothFace_cont_coord h i
  have hR : Continuous (fun x => 4 * ((3 * x i ^ 2 - 1) * f x)) := by
    fun_prop
  have hF : Continuous F := hH.sub hR
  rw [← sub_eq_zero, ← integral_sub (int hH) (int hR)]
  apply slice_zero i hF
  intro x _ hi
  let y := ray x (e i)
  let P : ℝ → ℝ := fun t =>
    (1 - t ^ 2) ^ 2 * fderiv ℝ f (y t) (e i) + 4 * t * (1 - t ^ 2) * f (y t)
  have hd (t : ℝ) : HasDerivAt P (F (y t)) t := by
    have hw := (hasDerivAt_id' t).pow 2 |>.const_sub 1
    have hg := smoothFace_second h x (e i) t
    have hu := along (f := f) (x := x) (d := e i) (t := t)
      (h.differentiable (by decide) _)
    convert! (((hw.pow 2).mul hg).add ((((hasDerivAt_id' t).const_mul 4).mul hw).mul hu)) using 1
    simp only [F, W, y, ray_i hi, Nat.cast_ofNat, Pi.pow_apply, Pi.mul_apply]
    ring
  have hy : Continuous y := by unfold y ray; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((hF.comp hy).intervalIntegrable _ _)]
  norm_num [P]

private theorem smoothFace_trace {d : ℕ} {f : Vec d → ℝ} (h : ContDiff ℝ 2 f) :
    (∫ x, ∑ i, W x i ^ 2 * hess f x (e i) (e i) ∂μ d) =
      4 * ∫ x, score x * f x ∂μ d := by
  have hc := h.continuous
  rw [← sum_int (fun (i : Fin d) (x : Vec d) => W x i ^ 2 * hess f x (e i) (e i))
    (smoothFace_cont_coord h)]
  simp_rw [smoothFace_trace_coord h]
  rw [sum_int (fun (i : Fin d) (x : Vec d) => 4 * ((3 * x i ^ 2 - 1) * f x))
    (by intro; fun_prop), ← integral_const_mul]
  congr 1
  ext x
  simp [score, sqNorm, ← Finset.mul_sum, ← Finset.sum_mul, Finset.sum_sub_distrib]

/-- Two integrations by parts. -/
theorem integral_faceCurv {d : ℕ} {f : Vec d → ℝ} (h : ContDiff ℝ 2 f) :
    (∫ x, faceCurv f x ∂cubeProb d) = 4 * deltaOf f := by
  unfold faceCurv deltaOf
  rw [← smoothFace_mu_eq, integral_neg, mul_neg]
  exact congrArg Neg.neg (smoothFace_trace h)

private theorem smoothFace_support {d : ℕ} {f : Vec d → ℝ} (h : ContDiff ℝ 2 f)
    (hc : ∀ x ∈ cube d, ∀ v, hess f x v v ≤ 0)
    {x v : Vec d} (hx : x ∈ cube d) (hv : x + v ∈ cube d) :
    f (x + v) - f x ≤ fderiv ℝ f x v := by
  have hseg := smoothFace_ray_concave h hc hx hv
  have ht := hseg.slope_le_of_hasDerivAt (left_mem_Icc.mpr zero_le_one)
    (right_mem_Icc.mpr zero_le_one) zero_lt_one
    (along (f := f) (x := x) (d := v) (t := 0) (h.differentiable (by decide) _))
  simpa only [slope_def_field, ray, one_smul, zero_smul, add_zero, sub_zero, div_one] using ht

private theorem smoothFace_step {d : ℕ} {x : Vec d} (hx : x ∈ cube d)
    (A : Vec d →L[ℝ] ℝ) :
    ∃ v : Vec d, x + v ∈ cube d ∧
      A v = -((∑ i, edge x i * |A (Pi.single i 1)|) / 2) := by
  let v : Vec d := fun i =>
    if 0 ≤ A (Pi.single i 1) then -(edge x i / 2) else edge x i / 2
  refine ⟨v, ?_, ?_⟩
  · intro i
    have hw : 0 ≤ edge x i := by
      unfold edge
      nlinarith [(abs_le.mp (hx i)).1, (abs_le.mp (hx i)).2]
    have hv : |v i| = edge x i / 2 := by
      unfold v
      split <;> simp [abs_of_nonneg (div_nonneg hw (by norm_num : (0 : ℝ) ≤ 2))]
    change |x i + v i| ≤ 1
    have hs := abs_add_le (x i) (v i)
    rw [hv, edge] at hs
    nlinarith [sq_nonneg (1 - |x i|), sq_abs (x i)]
  · conv_lhs => rw [pi_eq_sum_univ' v]
    rw [map_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    unfold v
    split
    next ha =>
      rw [abs_of_nonneg ha]
      ring
    next ha =>
      rw [abs_of_neg (lt_of_not_ge ha)]
      ring

/-- The pointwise bound of the weighted slopes. -/
theorem slopes_le {d : ℕ} {f : Vec d → ℝ} (h : ContDiff ℝ 2 f)
    (hc : ∀ x ∈ cube d, ∀ v, hess f x v v ≤ 0) {ε : ℝ} (hl : ∀ x ∈ cube d, -ε ≤ f x) :
    ∀ x ∈ cube d, ∑ i, edge x i * |fderiv ℝ f x (Pi.single i 1)| ≤ 2 * (f x + ε) := by
  intro x hx
  obtain ⟨v, hv, he⟩ := smoothFace_step hx (fderiv ℝ f x)
  have ht := smoothFace_support h hc hx hv
  rw [he] at ht
  linarith [hl _ hv]

end CubeMarginal
