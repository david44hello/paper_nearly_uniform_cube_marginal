-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.CubeTools
public import CubeLocal.Proofs.Face.Deriv
public import CubeMarginal.Core.SmoothFace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace CubeMarginal

/-! # Calculus on the cube -/

theorem continuous_hess {d : ℕ} {f : Vec d → ℝ} (h : ContDiff ℝ 2 f) (v w : Vec d) :
    Continuous fun x => hess f x v w := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  exact ((h1.continuous_fderiv (by norm_num)).clm_apply continuous_const).clm_apply
    continuous_const

theorem continuous_faceCurv {d : ℕ} {f : Vec d → ℝ} (h : ContDiff ℝ 2 f) :
    Continuous (faceCurv f) := by
  unfold faceCurv edge
  refine (continuous_finsetSum _ fun i _ => ?_).neg
  exact ((continuous_const.sub ((continuous_apply i).pow 2)).pow 2).mul (continuous_hess h _ _)

theorem eLen_nonneg {m : ℕ} (v : Vec m) : 0 ≤ eLen v := Real.sqrt_nonneg _

theorem eLen_sq {m : ℕ} (v : Vec m) : eLen v ^ 2 = sqNorm v := Real.sq_sqrt (sqNorm_nonneg v)

theorem continuous_eLen (m : ℕ) : Continuous (eLen : Vec m → ℝ) := (continuous_sqNorm m).sqrt

theorem abs_sum_mul_le {m : ℕ} (v w : Vec m) : |∑ j, v j * w j| ≤ eLen v * eLen w := by
  rw [eLen, eLen, ← Real.sqrt_mul (sqNorm_nonneg v)]
  exact Real.abs_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

theorem edge_mem {d : ℕ} {x : Vec d} (hx : x ∈ cube d) (i : Fin d) :
    |x i| ≤ 1 ∧ 0 ≤ edge x i ∧ edge x i ≤ 1 := by
  have h := hx i
  refine ⟨h, ?_, by unfold edge; nlinarith [sq_nonneg (x i)]⟩
  unfold edge; nlinarith [abs_nonneg (x i), sq_abs (x i)]

/-- An odd function has integral zero. -/
theorem integral_cube_odd {d : ℕ} {f : Vec d → ℝ} (h : ∀ x ∈ cube d, f (-x) = -f x) :
    (∫ x, f x ∂cubeProb d) = 0 := by
  have hm : (cubeProb d).map Neg.neg = cubeProb d := by
    rw [cubeProb, Measure.map_smul _ measurable_neg.aemeasurable]
    congr 1
    have h1 := (measurableEmbedding_neg (α := Vec d)).restrict_map
      (volume : Measure (Vec d)) (cube d)
    have h2 : (Neg.neg : Vec d → Vec d) ⁻¹' cube d = cube d := by
      ext x; simp only [mem_preimage, cube, mem_setOf_eq, Pi.neg_apply, abs_neg]
    rw [Measure.map_neg_eq_self (volume : Measure (Vec d)), h2] at h1
    exact h1.symm
  have h1 : (∫ x, f x ∂cubeProb d) = ∫ x, f (-x) ∂cubeProb d := by
    conv_lhs => rw [← hm]
    exact (measurableEmbedding_neg (α := Vec d)).integral_map f
  have h2 : (∫ x, f (-x) ∂cubeProb d) = -∫ x, f x ∂cubeProb d := by
    rw [← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_cube d] with x hx using h x hx
  linarith

/-- Integration by parts in one coordinate, with a weight that vanishes at both ends. -/
theorem cube_ibp {d : ℕ} (i : Fin d) {w w' : ℝ → ℝ} (hw : ∀ t, HasDerivAt w (w' t) t)
    (hc : Continuous w') (h1 : w 1 = 0) (h0 : w (-1) = 0) {G : Vec d → ℝ} (hG : ContDiff ℝ 1 G) :
    (∫ x, (w' (x i) * G x + w (x i) * fderiv ℝ G x (Pi.single i 1)) ∂cubeProb d) = 0 := by
  have hwc : Continuous w := continuous_iff_continuousAt.mpr fun t => (hw t).continuousAt
  have hGd : Continuous fun x => fderiv ℝ G x (Pi.single i 1) :=
    (hG.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hGc := hG.continuous
  let F : Vec d → ℝ := fun x => w' (x i) * G x + w (x i) * fderiv ℝ G x (Pi.single i 1)
  have hF : Continuous F :=
    ((hc.comp (continuous_apply i)).mul hGc).add ((hwc.comp (continuous_apply i)).mul hGd)
  rw [cubeProb_eq_local]
  refine CubeLocal.Face.slice_zero i hF fun x _ hxi => ?_
  let P : ℝ → ℝ := fun t => w t * G (CubeLocal.Face.ray x (CubeLocal.Face.e i) t)
  have hr : Continuous (CubeLocal.Face.ray x (CubeLocal.Face.e i)) :=
    continuous_iff_continuousAt.2 fun t => (CubeLocal.Face.dray x (CubeLocal.Face.e i) t).continuousAt
  have hP (t : ℝ) : HasDerivAt P (F (CubeLocal.Face.ray x (CubeLocal.Face.e i) t)) t := by
    have h := (hw t).fun_mul (CubeLocal.Face.along (f := G) (x := x) (d := CubeLocal.Face.e i)
      (t := t) (hG.differentiable (by norm_num) _))
    simp only [F, CubeLocal.Face.ray_i hxi]
    exact h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hP t)
    ((hF.comp hr).intervalIntegrable _ _)]
  simp only [P, h1, h0, zero_mul, sub_zero]

/-- The number `Δ` through the slopes. -/
theorem deltaOf_eq_slopes {d : ℕ} {f : Vec d → ℝ} (h : ContDiff ℝ 1 f) :
    deltaOf f = -∫ x, ∑ i, x i * edge x i * fderiv ℝ f x (Pi.single i 1) ∂cubeProb d := by
  have hfc := h.continuous
  have hd (i : Fin d) : Continuous fun x => fderiv ℝ f x (Pi.single i 1) :=
    (h.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have key (i : Fin d) : (∫ x, (3 * x i ^ 2 - 1) * f x ∂cubeProb d) =
      ∫ x, x i * edge x i * fderiv ℝ f x (Pi.single i 1) ∂cubeProb d := by
    have hw (t : ℝ) : HasDerivAt (fun t : ℝ => t ^ 3 - t) (3 * t ^ 2 - 1) t := by
      simpa using (hasDerivAt_pow 3 t).fun_sub (hasDerivAt_id' t)
    have h1 := cube_ibp i hw (by fun_prop) (by norm_num) (by norm_num) h
    have e : (fun x : Vec d => (3 * x i ^ 2 - 1) * f x +
        (x i ^ 3 - x i) * fderiv ℝ f x (Pi.single i 1)) =
        fun x => (3 * x i ^ 2 - 1) * f x - x i * edge x i * fderiv ℝ f x (Pi.single i 1) := by
      ext x; unfold edge; ring
    rw [e, integral_sub (integrable_cube (Continuous.continuousOn (by fun_prop)))
      (integrable_cube (Continuous.continuousOn (by have := hd i; unfold edge; fun_prop)))] at h1
    linarith
  unfold deltaOf
  congr 1
  have e : (fun x : Vec d => score x * f x) = fun x => ∑ i, (3 * x i ^ 2 - 1) * f x := by
    ext x; simp only [score, sqNorm, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.mul_sum]; simp
  rw [e, integral_finsetSum _ fun i _ => integrable_cube (Continuous.continuousOn (by fun_prop)),
    integral_finsetSum _ fun i _ => integrable_cube (Continuous.continuousOn
      (by have := hd i; unfold edge; fun_prop))]
  exact Finset.sum_congr rfl fun i _ => key i

/-- `Δ ≤ 2ε` for smooth concave functions above `-ε`. -/
theorem smooth_delta_le {d : ℕ} {f : Vec d → ℝ} (h : ContDiff ℝ 2 f)
    (hc : ∀ x ∈ cube d, ∀ v, hess f x v v ≤ 0) {ε : ℝ} (hl : ∀ x ∈ cube d, -ε ≤ f x)
    (hm : (∫ x, f x ∂cubeProb d) = 0) : deltaOf f ≤ 2 * ε := by
  have h1 : ContDiff ℝ 1 f := h.of_le (by norm_num)
  have hd (i : Fin d) : Continuous fun x => fderiv ℝ f x (Pi.single i 1) :=
    (h1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have hfc := h.continuous
  rw [deltaOf_eq_slopes h1, ← integral_neg]
  have h2 : (∫ x, 2 * (f x + ε) ∂cubeProb d) = 2 * ε := by
    rw [integral_const_mul, integral_add (integrable_cube hfc.continuousOn) (integrable_const _), hm,
      integral_const, probReal_univ]
    simp
  rw [← h2]
  refine integral_mono_ae (integrable_cube (Continuous.continuousOn ?_))
    (integrable_cube (Continuous.continuousOn (by fun_prop))) ?_
  · refine (continuous_finsetSum _ fun i _ => ?_).neg
    have := hd i; unfold edge; fun_prop
  filter_upwards [ae_mem_cube d] with x hx
  refine le_trans ?_ (slopes_le h hc hl x hx)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  obtain ⟨a1, a2, -⟩ := edge_mem hx i
  refine (le_abs_self _).trans ?_
  rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg a2, mul_assoc]
  exact mul_le_of_le_one_left (mul_nonneg a2 (abs_nonneg _)) a1

/-- Concavity on the cube from second derivatives along segments. -/
theorem concaveOn_cube_of_line {d : ℕ} {f : Vec d → ℝ}
    (h : ∀ a ∈ cube d, ∀ b ∈ cube d, ∃ p q : ℝ → ℝ,
      (∀ t, HasDerivAt (fun t : ℝ => f (a + t • (b - a))) (p t) t) ∧
      (∀ t, HasDerivAt p (q t) t) ∧ ∀ t ∈ Icc (0 : ℝ) 1, q t ≤ 0) :
    ConcaveOn ℝ (cube d) f := by
  refine ⟨(by rw [cube_eq_local]; exact (CubeLocal.cube_body d).convex), ?_⟩
  intro a ha b hb s t hs ht hst
  obtain ⟨p, q, h1, h2, h3⟩ := h a ha b hb
  have hg : ConcaveOn ℝ (Icc (0 : ℝ) 1) fun t : ℝ => f (a + t • (b - a)) := by
    refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc 0 1)
      (fun t _ => (h1 t).continuousAt.continuousWithinAt)
      (fun t _ => (h1 t).hasDerivWithinAt) (fun t _ => (h2 t).hasDerivWithinAt)
      (fun t ht => h3 t (interior_subset ht))
  have := hg.2 (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) hs ht hst
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, add_zero, one_smul,
    add_sub_cancel] at this
  have e : s • a + t • b = a + t • (b - a) := by
    ext i; simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination (a i) * hst
  rw [e]; simpa using this

/-- The point on a segment of the cube. -/
theorem segment_mem_cube {d : ℕ} {a b : Vec d} (ha : a ∈ cube d) (hb : b ∈ cube d) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : a + t • (b - a) ∈ cube d := by
  have hc : Convex ℝ (cube d) := by rw [cube_eq_local]; exact (CubeLocal.cube_body d).convex
  exact hc.add_smul_sub_mem ha hb ht

theorem hasDerivAt_line {d : ℕ} {f : Vec d → ℝ} (h : ContDiff ℝ 2 f) (a v : Vec d) (t : ℝ) :
    HasDerivAt (fun t : ℝ => f (a + t • v)) (fderiv ℝ f (a + t • v) v) t :=
  CubeLocal.Face.along (f := f) (x := a) (d := v) (h.differentiable (by norm_num) _)

theorem hasDerivAt_line2 {d : ℕ} {f : Vec d → ℝ} (h : ContDiff ℝ 2 f) (a v : Vec d) (t : ℝ) :
    HasDerivAt (fun t : ℝ => fderiv ℝ f (a + t • v) v) (hess f (a + t • v) v v) t := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  have h2 : HasDerivAt (fun t : ℝ => a + t • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add a
  have h3 := ((h1.differentiable (by norm_num) (a + t • v)).hasFDerivAt.comp_hasDerivAt t h2)
  exact (h3.clm_apply (hasDerivAt_const t v)).congr_deriv (by simp [hess])

theorem concaveOn_cube_of_hess {d : ℕ} {f : Vec d → ℝ} (h : ContDiff ℝ 2 f)
    (hc : ∀ x ∈ cube d, ∀ v, hess f x v v ≤ 0) : ConcaveOn ℝ (cube d) f :=
  concaveOn_cube_of_line fun a ha b hb => ⟨_, _, hasDerivAt_line h a (b - a),
    hasDerivAt_line2 h a (b - a), fun _ ht => hc _ (segment_mem_cube ha hb ht) _⟩

theorem convex_openCube (d : ℕ) : Convex ℝ (openCube d) := by
  have e : openCube d = ⋂ i : Fin d, {x : Vec d | |x i| < 1} := by ext x; simp [openCube]
  rw [e]
  refine convex_iInter fun i => ?_
  have : {x : Vec d | |x i| < 1} = (LinearMap.proj i : Vec d →ₗ[ℝ] ℝ) ⁻¹' Ioo (-1) 1 := by
    ext x; simp [abs_lt]
  rw [this]
  exact (convex_Ioo _ _).linear_preimage _

theorem boundedOnCube_of_continuous {d : ℕ} {f : Vec d → ℝ} (h : Continuous f) :
    BoundedOnCube f := by
  obtain ⟨B, hB⟩ := (isCompact_cube d).exists_bound_of_continuousOn h.continuousOn
  exact ⟨B, fun x hx => by simpa using hB x (openCube_subset_cube d hx)⟩

theorem fderiv_component {d m : ℕ} {F : Vec d → Vec m} (h : ContDiff ℝ 2 F) (x v : Vec d)
    (j : Fin m) : fderiv ℝ F x v j = fderiv ℝ (fun y => F y j) x v := by
  have h1 := hasFDerivAt_pi'.mp (h.differentiable (by norm_num) x).hasFDerivAt j
  rw [h1.fderiv]; rfl

/-- `√(1+|y|²)` along a line. -/
theorem sqrt_second {m : ℕ} {y y1 y2 : ℝ → Vec m}
    (h1 : ∀ t j, HasDerivAt (fun t => y t j) (y1 t j) t)
    (h2 : ∀ t j, HasDerivAt (fun t => y1 t j) (y2 t j) t) : ∃ p q : ℝ → ℝ,
      (∀ t, HasDerivAt (fun t => Real.sqrt (1 + sqNorm (y t))) (p t) t) ∧
      (∀ t, HasDerivAt p (q t) t) ∧ ∀ t, q t ≤ sqNorm (y1 t) + eLen (y2 t) := by
  let φ : ℝ → ℝ := fun t => Real.sqrt (1 + sqNorm (y t))
  let D : ℝ → ℝ := fun t => ∑ j, y t j * y1 t j
  let E : ℝ → ℝ := fun t => ∑ j, (y1 t j * y1 t j + y t j * y2 t j)
  have hS (t : ℝ) : 0 < 1 + sqNorm (y t) := by linarith [sqNorm_nonneg (y t)]
  have hφ1 (t : ℝ) : 1 ≤ φ t := Real.one_le_sqrt.mpr (by linarith [sqNorm_nonneg (y t)])
  have hφ (t : ℝ) : 0 < φ t := zero_lt_one.trans_le (hφ1 t)
  have hdS (t : ℝ) : HasDerivAt (fun t => 1 + sqNorm (y t)) (2 * D t) t := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (h1 t j).fun_pow 2
    refine (h.const_add 1).congr_deriv ?_
    simp only [D, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  have hdφ (t : ℝ) : HasDerivAt φ (D t / φ t) t := by
    refine ((hdS t).sqrt (hS t).ne').congr_deriv ?_
    change 2 * D t / (2 * φ t) = _
    rw [mul_div_mul_left _ _ two_ne_zero]
  have hdD (t : ℝ) : HasDerivAt D (E t) t :=
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ => (h1 t j).fun_mul (h2 t j)
  refine ⟨fun t => D t / φ t, fun t => (E t * φ t - D t * (D t / φ t)) / φ t ^ 2, hdφ,
    fun t => (hdD t).fun_div (hdφ t) (hφ t).ne', fun t => ?_⟩
  have hE : E t ≤ sqNorm (y1 t) + eLen (y t) * eLen (y2 t) := by
    simp only [E, Finset.sum_add_distrib]
    refine add_le_add (le_of_eq ?_) ((le_abs_self _).trans (abs_sum_mul_le _ _))
    exact Finset.sum_congr rfl fun j _ => (sq _).symm
  have hy : eLen (y t) ≤ φ t := Real.sqrt_le_sqrt (by linarith)
  have hD : 0 ≤ D t * (D t / φ t) := by
    rw [← mul_div_assoc]; exact div_nonneg (mul_self_nonneg _) (hφ t).le
  dsimp only
  rw [div_le_iff₀ (by have := hφ t; positivity)]
  have e1 := sqNorm_nonneg (y1 t)
  have e2 := eLen_nonneg (y2 t)
  have e3 : E t * φ t ≤ (sqNorm (y1 t) + φ t * eLen (y2 t)) * φ t :=
    mul_le_mul_of_nonneg_right (hE.trans (by gcongr)) (hφ t).le
  have e4 : sqNorm (y1 t) * φ t ≤ sqNorm (y1 t) * φ t ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith [hφ1 t]) e1
  nlinarith

end CubeMarginal
