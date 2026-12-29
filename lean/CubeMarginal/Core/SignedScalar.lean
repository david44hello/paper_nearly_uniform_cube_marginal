-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeLocal.Proofs.DirectFace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

open CubeLocal (Space)
open CubeLocal.Face

variable {n : ℕ} {f : Space n → ℝ}

private structure signedScalar_Smooth (f : Space n → ℝ) : Prop where
  c2 : ContDiff ℝ 2 f

private lemma signedScalar_Smooth.diff (h : signedScalar_Smooth f) :
    Differentiable ℝ f :=
  h.c2.differentiable (by decide)

private lemma signedScalar_Smooth.cont (h : signedScalar_Smooth f) :
    Continuous f :=
  h.c2.continuous

private lemma signedScalar_Smooth.c1 (h : signedScalar_Smooth f) :
    ContDiff ℝ 1 (fderiv ℝ f) :=
  h.c2.fderiv_right (by decide)

private lemma signedScalar_Smooth.dgrad (h : signedScalar_Smooth f) (i : Fin n) :
    Differentiable ℝ (fun x => grad f x i) :=
  (h.c1.clm_apply (g := fun _ => e i) contDiff_const).differentiable (by decide)

private lemma signedScalar_Smooth.cgrad (h : signedScalar_Smooth f) (i : Fin n) :
    Continuous (fun x => grad f x i) :=
  (h.dgrad i).continuous

private lemma signedScalar_Smooth.second (h : signedScalar_Smooth f) (x d v : Space n) :
    fderiv ℝ (fun z => fderiv ℝ f z d) x v = fderiv ℝ (fderiv ℝ f) x v d := by
  rw [(((h.c1.differentiable (by decide)) x).hasFDerivAt.clm_apply
    (hasFDerivAt_const d x (𝕜 := ℝ))).fderiv]
  simp

private lemma signedScalar_Smooth.cv_i (h : signedScalar_Smooth f) (m : Space n) (i : Fin n) :
    Continuous fun x => v f m x i :=
  (h.cgrad i).sub continuous_const

private lemma signedScalar_Smooth.cU (h : signedScalar_Smooth f) (i j : Fin n) :
    Continuous fun x => U f x i j := by
  have hg : ContDiff ℝ 1 (fun z => grad f z i) := h.c1.clm_apply contDiff_const
  exact (cont_W j).mul ((contDiff_one_iff_fderiv.mp hg).2.clm_apply continuous_const)

private lemma signedScalar_Smooth.dv (h : signedScalar_Smooth f) (m x : Space n) (i j : Fin n) :
    CubeLocal.Face.Part (fun z => v f m z i) x j (U f x i j) :=
  (show HasDerivAt _ _ _ from part_grad (h.dgrad i) x j).sub_const (m i)

private lemma signedScalar_Smooth.dsigned (h : signedScalar_Smooth f)
    (m x : Space n) (i j : Fin n) :
    CubeLocal.Face.Part (fun z => signedSq (v f m z i)) x j
      (2 * |v f m x i| * U f x i j) := by
  have hv := h.dv m x i j
  unfold CubeLocal.Face.Part at *
  simpa only [line_zero, Function.comp_def] using!
    (dsignedSq (v f m (line x j 0) i)).comp 0 hv

private lemma signedScalar_Smooth.cH (h : signedScalar_Smooth f) (i j : Fin n) :
    Continuous fun x => H f x i j := by
  simp_rw [H_U]
  exact (cont_W i).mul (h.cU i j)

private lemma signedScalar_Smooth.H_eq (h : signedScalar_Smooth f) (x : Space n) (i j : Fin n) :
    H f x i j = edge x i * hess f x (Pi.single i 1) (Pi.single j 1) * edge x j := by
  have hs : IsSymmSndFDerivAt ℝ f x := h.c2.contDiffAt.isSymmSndFDerivAt (by simp)
  change W x i * fderiv ℝ (fun z => fderiv ℝ f z (e i)) x (e j) * W x j =
    W x i * fderiv ℝ (fderiv ℝ f) x (e i) (e j) * W x j
  rw [h.second, hs (e j) (e i)]

-- The weighted Frobenius norm and its coordinate bounds.

private def signedScalar_N (f : Space n → ℝ) (x : Space n) : ℝ :=
  Real.sqrt (∑ i, ∑ j, H f x i j ^ 2)

private lemma signedScalar_N_nn (f : Space n → ℝ) (x : Space n) :
    0 ≤ signedScalar_N f x :=
  Real.sqrt_nonneg _

private lemma signedScalar_Smooth.cN (h : signedScalar_Smooth f) :
    Continuous (signedScalar_N f) := by
  unfold signedScalar_N
  apply Continuous.sqrt
  refine continuous_finsetSum _ fun i _ => ?_
  exact continuous_finsetSum _ fun j _ => (h.cH i j).pow 2

private lemma signedScalar_frob (f : Space n → ℝ) (x : Space n) :
    signedScalar_N f x ^ 2 = ∑ i, ∑ j, H f x i j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

private lemma signedScalar_row (f : Space n → ℝ) (x : Space n) (i : Fin n) :
    len (H f x i) ≤ signedScalar_N f x := by
  rw [← sq_le_sq₀ (len_nn _) (signedScalar_N_nn f x), len_sq, signedScalar_frob]
  exact Finset.single_le_sum (f := fun k => ∑ j, H f x k j ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private lemma signedScalar_diag (f : Space n → ℝ) (x : Space n) :
    len (fun i => |H f x i i|) ≤ signedScalar_N f x := by
  rw [← sq_le_sq₀ (len_nn _) (signedScalar_N_nn f x), len_sq, signedScalar_frob]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [sq_abs]
  exact Finset.single_le_sum (f := fun j => H f x i j ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

-- Identification of the probability measure and the affine slopes.

private lemma signedScalar_measure (n : ℕ) : cubeProb n = μ n := by
  have he : cube n = CubeLocal.cube n := by
    apply Set.ext
    intro x
    constructor
    · intro hx
      exact ⟨fun i => (abs_le.mp (hx i)).1, fun i => (abs_le.mp (hx i)).2⟩
    · intro hx i
      exact abs_le.mpr ⟨hx.1 i, hx.2 i⟩
  rw [cubeProb, he, μ_eq, ENNReal.inv_pow]

private lemma signedScalar_Smooth.by_parts (h : signedScalar_Smooth f) (i : Fin n) :
    (∫ x, W x i ^ 2 * grad f x i ∂μ n) =
      ∫ x, 4 * (x i * (1 - x i ^ 2) * f x) ∂μ n := by
  have hc := h.cont
  have hg := h.cgrad i
  let F := fun x => W x i ^ 2 * grad f x i - 4 * (x i * (1 - x i ^ 2) * f x)
  have hF : Continuous F := by unfold F; fun_prop
  rw [← sub_eq_zero, ← integral_sub (int (by fun_prop)) (int (by fun_prop))]
  apply slice_zero i hF
  intro x _ hi
  let y := ray x (e i)
  let P := fun t => (1 - t^2)^2 * f (y t)
  have hd (t : ℝ) : HasDerivAt P (F (y t)) t := by
    have hw := (hasDerivAt_id' t).pow 2 |>.const_sub 1
    have hu := along (f := f) (x := x) (d := e i) (t := t) (h.diff _)
    convert! (hw.pow 2).mul hu using 1
    simp only [F, W, y, ray_i hi, grad, Nat.cast_ofNat, Pi.pow_apply,
      Pi.mul_apply, Nat.reduceSub, pow_one]
    ring
  have hy : Continuous y := by unfold y ray; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((hF.comp hy).intervalIntegrable _ _)]
  norm_num [P]

private lemma signedScalar_Smooth.slope_eq (h : signedScalar_Smooth f) (i : Fin n) :
    slope f i = β f i := by
  rw [slope, signedScalar_measure, β, h.by_parts, integral_const_mul]
  ring

-- Regularized lengths of the clipped gradient.

private structure signedScalar_Clip (n : ℕ) where
  f : Space n → ℝ
  m : Space n
  ε : ℝ
  pos : 0 < ε
  smooth : signedScalar_Smooth f

private def signedScalar_q (k : signedScalar_Clip n) (x : Space n) (i : Fin n) : ℝ :=
  a x i * v k.f k.m x i

private def signedScalar_R (k : signedScalar_Clip n) (x : Space n) : ℝ :=
  Real.sqrt (k.ε^2 + ∑ i : Fin n, signedScalar_q k x i ^ 2)

private def signedScalar_p (k : signedScalar_Clip n) (x : Space n) (i : Fin n) : ℝ :=
  signedScalar_q k x i / signedScalar_R k x

private def signedScalar_A (k : signedScalar_Clip n) (x : Space n) (i : Fin n) : ℝ :=
  signedScalar_q k x i ^ 2 / signedScalar_R k x

private def signedScalar_C (k : signedScalar_Clip n) (x : Space n) (i j : Fin n) : ℝ :=
  a x i * U k.f x i j

private def signedScalar_proj (k : signedScalar_Clip n) (x : Space n) (j : Fin n) : ℝ :=
  ∑ i : Fin n, signedScalar_p k x i * signedScalar_C k x i j

private def signedScalar_tail (k : signedScalar_Clip n) (x : Space n) : ℝ :=
  ∑ j : Fin n, strip (x j) * signedScalar_A k x j

private def signedScalar_Z (k : signedScalar_Clip n) (x : Space n) : ℝ :=
  1000 * signedScalar_N k.f x + 2 * signedScalar_tail k x

private def signedScalar_B (k : signedScalar_Clip n) (x : Space n) (i : Fin n) : ℝ :=
  2000 * |signedScalar_p k x i| * |H k.f x i i| +
    signedScalar_p k x i ^ 2 * (1000 * signedScalar_N k.f x)

private def signedScalar_G (k : signedScalar_Clip n) (x : Space n) (i : Fin n) : ℝ :=
  2 * |signedScalar_p k x i| * len (signedScalar_C k x i) +
    signedScalar_p k x i ^ 2 * signedScalar_Z k x

private lemma signedScalar_R_pos (k : signedScalar_Clip n) (x : Space n) :
    0 < signedScalar_R k x := by
  have hp := k.pos
  unfold signedScalar_R
  positivity

private lemma signedScalar_A_nn (k : signedScalar_Clip n) (x : Space n) (i : Fin n) :
    0 ≤ signedScalar_A k x i :=
  div_nonneg (sq_nonneg _) (signedScalar_R_pos k x).le

private lemma signedScalar_cq (k : signedScalar_Clip n) (i : Fin n) :
    Continuous (fun x : Space n => signedScalar_q k x i) :=
  (ca i).mul (k.smooth.cv_i k.m i)

private lemma signedScalar_cR (k : signedScalar_Clip n) :
    Continuous (signedScalar_R k) := by
  have hs : Continuous (fun x : Space n =>
      ∑ i : Fin n, signedScalar_q k x i ^ 2) :=
    continuous_finsetSum _ fun i _ => (signedScalar_cq k i).pow 2
  unfold signedScalar_R
  exact ((continuous_const (y := k.ε ^ 2)).add hs).sqrt

private lemma signedScalar_cp (k : signedScalar_Clip n) (i : Fin n) :
    Continuous (fun x : Space n => signedScalar_p k x i) :=
  (signedScalar_cq k i).div (signedScalar_cR k) fun x => (signedScalar_R_pos k x).ne'

private lemma signedScalar_cA (k : signedScalar_Clip n) (i : Fin n) :
    Continuous (fun x : Space n => signedScalar_A k x i) :=
  ((signedScalar_cq k i).pow 2).div (signedScalar_cR k)
    fun x => (signedScalar_R_pos k x).ne'

private lemma signedScalar_cC (k : signedScalar_Clip n) (i : Fin n) :
    Continuous (fun x : Space n => signedScalar_C k x i) :=
  continuous_pi fun j => (ca i).mul (k.smooth.cU i j)

private lemma signedScalar_cStripA (k : signedScalar_Clip n) (i : Fin n) :
    Continuous (fun x : Space n => strip (x i) * signedScalar_A k x i) := by
  have hs : Continuous (fun x : Space n => strip (x i)) := by fun_prop
  exact hs.mul (signedScalar_cA k i)

private lemma signedScalar_ctail (k : signedScalar_Clip n) :
    Continuous (signedScalar_tail k) := by
  unfold signedScalar_tail
  exact continuous_finsetSum _ fun i _ => signedScalar_cStripA k i

private lemma signedScalar_cZ (k : signedScalar_Clip n) :
    Continuous (signedScalar_Z k) :=
  ((continuous_const (y := (1000 : ℝ))).mul k.smooth.cN).add
    ((continuous_const (y := (2 : ℝ))).mul (signedScalar_ctail k))

private lemma signedScalar_cB (k : signedScalar_Clip n) (i : Fin n) :
    Continuous (fun x : Space n => signedScalar_B k x i) :=
  (((continuous_const (y := (2000 : ℝ))).mul (signedScalar_cp k i).abs).mul
    (k.smooth.cH i i).abs).add
    (((signedScalar_cp k i).pow 2).mul
      ((continuous_const (y := (1000 : ℝ))).mul k.smooth.cN))

private lemma signedScalar_cG (k : signedScalar_Clip n) (i : Fin n) :
    Continuous (fun x : Space n => signedScalar_G k x i) :=
  (((continuous_const (y := (2 : ℝ))).mul (signedScalar_cp k i).abs).mul
    (cont_len.comp (signedScalar_cC k i))).add
    (((signedScalar_cp k i).pow 2).mul (signedScalar_cZ k))

private lemma signedScalar_p_sq (k : signedScalar_Clip n) (x : Space n) :
    ∑ i : Fin n, signedScalar_p k x i ^ 2 ≤ 1 := by
  simp only [signedScalar_p, div_pow, ← Finset.sum_div]
  rw [div_le_iff₀ (pow_pos (signedScalar_R_pos k x) 2), one_mul, signedScalar_R,
    Real.sq_sqrt (by positivity)]
  exact le_add_of_nonneg_left (sq_nonneg _)

private lemma signedScalar_p_len (k : signedScalar_Clip n) (x : Space n) :
    len (signedScalar_p k x) ≤ 1 := by
  rw [← sq_le_sq₀ (len_nn _) zero_le_one, len_sq, one_pow]
  exact signedScalar_p_sq k x

private lemma signedScalar_p_le (k : signedScalar_Clip n) (x : Space n) (i : Fin n) :
    |signedScalar_p k x i| ≤ 1 :=
  (le_len _ i).trans (signedScalar_p_len k x)

private lemma signedScalar_approx (k : signedScalar_Clip n) (x : Space n) :
    len (signedScalar_q k x) ≤ (∑ i : Fin n, signedScalar_A k x i) + k.ε := by
  have hr := signedScalar_R_pos k x
  have he := k.pos
  have hs : signedScalar_R k x ^ 2 =
      k.ε^2 + ∑ i : Fin n, signedScalar_q k x i ^ 2 := Real.sq_sqrt (by positivity)
  have hl := len_sq (signedScalar_q k x)
  have h1 : len (signedScalar_q k x) ≤ signedScalar_R k x := by nlinarith
  have h2 : k.ε ≤ signedScalar_R k x := by nlinarith
  simp only [signedScalar_A, ← Finset.sum_div]
  rw [← sub_le_iff_le_add, le_div_iff₀ hr]
  nlinarith [mul_le_mul_of_nonneg_right h1 hr.le, mul_le_mul_of_nonneg_left h2 he.le]

private lemma signedScalar_C_le (k : signedScalar_Clip n) {x : Space n}
    (hx : x ∈ CubeLocal.cube n) (i j : Fin n) :
    |signedScalar_C k x i j| ≤ 1000 * |H k.f x i j| := by
  obtain ⟨h1,h2⟩ := a_bounds hx i
  have hw := (bounds hx i).2.1
  rw [signedScalar_C, H_U, abs_mul, abs_mul, abs_of_nonneg hw,
    abs_of_nonneg (hw.trans h1), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)

private lemma signedScalar_C_sq (k : signedScalar_Clip n) {x : Space n}
    (hx : x ∈ CubeLocal.cube n) :
    ∑ i : Fin n, ∑ j : Fin n, signedScalar_C k x i j ^ 2 ≤
      (1000 * signedScalar_N k.f x)^2 := by
  rw [mul_pow, signedScalar_frob, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (signedScalar_C_le k hx i j) 2

private lemma signedScalar_proj_le (k : signedScalar_Clip n) {x : Space n}
    (hx : x ∈ CubeLocal.cube n) :
    len (signedScalar_proj k x) ≤ 1000 * signedScalar_N k.f x := by
  rw [← sq_le_sq₀ (len_nn _) (mul_nonneg (by norm_num) (signedScalar_N_nn k.f x)), len_sq]
  refine le_trans ?_ (signedScalar_C_sq k hx)
  rw [Finset.sum_comm (f := fun i j => signedScalar_C k x i j ^ 2)]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := (cs (signedScalar_p k x) (fun i => signedScalar_C k x i j)).trans
    (mul_le_of_le_one_left (len_nn _) (signedScalar_p_len k x))
  rw [← len_sq (fun i => signedScalar_C k x i j), ← sq_abs (signedScalar_proj k x j)]
  exact pow_le_pow_left₀ (abs_nonneg _) h _

private lemma signedScalar_abs_p_len (k : signedScalar_Clip n) (x : Space n) :
    len (fun i => |signedScalar_p k x i|) ≤ 1 := by
  simpa [len, CubeLocal.sqNorm] using signedScalar_p_len k x

private lemma signedScalar_sum_B (k : signedScalar_Clip n) (x : Space n) :
    ∑ i : Fin n, signedScalar_B k x i ≤ 3000 * signedScalar_N k.f x := by
  have ht := signedScalar_N_nn k.f x
  have hl := signedScalar_diag k.f x
  have hh := (le_abs_self _).trans
    ((cs (fun i => |signedScalar_p k x i|) (fun i => |H k.f x i i|)).trans
      ((mul_le_of_le_one_left (len_nn _) (signedScalar_abs_p_len k x)).trans hl))
  have hm := mul_le_mul_of_nonneg_right (signedScalar_p_sq k x)
    (show 0 ≤ 1000 * signedScalar_N k.f x by positivity)
  simp only [signedScalar_B, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  linarith

private lemma signedScalar_sum_G (k : signedScalar_Clip n) {x : Space n}
    (hx : x ∈ CubeLocal.cube n) :
    ∑ i : Fin n, signedScalar_G k x i ≤
      3000 * signedScalar_N k.f x + 2 * signedScalar_tail k x := by
  have ht := signedScalar_N_nn k.f x
  have hz : 0 ≤ signedScalar_Z k x := by
    unfold signedScalar_Z signedScalar_tail
    exact add_nonneg (by positivity) (mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun j _ => mul_nonneg (strip_nn _) (signedScalar_A_nn k x j)))
  have hl : len (fun i => len (signedScalar_C k x i)) ≤
      1000 * signedScalar_N k.f x := by
    rw [← sq_le_sq₀ (len_nn _) (by positivity), len_sq]
    simp_rw [len_sq]
    exact signedScalar_C_sq k hx
  have hp := signedScalar_abs_p_len k x
  have hh := (le_abs_self _).trans
    ((cs (fun i => |signedScalar_p k x i|) (fun i => len (signedScalar_C k x i))).trans
      ((mul_le_of_le_one_left (len_nn _) hp).trans hl))
  have hm := mul_le_mul_of_nonneg_right (signedScalar_p_sq k x) hz
  simp only [signedScalar_G, mul_assoc, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul]
  unfold signedScalar_Z at *
  linarith

-- Derivatives along the weighted coordinate lines.

private def signedScalar_dR (k : signedScalar_Clip n) (x : Space n) (j : Fin n) : ℝ :=
  signedScalar_proj k x j + drift x j * signedScalar_A k x j

private def signedScalar_dA (k : signedScalar_Clip n) (x : Space n) (i : Fin n) : ℝ :=
  2 * signedScalar_p k x i * signedScalar_C k x i i -
    signedScalar_p k x i ^ 2 * signedScalar_proj k x i +
    drift x i * signedScalar_A k x i * (2 - signedScalar_p k x i ^ 2)

private lemma signedScalar_dq (k : signedScalar_Clip n) (x : Space n)
    (i j : Fin n) (hj : W x j ≠ γ) :
    CubeLocal.Face.Part (fun z => signedScalar_q k z i) x j
      (signedScalar_C k x i j + if i = j then drift x j * signedScalar_q k x j else 0) := by
  have hv := k.smooth.dv k.m x i j
  have ha := da x i j hj
  unfold CubeLocal.Face.Part at *
  convert! ha.mul hv using 1
  simp only [line_zero, signedScalar_q, signedScalar_C]
  split
  · subst i; ring
  · ring

private lemma signedScalar_R_deriv (k : signedScalar_Clip n) (x : Space n)
    (j : Fin n) (hj : W x j ≠ γ) :
    CubeLocal.Face.Part (signedScalar_R k) x j (signedScalar_dR k x j) := by
  have hp := k.pos
  have hd (i : Fin n) : HasDerivAt (fun t => signedScalar_q k (line x j t) i ^ 2)
      (2 * signedScalar_q k x i *
        (signedScalar_C k x i j + if i = j then drift x j * signedScalar_q k x j else 0))
      0 := by
    have hu := signedScalar_dq k x i j hj
    unfold CubeLocal.Face.Part at hu
    simpa only [Nat.cast_ofNat, line_zero, Pi.pow_apply, Nat.reduceSub, pow_one] using! hu.pow 2
  have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hd i
  have hd' := (hs.const_add (k.ε^2)).sqrt (by dsimp; positivity)
  unfold CubeLocal.Face.Part
  convert! hd' using 1
  simp only [line_zero]
  change _ = _ / (2 * signedScalar_R k x)
  rw [eq_div_iff (by have := signedScalar_R_pos k x; positivity)]
  simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  unfold signedScalar_dR signedScalar_proj signedScalar_p signedScalar_A
  rw [add_mul, Finset.sum_mul]
  have hr := signedScalar_R_pos k x
  congr 1
  · apply Finset.sum_congr rfl; intro i _; field_simp
  · field_simp

private lemma signedScalar_dR_le (k : signedScalar_Clip n) {x : Space n}
    (hx : x ∈ CubeLocal.cube n) :
    len (signedScalar_dR k x) ≤ signedScalar_Z k x := by
  refine (len_add (signedScalar_proj k x) (fun j => drift x j * signedScalar_A k x j)).trans
    (add_le_add (signedScalar_proj_le k hx) ((len_sum _).trans ?_))
  rw [signedScalar_tail, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, abs_of_nonneg (signedScalar_A_nn k _ _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (drift_le hx j) (signedScalar_A_nn k _ _)

private lemma signedScalar_A_deriv (k : signedScalar_Clip n) (x : Space n)
    (i : Fin n) (hi : W x i ≠ γ) :
    CubeLocal.Face.Part (fun z => signedScalar_A k z i) x i (signedScalar_dA k x i) := by
  have hr := signedScalar_R_pos k x
  have hu := signedScalar_dq k x i i hi
  have hd := signedScalar_R_deriv k x i hi
  unfold CubeLocal.Face.Part at *
  convert! (hu.pow 2).div hd (by simpa only [line_zero] using hr.ne') using 1
  simp only [line_zero, Pi.pow_apply, Nat.cast_ofNat, eq_self, ite_true,
    signedScalar_dA, signedScalar_dR, signedScalar_p, signedScalar_A]
  field_simp
  ring

private lemma signedScalar_B_nn (k : signedScalar_Clip n) (x : Space n) (i : Fin n) :
    0 ≤ signedScalar_B k x i := by
  have ht := signedScalar_N_nn k.f x
  unfold signedScalar_B
  positivity

private lemma signedScalar_outward (k : signedScalar_Clip n) {x : Space n}
    (hx : x ∈ CubeLocal.cube n) (i : Fin n) :
    x i * signedScalar_dA k x i ≤ signedScalar_B k x i := by
  have hp := signedScalar_p_le k x i
  have hc := signedScalar_C_le k hx i i
  have hj := (le_len (signedScalar_proj k x) i).trans (signedScalar_proj_le k hx)
  have hl : |2 * signedScalar_p k x i * signedScalar_C k x i i -
      signedScalar_p k x i ^ 2 * signedScalar_proj k x i| ≤ signedScalar_B k x i := by
    unfold signedScalar_B
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
      calc
        _ ≤ 2 * |signedScalar_p k x i| * (1000 * |H k.f x i i|) :=
          mul_le_mul_of_nonneg_left hc (by positivity)
        _ = 2000 * |signedScalar_p k x i| * |H k.f x i i| := by ring
    · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left hj (sq_nonneg _)
  have hs : x i * drift x i ≤ 0 := by
    unfold drift
    split <;> nlinarith [sq_nonneg (x i)]
  have hq : 0 ≤ 2 - signedScalar_p k x i ^ 2 := by
    nlinarith [sq_abs (signedScalar_p k x i), abs_nonneg (signedScalar_p k x i)]
  have hd := mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg hs (signedScalar_A_nn k x i)) hq
  rw [signedScalar_dA, mul_add, ← mul_assoc, ← mul_assoc]
  refine (add_le_of_nonpos_right hd).trans ((le_abs_self _).trans ?_)
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (bounds hx i).1).trans hl

-- Control of the outer strips by a flux integral on each coordinate line.

private lemma signedScalar_flux_bound (k : signedScalar_Clip n) {x : Space n}
    (hx : x ∈ CubeLocal.cube n) (i : Fin n) (hw : 0 < W x i) :
    (W x i / denom (x i) - strip (x i)) * signedScalar_A k x i +
      flux (x i) * (signedScalar_dA k x i / W x i) ≤
    4 * γ * signedScalar_A k x i + signedScalar_B k x i -
      strip (x i) * signedScalar_A k x i := by
  have hd := denom_pos (x i)
  have h1 : W x i / denom (x i) ≤ 4 * γ := by
    rw [div_le_iff₀ hd, denom, max_eq_left (show 0 ≤ 1 - x i ^ 2 from hw.le)]
    unfold W γ
    linarith
  have h2 : flux (x i) * (signedScalar_dA k x i / W x i) ≤ signedScalar_B k x i := by
    rw [show flux (x i) * (signedScalar_dA k x i / W x i) =
        x i * signedScalar_dA k x i / denom (x i) by
      change x i * W x i / denom (x i) * _ = _; field_simp,
      div_le_iff₀ hd]
    exact (signedScalar_outward k hx i).trans
      (le_mul_of_one_le_right (signedScalar_B_nn k _ i) (denom_ge _))
  linarith [mul_le_mul_of_nonneg_right h1 (signedScalar_A_nn k x i)]

private lemma signedScalar_outer_coord (k : signedScalar_Clip n) (i : Fin n) :
    (∫ x, strip (x i) * signedScalar_A k x i ∂μ n) ≤
      4 * γ * (∫ x, signedScalar_A k x i ∂μ n) + ∫ x, signedScalar_B k x i ∂μ n := by
  let F := fun x : Space n => 4 * γ * signedScalar_A k x i + signedScalar_B k x i -
    strip (x i) * signedScalar_A k x i
  have hA : Continuous (fun x : Space n => 4 * γ * signedScalar_A k x i) :=
    (continuous_const (y := 4 * γ)).mul (signedScalar_cA k i)
  have hB := signedScalar_cB k i
  have hS := signedScalar_cStripA k i
  have hAB : Continuous (fun x : Space n =>
      4 * γ * signedScalar_A k x i + signedScalar_B k x i) :=
    hA.add hB
  have hf : Continuous F := hAB.sub hS
  suffices h : 0 ≤ ∫ x, F x ∂μ n by
    unfold F at h
    rw [integral_sub (int hAB) (int hS),
      integral_add (int hA) (int hB), integral_const_mul] at h
    exact sub_nonneg.mp h
  apply slice i hf
  intro x hx hi
  let y := ray x (e i)
  have hy : Continuous y := by unfold y ray; fun_prop
  let P := fun t => flux t * signedScalar_A k (y t) i
  have hp : Continuous P := cflux.mul ((signedScalar_cA k i).comp hy)
  have hz : P 1 - P (-1) = 0 := by norm_num [P, flux]
  rw [← hz]
  apply sub_le_int hp (hf.comp hy) {Real.sqrt (1-γ), -Real.sqrt (1-γ)} (by norm_num)
  intro t ht hs
  have hti : y t i = t := ray_i hi t
  have hyc : y t ∈ CubeLocal.cube n := ray_mem hx hi (Ioo_subset_Icc_self ht)
  have hw : 0 < 1 - t^2 := by nlinarith [ht.1,ht.2]
  have hw' : 0 < W (y t) i := by rwa [W, hti]
  have hn : W (y t) i ≠ γ := by
    rw [W, hti]
    intro he
    have hsq : t^2 = Real.sqrt (1-γ)^2 := by
      rw [Real.sq_sqrt (by norm_num [γ])]; linarith
    exact hs (by simpa using (sq_eq_sq_iff_eq_or_eq_neg.mp hsq))
  refine ⟨_, (dflux hw).mul ((signedScalar_A_deriv k (y t) i hn).at_slice hw'), ?_⟩
  have hb := signedScalar_flux_bound k hyc i hw'
  unfold F
  simp only [Function.comp_apply, W, y, ray_i hi] at hb ⊢
  exact hb

private lemma signedScalar_faceouter (k : signedScalar_Clip n) :
    (∫ x, signedScalar_tail k x ∂μ n) ≤
      4 * γ * (∫ x, ∑ i : Fin n, signedScalar_A k x i ∂μ n) +
        3000 * ∫ x, signedScalar_N k.f x ∂μ n := by
  have hh := Finset.sum_le_sum (s := Finset.univ)
    fun i _ => signedScalar_outer_coord k i
  rw [sum_int (fun i x => strip (x i) * signedScalar_A k x i) (signedScalar_cStripA k),
    Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_int (fun i x => signedScalar_A k x i) (signedScalar_cA k),
    sum_int (fun i x => signedScalar_B k x i) (signedScalar_cB k)] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  rw [← integral_const_mul]
  have hB : Continuous (fun x : Space n => ∑ i : Fin n, signedScalar_B k x i) :=
    continuous_finsetSum _ fun i _ => signedScalar_cB k i
  have hN : Continuous (fun x : Space n => 3000 * signedScalar_N k.f x) :=
    (continuous_const (y := (3000 : ℝ))).mul k.smooth.cN
  exact CubeLocal.Face.mono hB hN fun x _ => signedScalar_sum_B k x

-- The signed test functions for the clipped Cheeger inequality.

private def signedScalar_test (k : signedScalar_Clip n) (x : Space n) (i : Fin n) : ℝ :=
  signedSq (v k.f k.m x i) / signedScalar_R k x

private def signedScalar_derivTest (k : signedScalar_Clip n) (x : Space n)
    (i j : Fin n) : ℝ :=
  (2 * |v k.f k.m x i| / signedScalar_R k x) * U k.f x i j -
    (signedSq (v k.f k.m x i) / signedScalar_R k x ^ 2) * signedScalar_dR k x j

private lemma signedScalar_ctest (k : signedScalar_Clip n) (i : Fin n) :
    Continuous (fun x : Space n => signedScalar_test k x i) :=
  ((k.smooth.cv_i k.m i).abs.mul (k.smooth.cv_i k.m i)).div (signedScalar_cR k)
    fun x => (signedScalar_R_pos k x).ne'

private lemma signedScalar_test_deriv (k : signedScalar_Clip n) (x : Space n)
    (i j : Fin n) (hj : W x j ≠ γ) :
    CubeLocal.Face.Part (fun z => signedScalar_test k z i) x j
      (signedScalar_derivTest k x i j) := by
  have hv := k.smooth.dsigned k.m x i j
  have hr := signedScalar_R_deriv k x j hj
  unfold CubeLocal.Face.Part at *
  convert! hv.div hr (by simpa only [line_zero] using (signedScalar_R_pos k x).ne') using 1
  simp only [line_zero, signedScalar_derivTest]
  have := signedScalar_R_pos k x
  field_simp

private lemma signedScalar_test_bound (k : signedScalar_Clip n) {x : Space n}
    (hx : x ∈ CubeLocal.cube n) (i : Fin n) :
    a x i ^ 2 * len (signedScalar_derivTest k x i) ≤ signedScalar_G k x i := by
  let w := v k.f k.m x i
  have hr := signedScalar_R_pos k x
  have ha := (bounds hx i).2.1.trans (a_bounds hx i).1
  have hh := len_sub (fun j => 2 * |w| / signedScalar_R k x * U k.f x i j)
    (fun j => signedSq w / signedScalar_R k x ^ 2 * signedScalar_dR k x j)
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg (a x i))).trans ?_
  rw [len_mul, len_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * |w| / signedScalar_R k x),
    abs_div, signedSq, abs_mul, abs_abs, abs_of_nonneg (sq_nonneg (signedScalar_R k x)),
    mul_add]
  unfold signedScalar_G
  apply add_le_add
  · change _ ≤ 2 * |a x i * w / signedScalar_R k x| * len (fun j => a x i * U k.f x i j)
    rw [abs_div, abs_mul, abs_of_nonneg ha, abs_of_pos hr, len_mul, abs_of_nonneg ha]
    exact le_of_eq (by ring)
  · rw [← mul_assoc, ← sq, sq_abs,
      show a x i ^ 2 * (w ^ 2 / signedScalar_R k x ^ 2) = signedScalar_p k x i ^ 2 by
        simp [signedScalar_p, signedScalar_q, w, div_pow, mul_pow, mul_div_assoc]]
    exact mul_le_mul_of_nonneg_left (signedScalar_dR_le k hx) (sq_nonneg _)

private lemma signedScalar_test_center (k : signedScalar_Clip n) (i : Fin n)
    (hm : Center (fun x => a x i ^ 2) (fun x => v k.f k.m x i)) :
    Center (fun x => a x i ^ 2) (fun x => signedScalar_test k x i) := by
  have hv := k.smooth.cv_i k.m i
  have hc := hm.mul (by fun_prop) (fun _ _ => sq_nonneg _) hv
    (hv.abs.div (signedScalar_cR k) fun x => (signedScalar_R_pos k x).ne')
    (fun x _ => div_nonneg (abs_nonneg _) (signedScalar_R_pos k x).le)
  simpa only [signedScalar_test, signedSq, Pi.div_apply, div_mul_eq_mul_div] using hc

private lemma signedScalar_clip_coord (k : signedScalar_Clip n)
    (hC : CheegerClip n) (i : Fin n)
    (hm : Center (fun x => a x i ^ 2) (fun x => v k.f k.m x i)) :
    (∫ x, signedScalar_A k x i ∂μ n) ≤ 10 * ∫ x, signedScalar_G k x i ∂μ n := by
  have he (x : Space n) : a x i ^ 2 * |signedScalar_test k x i| = signedScalar_A k x i := by
    rw [signedScalar_test, abs_div, abs_of_pos (signedScalar_R_pos k x), signedSq,
      abs_mul, abs_abs, ← sq, sq_abs, signedScalar_A, signedScalar_q,
      mul_pow, mul_div_assoc]
  have hh := hC i _ _ (signedScalar_ctest k i) (signedScalar_cG k i)
    (signedScalar_test_center k i hm)
    (fun x hx => ⟨signedScalar_derivTest k x i,
      fun j => signedScalar_test_deriv k x i j (hx.2 j).2,
      signedScalar_test_bound k hx.1 i⟩)
  simpa only [he] using hh

private lemma signedScalar_faceerror (k : signedScalar_Clip n) (hC : CheegerClip n)
    (hm : ∀ i, Center (fun x => a x i ^ 2) (fun x => v k.f k.m x i)) :
    (∫ x, ∑ i : Fin n, signedScalar_A k x i ∂μ n) ≤
      30000 * (∫ x, signedScalar_N k.f x ∂μ n) +
        20 * ∫ x, signedScalar_tail k x ∂μ n := by
  have hh := Finset.sum_le_sum (s := Finset.univ)
    fun i _ => signedScalar_clip_coord k hC i (hm i)
  rw [sum_int (fun i x => signedScalar_A k x i) (signedScalar_cA k), ← Finset.mul_sum,
    sum_int (fun i x => signedScalar_G k x i) (signedScalar_cG k)] at hh
  have hG : Continuous (fun x : Space n => ∑ i : Fin n, signedScalar_G k x i) :=
    continuous_finsetSum _ fun i _ => signedScalar_cG k i
  have ht : Continuous (fun x : Space n => 3000 * signedScalar_N k.f x) :=
    (continuous_const (y := (3000 : ℝ))).mul k.smooth.cN
  have hs : Continuous (fun x : Space n => 2 * signedScalar_tail k x) :=
    (continuous_const (y := (2 : ℝ))).mul (signedScalar_ctail k)
  have hg := CubeLocal.Face.mono
    (G := fun x => 3000 * signedScalar_N k.f x + 2 * signedScalar_tail k x)
    hG (ht.add hs) (fun _ hx => signedScalar_sum_G k hx)
  rw [integral_add (int ht) (int hs),
    integral_const_mul, integral_const_mul] at hg
  linarith

private lemma signedScalar_absorption (k : signedScalar_Clip n) (hC : CheegerClip n)
    (hm : ∀ i, Center (fun x => a x i ^ 2) (fun x => v k.f k.m x i)) :
    (1 - 80 * γ) * (∫ x, ∑ i : Fin n, signedScalar_A k x i ∂μ n) ≤
      90000 * ∫ x, signedScalar_N k.f x ∂μ n := by
  linarith [signedScalar_faceerror k hC hm, signedScalar_faceouter k]

private lemma signedScalar_Smooth.clipped (h : signedScalar_Smooth f) (hC : CheegerClip n)
    (m : Space n) (hm : ∀ i, Center (fun x => a x i ^ 2) (fun x => v f m x i)) :
    (∫ x, len (fun i => a x i * v f m x i) ∂μ n) ≤
      (2250000 / 23) * (∫ x, signedScalar_N f x ∂μ n) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  let k : signedScalar_Clip n := ⟨f,m,ε,hε,h⟩
  have hh := signedScalar_absorption k hC hm
  have hQ : Continuous (signedScalar_q k) := continuous_pi (signedScalar_cq k)
  have hA : Continuous (fun x : Space n => ∑ i : Fin n, signedScalar_A k x i) :=
    continuous_finsetSum _ fun i _ => signedScalar_cA k i
  have hq := CubeLocal.Face.mono
    (F := fun x => len (signedScalar_q k x))
    (G := fun x => (∑ i : Fin n, signedScalar_A k x i) + ε)
    (cont_len.comp hQ) (hA.add (continuous_const (y := ε)))
    (fun x _ => signedScalar_approx k x)
  rw [integral_add (int hA) (integrable_const _), integral_const, probReal_univ,
    one_smul] at hq
  change (∫ x, len (signedScalar_q k x) ∂μ n) ≤
    (2250000 / 23) * (∫ x, signedScalar_N k.f x ∂μ n) + ε
  unfold γ at hh
  linarith

-- Passage from the weighted coordinate medians to the affine slopes.

private lemma signedScalar_Smooth.beta_sub (h : signedScalar_Smooth f) (m : Space n) (i : Fin n) :
    β f i - m i = 15 / 8 * ∫ x, W x i ^ 2 * v f m x i ∂μ n := by
  have hc := h.cgrad i
  simp only [v, mul_sub]
  rw [integral_sub (int (by fun_prop)) (int (by fun_prop)), integral_mul_const, W_mean, β]
  ring

private lemma signedScalar_Smooth.first_grad (h : signedScalar_Smooth f) (hC : CheegerClip n) :
    (∫ x, len (CubeLocal.Face.residual f x) ∂μ n) ≤ 281250 * ∫ x, signedScalar_N f x ∂μ n := by
  choose m hm using fun i : Fin n => center_exists (w := fun x => a x i ^ 2)
    (by fun_prop) (fun _ _ => sq_nonneg _) (h.cgrad i)
  let Q := fun x i => a x i * v f m x i
  let V := fun x i => W x i ^ 2 * v f m x i
  have hv := h.cv_i m
  have hq : Continuous Q := continuous_pi fun i => (ca i).mul (hv i)
  have hV : Continuous V := continuous_pi fun i => ((cont_W i).pow 2).mul (hv i)
  have h0 : (∫ x, len (Q x) ∂μ n) ≤
      (2250000/23) * (∫ x, signedScalar_N f x ∂μ n) := h.clipped hC m hm
  have hw (x : Space n) (hx : x ∈ CubeLocal.cube n) (i : Fin n) :
      W x i ≤ a x i ∧ 0 ≤ a x i :=
    ⟨(a_bounds hx i).1, (bounds hx i).2.1.trans (a_bounds hx i).1⟩
  have h1 : len (β f - m) ≤ 15/8 * (∫ x, len (Q x) ∂μ n) := by
    have he : β f - m = fun i => 15/8 * (∫ x, V x i ∂μ n) := funext (h.beta_sub m)
    rw [he, len_mul, abs_of_pos (by norm_num : (0:ℝ)<15/8)]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (len_int V (by intro; unfold V; fun_prop)).trans
      (CubeLocal.Face.mono (by fun_prop) (by fun_prop) ?_)
    intro x hx
    apply len_mono
    intro i
    obtain ⟨_,hl,hr⟩ := bounds hx i
    unfold V Q
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg (hw x hx i).2]
    exact mul_le_mul_of_nonneg_right (by nlinarith [(hw x hx i).1]) (abs_nonneg _)
  have hc := h.cgrad
  have h2 := CubeLocal.Face.mono (F := fun x => len (CubeLocal.Face.residual f x))
    (G := fun x => len (Q x) + len (β f - m))
    (by unfold CubeLocal.Face.residual CubeLocal.Face.weighted; simp only [Pi.sub_apply]; fun_prop)
    (by fun_prop) (by
      intro x hx
      have he : CubeLocal.Face.residual f x = fun i => W x i * v f m x i - W x i * (β f - m) i := by
        ext i
        simp [CubeLocal.Face.residual, CubeLocal.Face.weighted, v]
        ring
      rw [he]
      refine (len_sub _ _).trans (add_le_add (len_mono ?_) (len_mono ?_))
      · intro i
        unfold Q
        rw [abs_mul, abs_mul, abs_of_nonneg (bounds hx i).2.1, abs_of_nonneg (hw x hx i).2]
        exact mul_le_mul_of_nonneg_right (hw x hx i).1 (abs_nonneg _)
      · intro i
        rw [abs_mul, abs_of_nonneg (bounds hx i).2.1]
        exact mul_le_of_le_one_left (abs_nonneg _) (bounds hx i).2.2)
  rw [integral_add (int (by fun_prop)) (integrable_const _), integral_const, probReal_univ,
    one_smul] at h2
  linarith

-- The mean-zero affine error and its first-order estimate.

private lemma signedScalar_Smooth.cError (h : signedScalar_Smooth f) :
    ContDiff ℝ 1 (error f) := by
  have hc : ContDiff ℝ 1 f := h.c2.of_le (by decide)
  unfold error
  fun_prop

private lemma signedScalar_Smooth.mean_error (h : signedScalar_Smooth f) :
    (∫ x, error f x ∂μ n) = 0 := by
  have hf := h.cont
  unfold error
  rw [integral_sub (int (by fun_prop)) (int (by fun_prop)),
    integral_sub (int hf) (integrable_const _),
    ← sum_int (fun i x => β f i * x i) (by intro; fun_prop)]
  simp [integral_const_mul, coord_mean]

private lemma signedScalar_Smooth.grad_error (h : signedScalar_Smooth f) (x : Space n) :
    CubeLocal.Face.weighted x (grad (error f) x) = CubeLocal.Face.residual f x := by
  let T : Space n →L[ℝ] ℝ := ∑ i, β f i • ContinuousLinearMap.proj i
  have hT (y : Space n) : T y = ∑ i, β f i * y i := by simp [T]
  have he : error f = fun y => (f y - ∫ z, f z ∂μ n) - T y := by
    ext; rw [hT]; rfl
  have hd := (((h.diff x).hasFDerivAt.sub_const (∫ z, f z ∂μ n)).fun_sub
    (T.hasFDerivAt (x := x)))
  ext i
  simp only [CubeLocal.Face.weighted, he, CubeLocal.Face.residual, grad, Pi.sub_apply]
  rw [hd.fderiv]
  simp [hT, e, Pi.single_apply]

private lemma signedScalar_Smooth.cResid (h : signedScalar_Smooth f) :
    Continuous (CubeLocal.Face.residual f) := by
  have hc := h.cgrad
  unfold CubeLocal.Face.residual CubeLocal.Face.weighted
  simp only [Pi.sub_apply]
  fun_prop

private lemma signedScalar_Smooth.first_value (h : signedScalar_Smooth f) (hc : CheegerBase n) :
    (∫ x, |error f x| ∂μ n) ≤ 10 * ∫ x, len (CubeLocal.Face.residual f x) ∂μ n := by
  have he := h.cError.continuous
  have hr := h.cResid
  obtain ⟨m,hm⟩ := center_exists (w := fun _ => 1) continuous_const (fun _ _ => zero_le_one) he
  have ht := hc (fun x => error f x - m) (fun x => len (CubeLocal.Face.residual f x))
    (he.sub continuous_const) (cont_len.comp hr) hm (by
      intro x _
      refine ⟨CubeLocal.Face.weighted x (grad (error f) x), fun i => ?_,
        by rw [one_mul, h.grad_error]⟩
      have hd := part_grad (h.cError.differentiable (by decide)) x i
      unfold CubeLocal.Face.Part at *
      exact hd.sub_const m)
  simp only [one_mul] at ht
  have hm' := abs_integral_le_integral_abs (μ := μ n) (f := fun x => error f x - m)
  rw [integral_sub (int he) (integrable_const _), h.mean_error, integral_const, probReal_univ,
    one_smul, zero_sub, abs_neg] at hm'
  have hh := CubeLocal.Face.mono he.abs
    ((he.sub (continuous_const (y := m))).abs.add (continuous_const (y := |m|)))
    (fun x _ => by simpa using abs_sub_le (error f x) m 0)
  simp only [Pi.add_apply, Pi.sub_apply] at hh
  rw [integral_add (int (by fun_prop)) (integrable_const _), integral_const, probReal_univ,
    one_smul] at hh
  linarith

/-- The linear face estimate without a sign of the Hessian. Its full weighted Frobenius norm
stands in the place of the trace. -/
theorem signed_scalar : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (g : Vec d → ℝ), ContDiff ℝ 2 g →
    (∫ x, |g x - (∫ y, g y ∂cubeProb d) - ∑ i, slope g i * x i| ∂cubeProb d) ≤
      C * ∫ x, Real.sqrt (∑ i, ∑ j,
        (edge x i * hess g x (Pi.single i 1) (Pi.single j 1) * edge x j) ^ 2) ∂cubeProb d := by
  refine ⟨2812500, by norm_num, ?_⟩
  intro d g hg
  let h : signedScalar_Smooth g := ⟨hg⟩
  have hv := h.first_value (cheegerBase d)
  have hr := h.first_grad (cheegerClip d)
  have hh := hv.trans (mul_le_mul_of_nonneg_left hr (by norm_num))
  rw [← mul_assoc, show (10 : ℝ) * 281250 = 2812500 by norm_num] at hh
  simp only [error, ← h.slope_eq, signedScalar_N, h.H_eq, ← signedScalar_measure] at hh
  exact hh

end CubeMarginal
