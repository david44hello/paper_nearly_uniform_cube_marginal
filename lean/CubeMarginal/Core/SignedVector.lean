-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.SignedScalar
public import CubeMarginal.Core.CubeTools

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

private def signedVector_sgn (b : Bool) : ℝ := if b then 1 else -1

private def signedVector_sum {m : ℕ} (e : Vec m) (σ : Fin m → Bool) : ℝ :=
  ∑ j, signedVector_sgn (σ j) * e j

private theorem signedVector_succ {m : ℕ} (e : Vec (m + 1)) (f : ℝ → ℝ) :
    ∑ σ, f (signedVector_sum e σ) = ∑ τ : Fin m → Bool,
      (f (e 0 + signedVector_sum (fun j => e j.succ) τ) +
        f (-e 0 + signedVector_sum (fun j => e j.succ) τ)) := by
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => Bool).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ => ?_
  simp [signedVector_sum, Fin.sum_univ_succ, Fin.consEquiv, signedVector_sgn]

/-- Second and fourth moment of a sum with independent signs. -/
private theorem signedVector_moments {m : ℕ} (e : Vec m) :
    (∑ σ, signedVector_sum e σ ^ 2) = 2 ^ m * sqNorm e ∧
      (∑ σ, signedVector_sum e σ ^ 4) ≤ 2 ^ m * (3 * sqNorm e ^ 2) := by
  induction m with
  | zero => simp [signedVector_sum, sqNorm]
  | succ m ih =>
    obtain ⟨h2, h4⟩ := ih fun j => e j.succ
    have hs : sqNorm e = e 0 ^ 2 + sqNorm fun j => e j.succ := by
      simp [sqNorm, Fin.sum_univ_succ]
    have hc : ∑ _τ : Fin m → Bool, (1 : ℝ) = 2 ^ m := by simp
    constructor
    · rw [signedVector_succ e fun s => s ^ 2]
      have e1 (τ : Fin m → Bool) : (e 0 + signedVector_sum (fun j => e j.succ) τ) ^ 2 +
          (-e 0 + signedVector_sum (fun j => e j.succ) τ) ^ 2 =
          2 * e 0 ^ 2 * 1 + 2 * signedVector_sum (fun j => e j.succ) τ ^ 2 := by ring
      simp_rw [e1]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2, hc, hs]
      ring
    · rw [signedVector_succ e fun s => s ^ 4]
      have e1 (τ : Fin m → Bool) : (e 0 + signedVector_sum (fun j => e j.succ) τ) ^ 4 +
          (-e 0 + signedVector_sum (fun j => e j.succ) τ) ^ 4 =
          2 * e 0 ^ 4 * 1 + 12 * e 0 ^ 2 * signedVector_sum (fun j => e j.succ) τ ^ 2 +
            2 * signedVector_sum (fun j => e j.succ) τ ^ 4 := by ring
      simp_rw [e1]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        ← Finset.mul_sum, h2, hc, hs]
      have hp : (0 : ℝ) ≤ 2 ^ m * e 0 ^ 4 := by positivity
      rw [show (2 : ℝ) ^ (m + 1) = 2 * 2 ^ m by ring]
      nlinarith

/-- Khintchine's inequality for the first moment. -/
private theorem signedVector_khintchine {m : ℕ} (e : Vec m) :
    2 ^ m * eLen e ≤ 2 * ∑ σ, |signedVector_sum e σ| := by
  obtain ⟨h2, h4⟩ := signedVector_moments e
  have hq : 0 ≤ sqNorm e := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hq.eq_or_lt with h0 | h0
  · rw [eLen, ← h0, Real.sqrt_zero, mul_zero]
    exact mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  set t := Real.sqrt (3 * sqNorm e) with ht
  have ht0 : 0 < t := Real.sqrt_pos.mpr (by positivity)
  have hts : t ^ 2 = 3 * sqNorm e := Real.sq_sqrt (by positivity)
  have hp (s : ℝ) : 3 * t ^ 2 * s ^ 2 - s ^ 4 ≤ 2 * t ^ 3 * |s| := by
    have hs := abs_nonneg s
    rw [← sq_abs s, show s ^ 4 = |s| ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
    nlinarith [mul_nonneg hs (mul_nonneg (sq_nonneg (|s| - t)) (by positivity : 0 ≤ |s| + 2 * t))]
  have h := Finset.sum_le_sum (s := Finset.univ) fun σ (_ : σ ∈ Finset.univ) =>
    hp (signedVector_sum e σ)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2] at h
  have hl : eLen e ≤ t := Real.sqrt_le_sqrt (by linarith)
  have hP : (0 : ℝ) < 2 ^ m := by positivity
  have h6 : 2 ^ m * (2 * t ^ 4 / 3) ≤ 2 * t ^ 3 * ∑ σ, |signedVector_sum e σ| := by
    have e1 : sqNorm e = t ^ 2 / 3 := by linarith
    rw [e1] at h h4
    nlinarith
  have h7 : 2 ^ m * (t / 3) ≤ ∑ σ, |signedVector_sum e σ| := by
    have h8 : 2 * t ^ 3 * (2 ^ m * (t / 3)) ≤ 2 * t ^ 3 * ∑ σ, |signedVector_sum e σ| := by
      calc _ = 2 ^ m * (2 * t ^ 4 / 3) := by ring
        _ ≤ _ := h6
    exact le_of_mul_le_mul_left h8 (by positivity)
  have h9 : eLen e ≤ 2 * (t / 3) := by
    have : eLen e ^ 2 ≤ (2 * (t / 3)) ^ 2 := by
      rw [eLen, Real.sq_sqrt hq]; nlinarith
    exact le_of_sq_le_sq this (by positivity)
  calc 2 ^ m * eLen e ≤ 2 ^ m * (2 * (t / 3)) := mul_le_mul_of_nonneg_left h9 hP.le
    _ = 2 * (2 ^ m * (t / 3)) := by ring
    _ ≤ _ := by linarith

private theorem signedVector_second {d : ℕ} {f : Vec d → ℝ} (h : ContDiff ℝ 2 f) (v w : Vec d) :
    Continuous fun x => hess f x v w := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  exact ((h1.continuous_fderiv (by norm_num)).clm_apply continuous_const).clm_apply
    continuous_const

private theorem signedVector_symm {d : ℕ} {f : Vec d → ℝ} (h : ContDiff ℝ 2 f) (x v w : Vec d) :
    hess f x v w = hess f x w v :=
  (h.contDiffAt.isSymmSndFDerivAt (by simp)) v w

private theorem signedVector_expand {d : ℕ} {f : Vec d → ℝ} (h : ContDiff ℝ 2 f)
    (x v w : Vec d) (s : ℝ) :
    hess f x (s • v + w) (s • v + w) - hess f x (s • v - w) (s • v - w) = 4 * s * hess f x v w ∧
    hess f x (s • v + w) (s • v + w) + hess f x (s • v - w) (s • v - w) =
      2 * (s ^ 2 * hess f x v v + hess f x w w) := by
  have hs := signedVector_symm h x w v
  unfold hess at *
  simp only [map_add, map_sub, map_smul, add_apply, sub_apply, smul_apply, smul_eq_mul]
  rw [hs]
  constructor <;> ring

/-- A vector-valued form below a scalar form on the diagonal is below it off the diagonal. -/
private theorem signedVector_offdiag {d m : ℕ} {F : Vec d → Vec m} {w : Vec d → ℝ} {x : Vec d}
    {a : ℝ} (hF : ∀ j, ContDiff ℝ 2 fun y => F y j) (hw : ContDiff ℝ 2 w)
    (h : ∀ v, eLen (fun j => hess (fun y => F y j) x v v) ≤ a * -hess w x v v) (v v' : Vec d) :
    ∑ j, hess (fun y => F y j) x v v' ^ 2 ≤ a ^ 2 * (-hess w x v v * -hess w x v' v') := by
  set b : Vec m := fun j => hess (fun y => F y j) x v v' with hb
  set n := eLen b with hn
  have hq : 0 ≤ sqNorm b := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hns : n ^ 2 = ∑ j, b j ^ 2 := Real.sq_sqrt hq
  have hn0 : 0 ≤ n := Real.sqrt_nonneg _
  have cs (c : Vec m) : |∑ j, b j * c j| ≤ n * eLen c := by
    rw [hn, eLen, eLen, ← Real.sqrt_mul hq]
    refine Real.abs_le_sqrt ?_
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hq2 (s : ℝ) : 0 ≤ a * -hess w x v v * (s * s) + -(2 * n) * s + a * -hess w x v' v' := by
    rcases hn0.eq_or_lt with h0 | h0
    · have h1 := (Real.sqrt_nonneg _).trans (h v)
      have h2 := (Real.sqrt_nonneg _).trans (h v')
      rw [← h0]; nlinarith [mul_self_nonneg s]
    have e1 : 4 * s * n ^ 2 = ∑ j, b j * hess (fun y => F y j) x (s • v + v') (s • v + v') -
        ∑ j, b j * hess (fun y => F y j) x (s • v - v') (s • v - v') := by
      rw [hns, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_sub, (signedVector_expand (hF j) x v v' s).1]
      simp only [hb]; ring
    have h1 := (le_abs_self _).trans (cs fun j => hess (fun y => F y j) x (s • v + v') (s • v + v'))
    have h2 := (neg_abs_le _).trans' (neg_le_neg
      (cs fun j => hess (fun y => F y j) x (s • v - v') (s • v - v')))
    have h3 := mul_le_mul_of_nonneg_left (h (s • v + v')) hn0
    have h4 := mul_le_mul_of_nonneg_left (h (s • v - v')) hn0
    have h5 := (signedVector_expand hw x v v' s).2
    have h6 : 4 * s * n ^ 2 ≤ n * (a * (-(2 * (s ^ 2 * hess w x v v + hess w x v' v')))) := by
      rw [← h5, e1]; nlinarith
    have h7 : n * (4 * s * n) ≤ n * (a * (-(2 * (s ^ 2 * hess w x v v + hess w x v' v')))) := by
      nlinarith
    have h8 := le_of_mul_le_mul_left h7 h0
    nlinarith
  have hd := discrim_le_zero hq2
  rw [discrim] at hd
  rw [← hns]
  nlinarith

/-- Lemma 2.1 for smooth functions. -/
theorem signed_vector : ∃ C : ℝ, 0 < C ∧ ∀ (d m : ℕ) (F : Vec d → Vec m) (w a : Vec d → ℝ),
    ContDiff ℝ 2 F → ContDiff ℝ 2 w → Continuous a → (∀ x ∈ cube d, 0 ≤ a x) →
    (∀ x ∈ cube d, ∀ v, hess w x v v ≤ 0) →
    (∀ x ∈ cube d, ∀ v, eLen (fun j => hess (fun y => F y j) x v v) ≤ a x * -hess w x v v) →
      (∫ x, eLen (F x - facePart F x) ∂cubeProb d) ≤ C * ∫ x, a x * faceCurv w x ∂cubeProb d := by
  obtain ⟨C, hC, h₁⟩ := signed_scalar
  refine ⟨2 * C, by positivity, fun d m F w a hF hw ha ha0 hw0 h => ?_⟩
  have hFj (j : Fin m) : ContDiff ℝ 2 fun y => F y j := contDiff_pi.mp hF j
  have hcj (j : Fin m) : Continuous fun y => F y j := (hFj j).continuous
  let g (σ : Fin m → Bool) (x : Vec d) : ℝ := signedVector_sum (F x) σ
  have hg (σ : Fin m → Bool) : ContDiff ℝ 2 (g σ) := by
    unfold g signedVector_sum
    exact ContDiff.sum fun j _ => contDiff_const.mul (hFj j)
  -- the scalar error is the signed sum of the vector error
  have hmean (σ : Fin m → Bool) : (∫ y, g σ y ∂cubeProb d) =
      ∑ j, signedVector_sgn (σ j) * ∫ y, F y j ∂cubeProb d := by
    unfold g signedVector_sum
    rw [integral_finsetSum _ fun j _ =>
      (integrable_cube (hcj j).continuousOn).const_mul _]
    simp_rw [integral_const_mul]
  have hslope (σ : Fin m → Bool) (i : Fin d) : slope (g σ) i =
      ∑ j, signedVector_sgn (σ j) * slope (fun y => F y j) i := by
    unfold slope g signedVector_sum
    have e1 : (fun x : Vec d => x i * (1 - x i ^ 2) * ∑ j, signedVector_sgn (σ j) * F x j) =
        fun x => ∑ j, signedVector_sgn (σ j) * (x i * (1 - x i ^ 2) * F x j) := by
      ext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    rw [e1, integral_finsetSum _ fun j _ => (integrable_cube (Continuous.continuousOn
      (by have := hcj j; fun_prop))).const_mul _, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul]; ring
  have herr (σ : Fin m → Bool) (x : Vec d) :
      g σ x - (∫ y, g σ y ∂cubeProb d) - ∑ i, slope (g σ) i * x i =
        signedVector_sum (F x - facePart F x) σ := by
    rw [hmean]
    simp_rw [hslope, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [g, signedVector_sum, facePart, Pi.sub_apply]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : ∑ i, signedVector_sgn (σ j) * slope (fun y => F y j) i * x i =
        signedVector_sgn (σ j) * ∑ i, slope (fun y => F y j) i * x i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1]; ring
  -- the Hessian of the signed sum
  have hhess (σ : Fin m → Bool) (x v v' : Vec d) : hess (g σ) x v v' =
      signedVector_sum (fun j => hess (fun y => F y j) x v v') σ := by
    have hd1 (j : Fin m) (y : Vec d) : DifferentiableAt ℝ (fun y => F y j) y :=
      (hFj j).differentiable (by norm_num) y
    have hd2 (j : Fin m) (y : Vec d) : DifferentiableAt ℝ (fderiv ℝ fun y => F y j) y :=
      ((hFj j).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) y
    have e1 : fderiv ℝ (g σ) = fun y => ∑ j, signedVector_sgn (σ j) • fderiv ℝ (fun y => F y j) y := by
      ext1 y
      unfold g signedVector_sum
      rw [fderiv_fun_sum fun j _ => (hd1 j y).const_mul _]
      exact Finset.sum_congr rfl fun j _ => fderiv_const_mul (hd1 j y) _
    have hd3 (j : Fin m) : DifferentiableAt ℝ
        (fun y => signedVector_sgn (σ j) • fderiv ℝ (fun y => F y j) y) x :=
      (differentiableAt_const _).fun_smul (hd2 j x)
    unfold hess
    rw [e1, fderiv_fun_sum fun j _ => hd3 j]
    have hs (s : Finset (Fin m)) (f : Fin m → (Vec d →L[ℝ] Vec d →L[ℝ] ℝ)) :
        (∑ j ∈ s, f j) v v' = ∑ j ∈ s, f j v v' := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert b s hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, add_apply, add_apply, ih]
    rw [hs]
    unfold signedVector_sum
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_fun_const_smul (hd2 j x)]
    simp
  let N (σ : Fin m → Bool) (x : Vec d) : ℝ := Real.sqrt (∑ i, ∑ j,
    (edge x i * hess (g σ) x (Pi.single i 1) (Pi.single j 1) * edge x j) ^ 2)
  have hNc (σ : Fin m → Bool) : Continuous (N σ) := by
    refine (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_).sqrt
    have := signedVector_second (hg σ) (Pi.single i 1) (Pi.single j 1)
    unfold edge; fun_prop
  have hcurv : Continuous (faceCurv w) := by
    unfold faceCurv edge
    refine (continuous_finsetSum _ fun i _ => ?_).neg
    have := signedVector_second hw (Pi.single i 1) (Pi.single i 1)
    fun_prop
  have hpoint (x : Vec d) (hx : x ∈ cube d) :
      ∑ σ, N σ x ≤ 2 ^ m * (a x * faceCurv w x) := by
    have hQ : 0 ≤ faceCurv w x := neg_nonneg.mpr (Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (hw0 x hx _))
    refine le_of_sq_le_sq ?_ (mul_nonneg (by positivity) (mul_nonneg (ha0 x hx) hQ))
    have h1 := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m → Bool)))
      (f := fun σ => N σ x)
    have h2 : ((Finset.univ : Finset (Fin m → Bool)).card : ℝ) = 2 ^ m := by simp
    rw [h2] at h1
    refine h1.trans ?_
    have h3 (σ : Fin m → Bool) : N σ x ^ 2 = ∑ i, ∑ j, edge x i ^ 2 * edge x j ^ 2 *
        signedVector_sum (fun l => hess (fun y => F y l) x (Pi.single i 1) (Pi.single j 1)) σ ^ 2 := by
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hhess]; ring
    have h4 : ∑ σ, N σ x ^ 2 ≤ 2 ^ m * (a x * faceCurv w x) ^ 2 := by
      simp_rw [h3]
      rw [Finset.sum_comm]
      have h5 (i : Fin d) : ∑ σ, ∑ j, edge x i ^ 2 * edge x j ^ 2 * signedVector_sum
          (fun l => hess (fun y => F y l) x (Pi.single i 1) (Pi.single j 1)) σ ^ 2 ≤
          ∑ j, 2 ^ m * (a x ^ 2 * ((edge x i ^ 2 * -hess w x (Pi.single i 1) (Pi.single i 1)) *
            (edge x j ^ 2 * -hess w x (Pi.single j 1) (Pi.single j 1)))) := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [← Finset.mul_sum, (signedVector_moments _).1]
        have h6 := signedVector_offdiag hFj hw (h x hx) (Pi.single i 1) (Pi.single j 1)
        have h7 : (0 : ℝ) ≤ 2 ^ m * (edge x i ^ 2 * edge x j ^ 2) := by positivity
        have h8 := mul_le_mul_of_nonneg_left h6 h7
        unfold sqNorm
        linarith
      refine (Finset.sum_le_sum fun i _ => h5 i).trans (le_of_eq ?_)
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
      unfold faceCurv
      simp only [mul_neg, Finset.sum_neg_distrib]
      ring
    nlinarith [(by positivity : (0 : ℝ) < 2 ^ m)]
  -- integrate
  have hE : Continuous fun x => F x - facePart F x := by
    refine continuous_pi fun j => ?_
    have := hcj j
    simp only [Pi.sub_apply, facePart]; fun_prop
  have hEl : Continuous fun x => eLen (F x - facePart F x) := by
    have : Continuous (sqNorm : Vec m → ℝ) := by unfold sqNorm; fun_prop
    exact (this.comp hE).sqrt
  have hsg (σ : Fin m → Bool) : Continuous fun x => |signedVector_sum (F x - facePart F x) σ| := by
    have : Continuous fun e : Vec m => signedVector_sum e σ := by unfold signedVector_sum; fun_prop
    exact (this.comp hE).abs
  have i1 := integral_mono ((integrable_cube hEl.continuousOn).const_mul (2 ^ m))
    ((integrable_finsetSum Finset.univ fun σ _ => integrable_cube (hsg σ).continuousOn).const_mul 2)
    fun x => signedVector_khintchine (F x - facePart F x)
  rw [integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun σ _ => integrable_cube (hsg σ).continuousOn] at i1
  have i2 : ∑ σ, (∫ x, |signedVector_sum (F x - facePart F x) σ| ∂cubeProb d) ≤
      C * ∑ σ, ∫ x, N σ x ∂cubeProb d := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ => ?_
    have := h₁ d (g σ) (hg σ)
    simpa only [herr] using this
  have i3 : ∑ σ, (∫ x, N σ x ∂cubeProb d) ≤ 2 ^ m * ∫ x, a x * faceCurv w x ∂cubeProb d := by
    rw [← integral_finsetSum _ fun σ _ => integrable_cube (hNc σ).continuousOn,
      ← integral_const_mul]
    refine integral_mono_ae (integrable_finsetSum _ fun σ _ => integrable_cube (hNc σ).continuousOn)
      ((integrable_cube (ha.mul hcurv).continuousOn).const_mul _) ?_
    filter_upwards [ae_mem_cube d] with x hx using hpoint x hx
  have hP : (0 : ℝ) < 2 ^ m := by positivity
  refine le_of_mul_le_mul_left ?_ hP
  calc _ ≤ 2 * ∑ σ, (∫ x, |signedVector_sum (F x - facePart F x) σ| ∂cubeProb d) := i1
    _ ≤ 2 * (C * (2 ^ m * ∫ x, a x * faceCurv w x ∂cubeProb d)) := by
        gcongr; exact i2.trans (mul_le_mul_of_nonneg_left i3 hC.le)
    _ = _ := by ring

end CubeMarginal
