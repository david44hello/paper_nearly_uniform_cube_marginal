-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.BlockTail
public import CubeMarginal.Core.HessTools

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

/-- Exponential moments from the growth of the moments. -/
private theorem blockCurv_exp {C : ℝ} (hC : 0 < C) {A : ℝ} (hA : 0 ≤ A) : ∃ κ K : ℝ,
    0 < κ ∧ 0 < K ∧ ∀ (d : ℕ) (J : Vec d → ℝ) (δ : ℝ), Continuous J → (∀ x ∈ cube d, 0 ≤ J x) →
      0 ≤ δ → δ ≤ κ → (∀ n : ℕ, 1 ≤ n → (∫ x, J x ^ n ∂cubeProb d) ≤ (C * n * δ) ^ n) →
        (∫ x, J x ^ 2 * Real.exp (A * J x) ∂cubeProb d) ≤ K * δ ^ 2 := by
  set e := Real.exp 1 with he
  have he0 : 0 < e := Real.exp_pos 1
  refine ⟨1 / (4 * e * C * (A + 1)), 8 * (2 * e * C) ^ 2, by positivity, by positivity, ?_⟩
  intro d J δ hJ hJ0 hδ hδκ hm
  let F : ℕ → Vec d → ℝ := fun m x => J x ^ 2 * ((A * J x) ^ m / m.factorial)
  have hFc (m : ℕ) : Continuous (F m) := by fun_prop
  have hFi (m : ℕ) : Integrable (F m) (cubeProb d) := integrable_cube (hFc m).continuousOn
  have hF0 (m : ℕ) (x : Vec d) (hx : x ∈ cube d) : 0 ≤ F m x := by
    have := hJ0 x hx; positivity
  have hρ : 2 * e * C * A * δ ≤ 1 / 2 := by
    have h1 : δ * (4 * e * C * (A + 1)) ≤ 1 := by
      rw [← le_div_iff₀ (by positivity)]; exact hδκ
    nlinarith [mul_nonneg hδ (by positivity : 0 ≤ 4 * e * C)]
  have hterm (m : ℕ) : (∫ x, F m x ∂cubeProb d) ≤ 4 * (2 * e * C * δ) ^ 2 * (1 / 2) ^ m := by
    have e1 : (∫ x, F m x ∂cubeProb d) = A ^ m / m.factorial * ∫ x, J x ^ (m + 2) ∂cubeProb d := by
      rw [← integral_const_mul]
      congr 1; ext x; simp only [F, mul_pow, pow_add]; ring
    have h1 := hm (m + 2) (by omega)
    have h2 : ((m + 2 : ℕ) : ℝ) ^ (m + 2) ≤ e ^ (m + 2) * (m + 2).factorial := by
      have h3 := Real.pow_div_factorial_le_exp ((m + 2 : ℕ) : ℝ) (Nat.cast_nonneg _) (m + 2)
      rw [div_le_iff₀ (by positivity)] at h3
      refine h3.trans (le_of_eq ?_)
      rw [he, ← Real.exp_nat_mul, mul_one]
    have h4 : ((m + 2).factorial : ℝ) = (m + 2) * (m + 1) * m.factorial := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have h5 : ((m : ℝ) + 2) * (m + 1) ≤ 4 * 2 ^ (m + 2) := by
      have : ∀ m : ℕ, ((m : ℝ) + 2) * (m + 1) ≤ 4 * 2 ^ (m + 2) := by
        intro m
        induction m with
        | zero => norm_num
        | succ m ih =>
          have h6 : (m : ℝ) + 2 ≤ 2 ^ (m + 2) := by
            have := (Nat.lt_two_pow_self (n := m + 2)).le
            exact_mod_cast this
          push_cast
          rw [show (2 : ℝ) ^ (m + 1 + 2) = 2 * 2 ^ (m + 2) by ring]
          nlinarith
      exact this m
    have hf : (0 : ℝ) < m.factorial := by positivity
    rw [e1]
    calc A ^ m / m.factorial * ∫ x, J x ^ (m + 2) ∂cubeProb d
        ≤ A ^ m / m.factorial * ((C * δ) ^ (m + 2) * (e ^ (m + 2) * (m + 2).factorial)) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
          rw [show C * ((m + 2 : ℕ) : ℝ) * δ = C * δ * ((m + 2 : ℕ) : ℝ) by ring, mul_pow]
          exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = A ^ m * (C * δ * e) ^ (m + 2) * (((m : ℝ) + 2) * (m + 1)) := by
          rw [h4, mul_pow (C * δ) e]; field_simp
      _ ≤ A ^ m * (C * δ * e) ^ (m + 2) * (4 * 2 ^ (m + 2)) :=
          mul_le_mul_of_nonneg_left h5 (by positivity)
      _ = 4 * (2 * e * C * δ) ^ 2 * (2 * e * C * A * δ) ^ m := by
          simp only [mul_pow, pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρ m) (by positivity)
  have hnorm (m : ℕ) : (∫ x, ‖F m x‖ ∂cubeProb d) = ∫ x, F m x ∂cubeProb d :=
    integral_congr_ae ((ae_mem_cube d).mono fun x hx => by
      simp only [Real.norm_eq_abs]; exact abs_of_nonneg (hF0 m x hx))
  have hgeo : Summable fun m : ℕ => 4 * (2 * e * C * δ) ^ 2 * (1 / 2 : ℝ) ^ m :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have hsum : Summable fun m => ∫ x, ‖F m x‖ ∂cubeProb d := by
    refine Summable.of_nonneg_of_le (fun m => integral_nonneg fun _ => norm_nonneg _)
      (fun m => ?_) hgeo
    rw [hnorm]; exact hterm m
  have hs := hasSum_integral_of_summable_integral_norm hFi hsum
  have hpt (x : Vec d) : ∑' m, F m x = J x ^ 2 * Real.exp (A * J x) := by
    rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  simp_rw [hpt] at hs
  rw [← hs.tsum_eq]
  have hs' : Summable fun m => ∫ x, F m x ∂cubeProb d := hs.summable
  refine (hs'.tsum_le_tsum hterm hgeo).trans (le_of_eq ?_)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  ring

variable {d : ℕ} {ι : Type} [Fintype ι] {s q : ι → ℕ} {c ε : ℝ} {u : Vec d → ℝ}
  {l : ι → Vec d → ℝ} {T : (i : ι) → Vec d → Vec (s i)} {G : (i : ι) → Vec d → Vec (q i)}

private def blockCurv_mult (c : ℝ) (T : (i : ι) → Vec d → Vec (s i)) (x : Vec d) : ℝ :=
  Real.exp (c * Real.sqrt (1 + ∑ i, sqNorm (T i x)))

private theorem blockCurv_smooth (hT : ∀ i, ContDiff ℝ 2 (T i)) :
    ContDiff ℝ 2 (blockCurv_mult c T) := by
  have h1 : ContDiff ℝ 2 fun x => 1 + ∑ i, sqNorm (T i x) := by
    refine contDiff_const.add (ContDiff.sum fun i _ => ?_)
    unfold sqNorm
    exact ContDiff.sum fun j _ => (contDiff_pi.mp (hT i) j).pow 2
  exact (contDiff_const.mul (h1.sqrt fun x => by
    have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sqNorm_nonneg (T i x)
    positivity)).exp

/-- The slope of the multiplier in a direction. -/
private theorem blockCurv_grad (hT : ∀ i, ContDiff ℝ 2 (T i)) (x v : Vec d) :
    fderiv ℝ (blockCurv_mult c T) x v ^ 2 ≤
      c ^ 2 * blockCurv_mult c T x ^ 2 * ∑ i, sqNorm (fderiv ℝ (T i) x v) := by
  let S : ℝ → ℝ := fun t => 1 + ∑ i, sqNorm (T i (x + t • v))
  let D : ℝ := ∑ i, ∑ j, T i x j * fderiv ℝ (T i) x v j
  have hS0 : S 0 = 1 + ∑ i, sqNorm (T i x) := by simp [S]
  have hn : 0 ≤ ∑ i, sqNorm (T i x) := Finset.sum_nonneg fun i _ => sqNorm_nonneg _
  have hSp : 0 < S 0 := by rw [hS0]; linarith
  have hdS : HasDerivAt S (2 * D) 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) =>
      HasDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
        (hasDerivAt_line (contDiff_pi.mp (hT i) j) x v 0).fun_pow 2
    refine (h.const_add 1).congr_deriv ?_
    simp only [D, Finset.mul_sum, zero_smul, add_zero]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [fderiv_component (hT i)]; push_cast; ring
  have h1 := ((hdS.sqrt hSp.ne').const_mul c).exp
  have h2 := hasDerivAt_line (blockCurv_smooth (c := c) hT) x v 0
  have h3 := h2.unique h1
  simp only [zero_smul, add_zero] at h3
  have e1 : Real.exp (c * Real.sqrt (S 0)) = blockCurv_mult c T x := by rw [hS0]; rfl
  rw [e1, mul_div_mul_left _ _ two_ne_zero] at h3
  rw [h3]
  have hD : D ^ 2 ≤ (∑ i, sqNorm (T i x)) * ∑ i, sqNorm (fderiv ℝ (T i) x v) := by
    have h4 : |D| ≤ ∑ i, eLen (T i x) * eLen (fderiv ℝ (T i) x v) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => abs_sum_mul_le _ _)
    have h5 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => eLen (T i x))
      fun i => eLen (fderiv ℝ (T i) x v)
    simp only [eLen_sq] at h5
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) h4 2).trans h5
  have hq : 0 ≤ ∑ i, sqNorm (fderiv ℝ (T i) x v) := Finset.sum_nonneg fun i _ => sqNorm_nonneg _
  have h6 : (D / Real.sqrt (S 0)) ^ 2 ≤ ∑ i, sqNorm (fderiv ℝ (T i) x v) := by
    rw [div_pow, Real.sq_sqrt hSp.le, div_le_iff₀ hSp, hS0]
    nlinarith
  calc _ = c ^ 2 * blockCurv_mult c T x ^ 2 * (D / Real.sqrt (S 0)) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)

/-- Integration by parts with a multiplier. -/
private theorem blockCurv_parts {m u : Vec d → ℝ} (hm : ContDiff ℝ 2 m) (hu : ContDiff ℝ 2 u) :
    (∫ x, m x * faceCurv u x ∂cubeProb d) = ∫ x, (∑ i, edge x i ^ 2 *
      (fderiv ℝ m x (Pi.single i 1) * fderiv ℝ u x (Pi.single i 1)) -
        4 * (m x * ∑ i, x i * edge x i * fderiv ℝ u x (Pi.single i 1))) ∂cubeProb d := by
  have c1 (f : Vec d → ℝ) (hf : ContDiff ℝ 2 f) (i : Fin d) :
      ContDiff ℝ 1 fun x => fderiv ℝ f x (Pi.single i 1) :=
    (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have key (i : Fin d) : (∫ x, -(m x * (edge x i ^ 2 *
      hess u x (Pi.single i 1) (Pi.single i 1))) ∂cubeProb d) = ∫ x, (edge x i ^ 2 *
        (fderiv ℝ m x (Pi.single i 1) * fderiv ℝ u x (Pi.single i 1)) -
          4 * (m x * (x i * edge x i * fderiv ℝ u x (Pi.single i 1)))) ∂cubeProb d := by
    have hG : ContDiff ℝ 1 fun x => m x * fderiv ℝ u x (Pi.single i 1) :=
      (hm.of_le (by norm_num)).mul (c1 u hu i)
    have hw (t : ℝ) : HasDerivAt (fun t : ℝ => (1 - t ^ 2) ^ 2) (-4 * t * (1 - t ^ 2)) t := by
      refine (((hasDerivAt_pow 2 t).const_sub 1).fun_pow 2).congr_deriv ?_
      push_cast; ring
    have h1 := cube_ibp i hw (by fun_prop) (by norm_num) (by norm_num) hG
    have h2 (x : Vec d) : fderiv ℝ (fun x => m x * fderiv ℝ u x (Pi.single i 1)) x (Pi.single i 1) =
        fderiv ℝ m x (Pi.single i 1) * fderiv ℝ u x (Pi.single i 1) +
          m x * hess u x (Pi.single i 1) (Pi.single i 1) := by
      have a1 := (hasDerivAt_line hm x (Pi.single i 1) 0).fun_mul
        (hasDerivAt_line2 hu x (Pi.single i 1) 0)
      have a2 := CubeLocal.Face.along (f := fun x => m x * fderiv ℝ u x (Pi.single i 1)) (x := x)
        (d := Pi.single i 1) (t := 0) (hG.differentiable (by norm_num) _)
      have a3 := a2.unique a1
      simp only [CubeLocal.Face.ray, zero_smul, add_zero] at a3
      exact a3
    simp_rw [h2] at h1
    have k1 : Continuous fun x => edge x i ^ 2 *
        (fderiv ℝ m x (Pi.single i 1) * fderiv ℝ u x (Pi.single i 1)) -
          4 * (m x * (x i * edge x i * fderiv ℝ u x (Pi.single i 1))) := by
      have b1 := (c1 u hu i).continuous
      have b2 := (c1 m hm i).continuous
      have b3 := hm.continuous
      unfold edge; fun_prop
    have k2 : Continuous fun x => m x * (edge x i ^ 2 *
        hess u x (Pi.single i 1) (Pi.single i 1)) := by
      have b1 := continuous_hess hu (Pi.single i 1) (Pi.single i 1)
      have b3 := hm.continuous
      unfold edge; fun_prop
    have h3 := integral_add (integrable_cube (d := d) k1.continuousOn)
      (integrable_cube (d := d) k2.continuousOn)
    have e1 : (fun x : Vec d => (edge x i ^ 2 *
        (fderiv ℝ m x (Pi.single i 1) * fderiv ℝ u x (Pi.single i 1)) -
          4 * (m x * (x i * edge x i * fderiv ℝ u x (Pi.single i 1)))) +
        m x * (edge x i ^ 2 * hess u x (Pi.single i 1) (Pi.single i 1))) = fun x =>
        -4 * x i * (1 - x i ^ 2) * (m x * fderiv ℝ u x (Pi.single i 1)) + (1 - x i ^ 2) ^ 2 *
          (fderiv ℝ m x (Pi.single i 1) * fderiv ℝ u x (Pi.single i 1) +
            m x * hess u x (Pi.single i 1) (Pi.single i 1)) := by
      ext x; unfold edge; ring
    rw [e1, h1] at h3
    rw [integral_neg]
    linarith
  have k3 (i : Fin d) : Continuous fun x => -(m x * (edge x i ^ 2 *
      hess u x (Pi.single i 1) (Pi.single i 1))) := by
    have b1 := continuous_hess hu (Pi.single i 1) (Pi.single i 1)
    have b3 := hm.continuous
    unfold edge; fun_prop
  have k4 (i : Fin d) : Continuous fun x => edge x i ^ 2 *
      (fderiv ℝ m x (Pi.single i 1) * fderiv ℝ u x (Pi.single i 1)) -
        4 * (m x * (x i * edge x i * fderiv ℝ u x (Pi.single i 1))) := by
    have b1 := (c1 u hu i).continuous
    have b2 := (c1 m hm i).continuous
    have b3 := hm.continuous
    unfold edge; fun_prop
  have e2 : (fun x => m x * faceCurv u x) = fun x => ∑ i, -(m x * (edge x i ^ 2 *
      hess u x (Pi.single i 1) (Pi.single i 1))) := by
    ext x; unfold faceCurv; rw [Finset.sum_neg_distrib, ← Finset.mul_sum, mul_neg]
  have e3 : (fun x => ∑ i, edge x i ^ 2 *
      (fderiv ℝ m x (Pi.single i 1) * fderiv ℝ u x (Pi.single i 1)) -
        4 * (m x * ∑ i, x i * edge x i * fderiv ℝ u x (Pi.single i 1))) = fun x => ∑ i,
      (edge x i ^ 2 * (fderiv ℝ m x (Pi.single i 1) * fderiv ℝ u x (Pi.single i 1)) -
        4 * (m x * (x i * edge x i * fderiv ℝ u x (Pi.single i 1)))) := by
    ext x; rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
  rw [e2, e3, integral_finsetSum _ fun i _ => integrable_cube (k3 i).continuousOn,
    integral_finsetSum _ fun i _ => integrable_cube (k4 i).continuousOn]
  exact Finset.sum_congr rfl fun i _ => key i

/-- Where the shapes are large the function `J` is not small. -/
private theorem blockCurv_large {J b η : ℝ} (hJ : 0 ≤ J) (hη : η ≤ 1 / 100) (hb0 : 0 ≤ b)
    (h : b ^ 2 ≤ 2 * (J + η) + (J + η) ^ 2) (hη0 : 0 ≤ η) (hb : 1 / 2 < b) :
    1 / 10 ≤ J ∧ b ≤ 7 * J := by
  have h1 : 1 / 10 ≤ J := by
    by_contra h2
    rw [not_le] at h2
    nlinarith
  refine ⟨h1, le_of_sq_le_sq ?_ (by positivity)⟩
  nlinarith

/-- The pointwise bound behind the integration by parts. All letters are numbers at one point. -/
private theorem blockCurv_point {c J b g σ m ε : ℝ} (hc : 0 ≤ c) (hJ : 0 ≤ J) (hε : 0 ≤ ε)
    (hε1 : ε ≤ 1 / 100) (hb0 : 0 ≤ b) (hl : 1 / 2 < b → 1 / 10 ≤ J ∧ b ≤ 7 * J) (hg : 0 ≤ g)
    (hgσ : g ≤ σ) (hσ : σ ≤ 2 * (J + ε)) (hm : m ≤ Real.exp c * Real.exp (c * b))
    (hm0 : 0 ≤ m) :
    (m - Real.exp c) * σ ≤ Real.exp (2 * c) * c * (2 * (J + b)) +
        28 * (Real.exp (2 * c) * c) * (J ^ 2 * Real.exp ((7 * c + 1) * J)) ∧
      m * g ^ 2 ≤ Real.exp (2 * c) * (4 * g + 16 * (J ^ 2 * Real.exp ((7 * c + 1) * J))) := by
  set W := J ^ 2 * Real.exp ((7 * c + 1) * J) with hW
  have hW0 : 0 ≤ W := by positivity
  have hWJ : J ^ 2 ≤ W := le_mul_of_one_le_right (sq_nonneg _) (Real.one_le_exp (by positivity))
  have hσ0 : 0 ≤ σ := hg.trans hgσ
  have e2 : Real.exp (2 * c) = Real.exp c * Real.exp c := by rw [← Real.exp_add]; ring_nf
  have ec : 1 ≤ Real.exp c := Real.one_le_exp hc
  have ecb : 1 ≤ Real.exp (c * b) := Real.one_le_exp (by positivity)
  have hd : m - Real.exp c ≤ Real.exp c * (c * b * Real.exp (c * b)) := by
    have h1 := Real.add_one_le_exp (-(c * b))
    have h2 : Real.exp (c * b) * Real.exp (-(c * b)) = 1 := by rw [← Real.exp_add]; simp
    have h3 : Real.exp (c * b) - 1 ≤ c * b * Real.exp (c * b) := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (Real.exp_pos (c * b)).le]
    nlinarith [mul_le_mul_of_nonneg_left h3 (Real.exp_pos c).le]
  have hq0 : 0 ≤ Real.exp c * (c * b * Real.exp (c * b)) := by positivity
  have hd' : (m - Real.exp c) * σ ≤ Real.exp c * (c * b * Real.exp (c * b)) * (2 * (J + ε)) :=
    (mul_le_mul_of_nonneg_right hd hσ0).trans (mul_le_mul_of_nonneg_left hσ hq0)
  have hg2 : g ^ 2 ≤ g * (2 * (J + ε)) := by nlinarith
  rcases le_or_gt b 1 with h | h
  · have h1 : Real.exp (c * b) ≤ Real.exp c := Real.exp_le_exp.mpr (by nlinarith)
    constructor
    · refine hd'.trans ?_
      have h2 : Real.exp c * (c * b * Real.exp (c * b)) ≤ Real.exp (2 * c) * c * b := by
        rw [e2]
        calc _ = Real.exp c * c * b * Real.exp (c * b) := by ring
          _ ≤ Real.exp c * c * b * Real.exp c := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = _ := by ring
      have h3 : b * (J + ε) ≤ J + b := by nlinarith
      have hP : 0 ≤ Real.exp (2 * c) * c := by positivity
      calc _ ≤ Real.exp (2 * c) * c * b * (2 * (J + ε)) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = Real.exp (2 * c) * c * (2 * (b * (J + ε))) := by ring
        _ ≤ Real.exp (2 * c) * c * (2 * (J + b)) :=
            mul_le_mul_of_nonneg_left (by linarith) hP
        _ ≤ _ := le_add_of_nonneg_right (by positivity)
    · have h2 : m ≤ Real.exp (2 * c) := by
        rw [e2]; exact hm.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos c).le)
      refine mul_le_mul h2 ?_ (sq_nonneg _) (Real.exp_pos _).le
      rcases le_or_gt J 1 with h3 | h3
      · nlinarith
      · have h4 : g ≤ 4 * J := by linarith
        nlinarith
  · obtain ⟨h1, h2⟩ := hl (by linarith)
    have h3 : Real.exp (c * b) ≤ Real.exp ((7 * c + 1) * J) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left h2 hc])
    constructor
    · refine hd'.trans ?_
      have h4 : b * Real.exp (c * b) * (2 * (J + ε)) ≤ 28 * W := by
        calc _ ≤ 7 * J * Real.exp ((7 * c + 1) * J) * (4 * J) :=
              mul_le_mul (mul_le_mul h2 h3 (Real.exp_pos _).le (by positivity)) (by linarith)
                (by positivity) (by positivity)
          _ = _ := by rw [hW]; ring
      calc _ = Real.exp c * c * (b * Real.exp (c * b) * (2 * (J + ε))) := by ring
        _ ≤ Real.exp (2 * c) * c * (28 * W) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right ?_ hc) h4 (by positivity) (by positivity)
            rw [e2]; nlinarith
        _ = 28 * (Real.exp (2 * c) * c) * W := by ring
        _ ≤ _ := le_add_of_nonneg_left (by positivity)
    · have h4 : g ^ 2 ≤ 16 * J ^ 2 := by nlinarith
      calc m * g ^ 2 ≤ (Real.exp c * Real.exp ((7 * c + 1) * J)) * (16 * J ^ 2) :=
            mul_le_mul (hm.trans (mul_le_mul_of_nonneg_left h3 (Real.exp_pos c).le)) h4
              (sq_nonneg _) (by positivity)
        _ = Real.exp c * (16 * W) := by rw [hW]; ring
        _ ≤ Real.exp (2 * c) * (4 * g + 16 * W) := by
            refine mul_le_mul ?_ (by linarith) (by positivity) (Real.exp_pos _).le
            rw [e2]; nlinarith

/-- The mixed term by the inequality of the means. -/
private theorem blockCurv_mixed {c m a v h : ℝ} (hc : 0 ≤ c) (hm : 0 ≤ m) (hh : 0 ≤ h)
    (ha : a ^ 2 ≤ c ^ 2 * m ^ 2 * (c * h)) : a * v ≤ 1 / 2 * (m * h) + 1 / 2 * c ^ 3 * (m * v ^ 2) := by
  have h1 : 0 ≤ 1 / 2 * (m * h) + 1 / 2 * c ^ 3 * (m * v ^ 2) := by positivity
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ h1)
  nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg v),
    sq_nonneg (1 / 2 * (m * h) - 1 / 2 * c ^ 3 * (m * v ^ 2))]

set_option maxHeartbeats 1000000 in
/-- The weighted curvature is still of order `Δ`. -/
theorem blocks_curv (c : ℝ) (hc : 0 ≤ c) : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ (d : ℕ) (ι : Type) [Fintype ι] (s q : ι → ℕ) (u : Vec d → ℝ) (l : ι → Vec d → ℝ)
      (T : (i : ι) → Vec d → Vec (s i)) (G : (i : ι) → Vec d → Vec (q i)) (ε : ℝ),
      SmoothBlocks c ε u l T G → ε ≤ ε₀ →
        (∫ x, Real.exp (c * Real.sqrt (1 + blockLen T x ^ 2)) * faceCurv u x ∂cubeProb d) ≤
          C * deltaOf u ∧
        (∫ x, Real.exp (u x) * max (blockLen T x - 1 / 2) 0 ^ 2 ∂cubeProb d) ≤
          C * deltaOf u ^ 2 := by
  obtain ⟨ε₁, C₁, hε₁, hC₁, h₁⟩ := blocks_tail c hc
  obtain ⟨C₃, hC₃, h₃⟩ := smooth_even_first
  obtain ⟨κ, K, hκ, hK, hexp⟩ := blockCurv_exp hC₁ (by positivity : 0 ≤ 7 * c + 1)
  set E := Real.exp (2 * c) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set A := 1 / 2 * c ^ 3 * (E * (4 * C₃ + 16 * K)) + 4 * (E * c * (2 * (C₁ + C₁)) +
    28 * (E * c) * K) + 4 * Real.exp c with hA
  have hA0 : 0 < A := by positivity
  refine ⟨min (min ε₁ (κ / 2)) (1 / (100 * (C₁ + 1))), 2 * A + 44 * K,
    lt_min (lt_min hε₁ (by positivity)) (by positivity), by positivity, ?_⟩
  intro d ι _ s q u l T G ε h hε
  have hε' : ε ≤ ε₁ ∧ ε ≤ κ / 2 ∧ ε ≤ 1 / (100 * (C₁ + 1)) :=
    ⟨hε.trans ((min_le_left _ _).trans (min_le_left _ _)),
      hε.trans ((min_le_left _ _).trans (min_le_right _ _)), hε.trans (min_le_right _ _)⟩
  obtain ⟨-, t2, J, hJc, hJ, hJm⟩ := h₁ d ι s q u l T G ε h hε'.1
  have hu0 : ∀ x ∈ cube d, ∀ v, hess u x v v ≤ 0 := fun x hx v =>
    (h.rest x hx v).trans (Finset.sum_nonpos fun i _ => h.concave i x hx v)
  obtain ⟨hD, -, hg⟩ := h₃ d u h.smooth_u hu0 h.even_u h.mean_u
  have hDε : deltaOf u ≤ 2 * ε := smooth_delta_le h.smooth_u hu0 h.lower h.mean_u
  have hε0 : 0 ≤ ε := by linarith
  have hεa : ε * (100 * (C₁ + 1)) ≤ 1 := by
    rw [← le_div_iff₀ (by positivity)]; exact hε'.2.2
  have hε1 : ε ≤ 1 / 100 := by nlinarith [mul_nonneg hε0 hC₁.le]
  have hη : C₁ * ε ≤ 1 / 100 := by nlinarith
  have hη0 : 0 ≤ C₁ * ε := by positivity
  let W : Vec d → ℝ := fun x => J x ^ 2 * Real.exp ((7 * c + 1) * J x)
  have hWc : Continuous W := by fun_prop
  have hWi : Integrable W (cubeProb d) := integrable_cube hWc.continuousOn
  have hW : (∫ x, W x ∂cubeProb d) ≤ K * deltaOf u ^ 2 :=
    hexp d J (deltaOf u) hJc (fun x hx => (hJ x hx).1) hD (by linarith [hε'.2.1]) hJm
  have hb0 (x : Vec d) : 0 ≤ blockLen T x := Real.sqrt_nonneg _
  have hbS (x : Vec d) : blockLen T x ^ 2 = ∑ i, sqNorm (T i x) :=
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sqNorm_nonneg _)
  have hbc : Continuous (blockLen T) := by
    unfold blockLen
    exact (continuous_finsetSum _ fun i _ =>
      (continuous_sqNorm _).comp (h.smooth_T i).continuous).sqrt
  have hlarge (x : Vec d) (hx : x ∈ cube d) : 1 / 2 < blockLen T x →
      1 / 10 ≤ J x ∧ blockLen T x ≤ 7 * J x :=
    blockCurv_large (hJ x hx).1 hη (hb0 x) (hJ x hx).2.2 hη0
  have huc := h.smooth_u.continuous
  constructor
  · -- the weighted curvature
    let m : Vec d → ℝ := blockCurv_mult c T
    have hm2 : ContDiff ℝ 2 m := blockCurv_smooth h.smooth_T
    have hmc := hm2.continuous
    have hm0 (x : Vec d) : 0 < m x := Real.exp_pos _
    have em : (fun x => Real.exp (c * Real.sqrt (1 + blockLen T x ^ 2)) * faceCurv u x) =
        fun x => m x * faceCurv u x := by
      ext x; rw [hbS]; rfl
    rw [em]
    let p : Fin d → Vec d → ℝ := fun i x => fderiv ℝ u x (Pi.single i 1)
    have hp (i : Fin d) : Continuous (p i) :=
      (h.smooth_u.continuous_fderiv (by norm_num)).clm_apply continuous_const
    let g : Vec d → ℝ := fun x => eLen fun i => edge x i * p i x
    have hgc : Continuous g := by
      refine (continuous_eLen d).comp (continuous_pi fun i => ?_)
      have := hp i; unfold edge; fun_prop
    let σ : Vec d → ℝ := fun x => ∑ i, x i * edge x i * p i x
    have hσc : Continuous σ := by
      refine continuous_finsetSum _ fun i _ => ?_
      have := hp i; unfold edge; fun_prop
    have hσi : (∫ x, σ x ∂cubeProb d) = -deltaOf u := by
      rw [deltaOf_eq_slopes (h.smooth_u.of_le (by norm_num)), neg_neg]
    have hZc := continuous_faceCurv h.smooth_u
    have iI : Integrable (fun x => m x * faceCurv u x) (cubeProb d) :=
      integrable_cube (hmc.mul hZc).continuousOn
    have hbi : (∫ x, blockLen T x ∂cubeProb d) ≤ C₁ * deltaOf u := by
      refine le_trans ?_ t2
      have hi (i : ι) : Integrable (fun x => eLen (T i x)) (cubeProb d) :=
        integrable_cube ((continuous_eLen _).comp (h.smooth_T i).continuous).continuousOn
      rw [← integral_finsetSum _ fun i _ => hi i]
      refine integral_mono (integrable_cube hbc.continuousOn) (integrable_finsetSum _ fun i _ => hi i)
        fun x => ?_
      have hn : 0 ≤ ∑ i, eLen (T i x) := Finset.sum_nonneg fun i _ => eLen_nonneg _
      refine le_of_sq_le_sq ?_ hn
      rw [hbS, sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← eLen_sq, sq]
      exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => eLen (T i x))
        (fun i _ => eLen_nonneg _) (Finset.mem_univ i)) (eLen_nonneg _)
    have hJ1 : (∫ x, J x ∂cubeProb d) ≤ C₁ * deltaOf u := by simpa using hJm 1 le_rfl
    let P : Vec d → ℝ := fun x => 1 / 2 * c ^ 3 * (E * (4 * g x + 16 * W x)) +
      4 * (E * c * (2 * (J x + blockLen T x)) + 28 * (E * c) * W x)
    have hpt (x : Vec d) (hx : x ∈ cube d) :
        ∑ i, edge x i ^ 2 * (fderiv ℝ m x (Pi.single i 1) * fderiv ℝ u x (Pi.single i 1)) -
          4 * (m x * σ x) ≤ 1 / 2 * (m x * faceCurv u x) + P x + -4 * Real.exp c * σ x := by
      let τ : ℝ := ∑ i, edge x i * |p i x|
      have hστ : |σ x| ≤ τ := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
        obtain ⟨a1, a2, -⟩ := edge_mem hx i
        rw [abs_mul, abs_mul, abs_of_nonneg a2, mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg a2 (abs_nonneg _)) a1)
      have hτ : τ ≤ 2 * (J x + ε) :=
        (slopes_le h.smooth_u hu0 h.lower x hx).trans (by linarith [(hJ x hx).2.1])
      have hgτ : g x ≤ τ := by
        have hn : 0 ≤ τ := Finset.sum_nonneg fun i _ =>
          mul_nonneg (edge_mem hx i).2.1 (abs_nonneg _)
        refine le_of_sq_le_sq ?_ hn
        change eLen _ ^ 2 ≤ _
        rw [eLen_sq, sqNorm, sq τ, Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        have a2 := (edge_mem hx i).2.1
        have e1 : (edge x i * p i x) ^ 2 = edge x i * |p i x| * (edge x i * |p i x|) := by
          rw [mul_pow, ← sq_abs (p i x)]; ring
        rw [e1]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i => edge x i * |p i x|)
          (fun i _ => mul_nonneg (edge_mem hx i).2.1 (abs_nonneg _)) (Finset.mem_univ i))
          (mul_nonneg a2 (abs_nonneg _))
      have hmb : m x ≤ Real.exp c * Real.exp (c * blockLen T x) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.mpr ?_
        have : Real.sqrt (1 + ∑ i, sqNorm (T i x)) ≤ 1 + blockLen T x := by
          rw [← hbS]
          exact Real.sqrt_le_iff.mpr ⟨by linarith [hb0 x], by nlinarith [hb0 x]⟩
        nlinarith
      have hmc1 : Real.exp c ≤ m x := by
        refine Real.exp_le_exp.mpr ?_
        have : 1 ≤ Real.sqrt (1 + ∑ i, sqNorm (T i x)) := by
          rw [← hbS]; exact Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (blockLen T x)])
        nlinarith
      obtain ⟨b1, b2⟩ := blockCurv_point hc (hJ x hx).1 hε0 hε1 (hb0 x) (hlarge x hx)
        (eLen_nonneg _) hgτ hτ hmb (hm0 x).le
      have hmix : ∑ i, edge x i ^ 2 *
          (fderiv ℝ m x (Pi.single i 1) * fderiv ℝ u x (Pi.single i 1)) ≤
          1 / 2 * (m x * faceCurv u x) + 1 / 2 * c ^ 3 * (m x * g x ^ 2) := by
        have e1 : 1 / 2 * (m x * faceCurv u x) + 1 / 2 * c ^ 3 * (m x * g x ^ 2) =
            ∑ i, edge x i ^ 2 * (1 / 2 * (m x * -hess u x (Pi.single i 1) (Pi.single i 1)) +
              1 / 2 * c ^ 3 * (m x * p i x ^ 2)) := by
          change 1 / 2 * (m x * faceCurv u x) + 1 / 2 * c ^ 3 * (m x * eLen _ ^ 2) = _
          rw [eLen_sq]
          simp only [faceCurv, sqNorm, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib,
            ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [e1]
        refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        refine blockCurv_mixed hc (hm0 x).le (neg_nonneg.mpr (hu0 x hx _)) ?_
        refine (blockCurv_grad h.smooth_T x (Pi.single i 1)).trans
          (mul_le_mul_of_nonneg_left ?_ (by positivity))
        have a1 := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) =>
          h.first k x hx (Pi.single i 1)
        rw [← Finset.mul_sum, Finset.sum_neg_distrib] at a1
        exact a1.trans (mul_le_mul_of_nonneg_left (neg_le_neg (h.rest x hx _)) hc)
      have hlin : -(4 * (m x * σ x)) ≤ 4 * ((m x - Real.exp c) * τ) + -4 * Real.exp c * σ x := by
        have a1 := (abs_le.mp hστ).1
        nlinarith [mul_le_mul_of_nonneg_left a1 (sub_nonneg.mpr hmc1)]
      have b3 := mul_le_mul_of_nonneg_left b2 (by positivity : 0 ≤ 1 / 2 * c ^ 3)
      simp only [P]
      linarith
    have hPc : Continuous P := by fun_prop
    have iP := integrable_cube (d := d) hPc.continuousOn
    have iσ := integrable_cube (d := d) hσc.continuousOn
    have i2 : Integrable (fun x => 1 / 2 * (m x * faceCurv u x)) (cubeProb d) := iI.const_mul _
    have i3 : Integrable (fun x => 1 / 2 * (m x * faceCurv u x) + P x) (cubeProb d) := i2.add iP
    have i4 : Integrable (fun x => -4 * Real.exp c * σ x) (cubeProb d) := iσ.const_mul _
    have hmain := blockCurv_parts hm2 h.smooth_u
    have hleft : Integrable (fun x => ∑ i, edge x i ^ 2 *
        (fderiv ℝ m x (Pi.single i 1) * fderiv ℝ u x (Pi.single i 1)) - 4 * (m x * σ x))
        (cubeProb d) := by
      refine integrable_cube (Continuous.continuousOn ?_)
      refine Continuous.sub (continuous_finsetSum _ fun i _ => ?_)
        (continuous_const.mul (hmc.mul hσc))
      have a1 := hp i
      have a2 : Continuous fun x => fderiv ℝ m x (Pi.single i 1) :=
        (hm2.continuous_fderiv (by norm_num)).clm_apply continuous_const
      unfold edge
      exact ((continuous_const.sub ((continuous_apply i).pow 2)).pow 2).mul (a2.mul a1)
    have h5 := integral_mono_ae hleft (i3.add i4) ((ae_mem_cube d).mono fun x hx => hpt x hx)
    simp only [Pi.add_apply] at h5
    rw [integral_add i3 i4, integral_add i2 iP, integral_const_mul, integral_const_mul, hσi] at h5
    have ig := integrable_cube (d := d) hgc.continuousOn
    have iJ := integrable_cube (d := d) hJc.continuousOn
    have ib := integrable_cube (d := d) hbc.continuousOn
    have hPi : (∫ x, P x ∂cubeProb d) = 1 / 2 * c ^ 3 * (E * (4 * (∫ x, g x ∂cubeProb d) +
        16 * ∫ x, W x ∂cubeProb d)) + 4 * (E * c * (2 * ((∫ x, J x ∂cubeProb d) +
          ∫ x, blockLen T x ∂cubeProb d)) + 28 * (E * c) * ∫ x, W x ∂cubeProb d) := by
      have e1 : P = fun x => (1 / 2 * c ^ 3 * E * 4) * g x + (1 / 2 * c ^ 3 * E * 16 +
          4 * 28 * (E * c)) * W x + (4 * (E * c) * 2) * J x + (4 * (E * c) * 2) * blockLen T x := by
        ext x; simp only [P]; ring
      have k1 := ig.const_mul (1 / 2 * c ^ 3 * E * 4)
      have k2 := hWi.const_mul (1 / 2 * c ^ 3 * E * 16 + 4 * 28 * (E * c))
      have k3 := iJ.const_mul (4 * (E * c) * 2)
      have k4 := ib.const_mul (4 * (E * c) * 2)
      have k12 : Integrable (fun x => 1 / 2 * c ^ 3 * E * 4 * g x + (1 / 2 * c ^ 3 * E * 16 +
          4 * 28 * (E * c)) * W x) (cubeProb d) := k1.add k2
      have k123 : Integrable (fun x => 1 / 2 * c ^ 3 * E * 4 * g x + (1 / 2 * c ^ 3 * E * 16 +
          4 * 28 * (E * c)) * W x + 4 * (E * c) * 2 * J x) (cubeProb d) := k12.add k3
      rw [e1, integral_add k123 k4, integral_add k12 k3,
        integral_add k1 k2, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_const_mul]
      ring
    have hW' : (∫ x, W x ∂cubeProb d) ≤ K * deltaOf u := by
      refine hW.trans (mul_le_mul_of_nonneg_left ?_ hK.le)
      nlinarith
    have hPA : (∫ x, P x ∂cubeProb d) ≤ (A - 4 * Real.exp c) * deltaOf u := by
      rw [hPi]
      calc _ ≤ 1 / 2 * c ^ 3 * (E * (4 * (C₃ * deltaOf u) + 16 * (K * deltaOf u))) +
            4 * (E * c * (2 * (C₁ * deltaOf u + C₁ * deltaOf u)) + 28 * (E * c) * (K * deltaOf u)) := by
            gcongr
        _ = _ := by rw [hA]; ring
    have hKD : 0 ≤ 44 * K * deltaOf u := by positivity
    have h6 : (∫ x, m x * faceCurv u x ∂cubeProb d) ≤ 1 / 2 *
        (∫ x, m x * faceCurv u x ∂cubeProb d) + (∫ x, P x ∂cubeProb d) +
          -4 * Real.exp c * -deltaOf u := by
      calc _ = _ := hmain
        _ ≤ _ := h5
    nlinarith
  · -- where the shapes are large
    have h5 : (∫ x, Real.exp (u x) * max (blockLen T x - 1 / 2) 0 ^ 2 ∂cubeProb d) ≤
        ∫ x, 44 * W x ∂cubeProb d := by
      refine integral_mono_ae (integrable_cube (Continuous.continuousOn (by fun_prop)))
        (hWi.const_mul 44) ((ae_mem_cube d).mono fun x hx => ?_)
      obtain ⟨j1, j2, j3⟩ := hJ x hx
      have hW0 : 0 ≤ W x := by simp only [W]; positivity
      dsimp only
      rcases le_or_gt (blockLen T x) (1 / 2) with h6 | h6
      · rw [max_eq_right (by linarith)]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
          zero_pow, mul_zero]; positivity
      · obtain ⟨k1, k2⟩ := hlarge x hx h6
        rw [max_eq_left (by linarith)]
        have k3 : (blockLen T x - 1 / 2) ^ 2 ≤ 44 * J x ^ 2 := by nlinarith
        have k4 : Real.exp (u x) ≤ Real.exp ((7 * c + 1) * J x) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hc j1])
        calc _ ≤ Real.exp ((7 * c + 1) * J x) * (44 * J x ^ 2) :=
              mul_le_mul k4 k3 (sq_nonneg _) (Real.exp_pos _).le
          _ = _ := by simp only [W]; ring
    rw [integral_const_mul] at h5
    have hAD : 0 ≤ 2 * A * deltaOf u ^ 2 := by positivity
    nlinarith

end CubeMarginal
