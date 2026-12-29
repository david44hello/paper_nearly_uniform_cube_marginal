-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.SmoothVelocity
public import CubeMarginal.Core.Talagrand

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace CubeMarginal

open Filter
open scoped Topology NNReal ENNReal

variable {k : ℕ}

private lemma smoothStep_sq_nonneg (x : Vec k) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma smoothStep_sq_continuous : Continuous (sqNorm (n := k)) := by
  unfold sqNorm
  fun_prop

private lemma smoothStep_sq_smul (t : ℝ) (x : Vec k) :
    sqNorm (t • x) = t ^ 2 * sqNorm x := by
  simp only [sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private lemma smoothStep_sq_sub (x y : Vec k) :
    sqNorm (x - y) ≤ 2 * sqNorm x + 2 * sqNorm y := by
  simp only [sqNorm, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith [sq_nonneg (x i + y i)]

private lemma smoothStep_norm_sq (x : Vec k) : ‖x‖ ^ 2 ≤ sqNorm x := by
  have hn := smoothStep_sq_nonneg x
  have h : ‖x‖ ≤ Real.sqrt (sqNorm x) := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro i
    rw [Real.norm_eq_abs]
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [sq_abs, Real.sq_sqrt hn]
    exact Finset.single_le_sum (f := fun j => x j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  exact ((sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).2 h).trans_eq
    (Real.sq_sqrt hn)

private lemma smoothStep_line_deriv {V : ℝ × Vec k → ℝ}
    (hV : Differentiable ℝ V) (z w : ℝ × Vec k) :
    HasDerivAt (fun t : ℝ => V (z + t • w)) (fderiv ℝ V z w) 0 := by
  have hd : HasDerivAt (fun t : ℝ => z + t • w) w 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add z
  exact (hV z).hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)

private lemma smoothStep_taylor {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (hV : SmoothPotential V α β) (z w : ℝ × Vec k) (t : ℝ) :
    V z + t * fderiv ℝ V z w + α * (w.1 ^ 2 + sqNorm w.2) / 2 * t ^ 2 ≤
        V (z + t • w) ∧
      V (z + t • w) ≤
        V z + t * fderiv ℝ V z w + β * (w.1 ^ 2 + sqNorm w.2) / 2 * t ^ 2 := by
  by_cases ht : (0 : ℝ) = t
  · subst t
    simp
  let φ : ℝ → ℝ := fun r => V (z + r • w)
  have hφ : ContDiff ℝ 2 φ := by
    exact (contDiff_infty.1 hV.smooth 2).comp
      (show ContDiff ℝ 2 (fun r : ℝ => z + r • w) by fun_prop)
  have hd : HasDerivAt φ (fderiv ℝ V z w) 0 :=
    smoothStep_line_deriv (hV.smooth.differentiable (by simp)) z w
  obtain ⟨r, _, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv
    (n := 1) ht hφ.contDiffOn
  have hdw : derivWithin φ (uIcc 0 t) 0 = fderiv ℝ V z w :=
    hd.hasDerivWithinAt.derivWithin ((uniqueDiffOn_uIcc ht) 0 left_mem_uIcc)
  have hzero : φ 0 = V z := by simp [φ]
  rw [taylorWithinEval_succ φ 0, taylor_within_zero_eval, hzero,
    iteratedDerivWithin_one, hdw] at he
  norm_num [Nat.factorial] at he
  have hshift :
      iteratedDeriv 2 (fun u : ℝ => V (z + r • w + u • w)) 0 =
        iteratedDeriv 2 φ r := by
    have e : (fun u : ℝ => V (z + r • w + u • w)) = fun u => φ (r + u) := by
      funext u
      simp only [φ, add_smul, add_assoc]
    rw [e, iteratedDeriv_comp_const_add]
    simp only [add_zero]
  have hl := hV.lower (z + r • w) w
  have hu := hV.upper (z + r • w) w
  rw [hshift] at hl hu
  change φ t - _ = _ at he
  change _ ≤ φ t ∧ φ t ≤ _
  constructor
  · linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg t)]
  · linarith [mul_le_mul_of_nonneg_right hu (sq_nonneg t)]

private lemma smoothStep_midpoint {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (hV : SmoothPotential V α β) (s : ℝ) (x y : Vec k) :
    V (s, (1 / 2 : ℝ) • (x + y)) ≤
      (V (s, x) + V (s, y)) / 2 - α * sqNorm (x - y) / 8 := by
  let z : ℝ × Vec k := (s, (1 / 2 : ℝ) • (x + y))
  let w : ℝ × Vec k := (0, x - y)
  have hp : z + (1 / 2 : ℝ) • w = (s, x) := by
    apply Prod.ext
    · simp [z, w]
    · change (1 / 2 : ℝ) • (x + y) + (1 / 2 : ℝ) • (x - y) = x
      module
  have hm : z + (-(1 / 2) : ℝ) • w = (s, y) := by
    apply Prod.ext
    · simp [z, w]
    · change (1 / 2 : ℝ) • (x + y) + (-(1 / 2) : ℝ) • (x - y) = y
      module
  have a := (smoothStep_taylor hV z w (1 / 2)).1
  have b := (smoothStep_taylor hV z w (-(1 / 2))).1
  rw [hp] at a
  rw [hm] at b
  change V z ≤ _
  have hw : w.1 ^ 2 + sqNorm w.2 = sqNorm (x - y) := by simp [w]
  rw [hw] at a b
  linarith

private lemma smoothStep_mass {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (hV : SmoothPotential V α β) (s : ℝ) :
    (∫ x, lineFiber (expPot V) s x) = 1 := by
  have hm := (lineLog_smooth hV).2.2 s
  unfold lineFiber
  rw [integral_div]
  exact div_self hm.ne'

private lemma smoothStep_fiber_exp {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (hV : SmoothPotential V α β) (s : ℝ) (x : Vec k) :
    lineFiber (expPot V) s x =
      Real.exp (-(V (s, x) + lineLog (expPot V) s)) := by
  have hm := (lineLog_smooth hV).2.2 s
  rw [lineFiber, lineLog, neg_add, Real.exp_add,
    Real.exp_neg (Real.log _), Real.exp_log hm, div_eq_mul_inv]
  rfl

private lemma smoothStep_fiber_cont {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (hV : SmoothPotential V α β) (s : ℝ) :
    Continuous (lineFiber (expPot V) s) := by
  have hv := hV.smooth.continuous
  unfold lineFiber expPot
  fun_prop

private lemma smoothStep_fiber_pos {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (hV : SmoothPotential V α β) (s : ℝ) (x : Vec k) :
    0 < lineFiber (expPot V) s x := by
  rw [smoothStep_fiber_exp hV]
  exact Real.exp_pos _

private lemma smoothStep_fiber_int {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (hV : SmoothPotential V α β) (s : ℝ) :
    Integrable (lineFiber (expPot V) s) :=
  Integrable.of_integral_ne_zero (by rw [smoothStep_mass hV]; norm_num)

private lemma smoothStep_coord_int {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (hV : SmoothPotential V α β) (s : ℝ) (i : Fin k) :
    Integrable fun x => x i * lineFiber (expPot V) s x := by
  let L := ‖fderiv ℝ V (s, (0 : Vec k))‖
  let K := (L + 2) ^ 2 / α
  have ha := hV.alpha_pos
  have hK : α * K = (L + 2) ^ 2 := mul_div_cancel₀ _ ha.ne'
  have hcont := smoothStep_fiber_cont hV s
  have hi := (smoothStep_fiber_int hV s).comp_smul
    (show (1 / 2 : ℝ) ≠ 0 by norm_num)
  refine (hi.const_mul (Real.exp (K / 2))).mono'
    (by fun_prop) (ae_of_all _ fun x => ?_)
  have hn := smoothStep_norm_sq x
  have hxi : |x i| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using norm_le_pi_norm x i
  have hlin : -L * ‖x‖ ≤ fderiv ℝ V (s, (0 : Vec k)) (0, x) := by
    have h := (fderiv ℝ V (s, (0 : Vec k))).le_opNorm (0, x)
    rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg x), Real.norm_eq_abs] at h
    change -‖fderiv ℝ V (s, (0 : Vec k))‖ * ‖x‖ ≤ _
    linarith [(abs_le.mp h).1]
  have hquad : (L + 2) * ‖x‖ ≤ α / 2 * sqNorm x + K := by
    apply (mul_le_mul_iff_right₀ ha).mp
    nlinarith only [mul_le_mul_of_nonneg_left hn (sq_nonneg α),
      sq_nonneg (α * ‖x‖ - (L + 2)), sq_nonneg (L + 2), hK]
  have ht := (smoothStep_taylor hV (s, (0 : Vec k)) (0, x) 1).1
  simp only [one_smul, Prod.mk_add_mk, add_zero, zero_add, one_mul,
    one_pow, mul_one, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true] at ht
  have hm := smoothStep_midpoint hV s x 0
  rw [add_zero, sub_zero] at hm
  have hpot : |x i| + V (s, (1 / 2 : ℝ) • x) ≤ V (s, x) + K / 2 := by
    linarith [mul_nonneg ha.le (smoothStep_sq_nonneg x)]
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (smoothStep_fiber_pos hV s x),
    smoothStep_fiber_exp hV, smoothStep_fiber_exp hV]
  calc
    _ ≤ Real.exp |x i| * Real.exp (-(V (s, x) + lineLog (expPot V) s)) := by
      exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp |x i|])
        (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith

private lemma smoothStep_density_integral {f : Vec k → ℝ}
    (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (p : Vec k → ℝ) :
    (∫ x, p x ∂densityLaw f) = ∫ x, p x * f x := by
  unfold densityLaw
  rw [integral_withDensity_eq_integral_toReal_smul hf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  change (ENNReal.ofReal (f x)).toReal • p x = p x * f x
  rw [ENNReal.toReal_ofReal (hn x), smul_eq_mul, mul_comm]

private lemma smoothStep_density_integrable {f : Vec k → ℝ}
    (hf : Measurable f) (hn : ∀ x, 0 ≤ f x) (p : Vec k → ℝ) :
    Integrable p (densityLaw f) ↔ Integrable (fun x => p x * f x) := by
  unfold densityLaw
  rw [integrable_withDensity_iff_integrable_smul' hf.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have e : (fun x => (ENNReal.ofReal (f x)).toReal • p x) =
      (fun x => p x * f x) := by
    funext x
    rw [ENNReal.toReal_ofReal (hn x), smul_eq_mul, mul_comm]
  rw [e]

private lemma smoothStep_probability {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (hV : SmoothPotential V α β) (s : ℝ) :
    IsProbabilityMeasure (densityLaw (lineFiber (expPot V) s)) := by
  apply isProbabilityMeasure_iff_real.mpr
  have h := smoothStep_density_integral (smoothStep_fiber_cont hV s).measurable
    (fun x => (smoothStep_fiber_pos hV s x).le) (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one, one_mul] at h
  exact h.trans (smoothStep_mass hV s)

private lemma smoothStep_velocity_regular {q : Vec k → ℝ}
    (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    ContDiff ℝ 1 (fun x i => -pder i q x) ∧
      HasCompactSupport (fun x i => -pder i q x) := by
  have hd : ContDiff ℝ 1 (fderiv ℝ q) :=
    (contDiff_infty.1 hq 2).fderiv_right (by norm_num)
  constructor
  · apply contDiff_pi.mpr
    intro i
    exact (hd.clm_apply
      (contDiff_const (c := (Pi.single i 1 : Vec k)))).neg
  · exact (hc.fderiv ℝ).comp_left
      (g := fun A : Vec k →L[ℝ] ℝ => fun i => -A (Pi.single i 1))
      (by ext i; simp)

private lemma smoothStep_homeomorph {b : Vec k → Vec k}
    (hb : ContDiff ℝ 1 b) (hc : HasCompactSupport b) :
    ∀ᶠ h : ℝ in 𝓝 0, ∃ T : Vec k ≃ₜ Vec k,
      (∀ x, T x = x + h • b x) ∧
      ∀ x, HasFDerivAt T
        (ContinuousLinearMap.id ℝ (Vec k) + h • fderiv ℝ b x) x := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hb one_ne_zero
  have ev : ∀ᶠ h : ℝ in 𝓝 0, |h| * (K : ℝ) < 1 := by
    have hcont : Continuous (fun h : ℝ => |h| * (K : ℝ)) := by fun_prop
    exact (hcont.tendsto 0).eventually (Iio_mem_nhds (by simp))
  filter_upwards [ev] with h hh
  let c : ℝ≥0 := ⟨|h| * (K : ℝ), by positivity⟩
  let F : Vec k → Vec k := fun x => x + h • b x
  let e := ContinuousLinearEquiv.refl ℝ (Vec k)
  have happ : ApproximatesLinearOn F (e : Vec k →L[ℝ] Vec k) univ c := by
    intro x _ y _
    change ‖x + h • b x - (y + h • b y) - (x - y)‖ ≤
      |h| * (K : ℝ) * ‖x - y‖
    rw [show x + h • b x - (y + h • b y) - (x - y) = h • (b x - b y) by
      rw [smul_sub]; abel]
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    simpa only [dist_eq_norm] using hK.dist_le_mul x y
  have hsmall : Subsingleton (Vec k) ∨
      c < ‖(e.symm : Vec k →L[ℝ] Vec k)‖₊⁻¹ := by
    rcases subsingleton_or_nontrivial (Vec k) with hsub | hnt
    · exact Or.inl hsub
    · right
      change c < ‖ContinuousLinearMap.id ℝ (Vec k)‖₊⁻¹
      rw [ContinuousLinearMap.nnnorm_id, inv_one]
      exact hh
  let T := happ.toHomeomorph F hsmall
  refine ⟨T, fun _ => rfl, ?_⟩
  intro x
  exact (hasFDerivAt_id (𝕜 := ℝ) x).add
    (((hb.differentiable one_ne_zero) x).hasFDerivAt.const_smul h)

private lemma smoothStep_det_matrix (A : Vec k →L[ℝ] Vec k) (h : ℝ) :
    (ContinuousLinearMap.id ℝ (Vec k) + h • A).det =
      (1 + h • LinearMap.toMatrix' A.toLinearMap).det := by
  change LinearMap.det ((LinearMap.id : Vec k →ₗ[ℝ] Vec k) + h • A.toLinearMap) = _
  rw [← LinearMap.det_toMatrix', map_add, map_smul, LinearMap.toMatrix'_id]

private lemma smoothStep_det_zero :
    (ContinuousLinearMap.id ℝ (Vec k)).det = 1 := by
  exact LinearMap.det_id

private lemma smoothStep_det_deriv (A : Vec k →L[ℝ] Vec k) :
    HasDerivAt
      (fun h : ℝ => (ContinuousLinearMap.id ℝ (Vec k) + h • A).det)
      (LinearMap.toMatrix' A.toLinearMap).trace 0 := by
  let M : Mat k := LinearMap.toMatrix' A.toLinearMap
  let p : Polynomial ℝ :=
    (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C).det
  have hp := p.hasDerivAt (0 : ℝ)
  have hder : p.derivative.eval 0 = M.trace :=
    Matrix.derivative_det_one_add_X_smul M
  have he : (fun t : ℝ => p.eval t) =
      (fun t : ℝ => (ContinuousLinearMap.id ℝ (Vec k) + t • A).det) := by
    funext t
    rw [smoothStep_det_matrix]
    change Polynomial.eval t
      (1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C).det =
      (1 + t • M).det
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
    apply congrArg Matrix.det
    ext i j
    change Polynomial.eval t
      ((1 + (Polynomial.X : Polynomial ℝ) • M.map Polynomial.C) i j) =
        (1 + t • M) i j
    by_cases hij : i = j <;>
      (simp [Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply,
        Matrix.one_apply, hij]
       ring)
  rw [he, hder] at hp
  exact hp

private lemma smoothStep_det_smooth :
    ContDiff ℝ 1 (fun A : Vec k →L[ℝ] Vec k =>
      (ContinuousLinearMap.id ℝ (Vec k) + A).det) := by
  have e : (fun A : Vec k →L[ℝ] Vec k =>
      (ContinuousLinearMap.id ℝ (Vec k) + A).det) =
      fun A => (1 + LinearMap.toMatrix' A.toLinearMap).det := by
    funext A
    simpa using smoothStep_det_matrix A 1
  rw [e]
  simp only [Matrix.det_apply']
  apply ContDiff.sum
  intro σ _
  apply ContDiff.mul contDiff_const
  apply contDiff_prod
  intro i _
  change ContDiff ℝ 1 (fun A : Vec k →L[ℝ] Vec k =>
    (1 : Mat k) (σ i) i + A (Pi.single i 1) (σ i))
  have h : ContDiff ℝ 1 (fun A : Vec k →L[ℝ] Vec k => A (Pi.single i 1)) :=
    contDiff_id.clm_apply contDiff_const
  exact contDiff_const.add (contDiff_pi.mp h (σ i))

private lemma smoothStep_det_bound {b : Vec k → Vec k}
    (hb : ContDiff ℝ 1 b) (hc : HasCompactSupport b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ h : ℝ in 𝓝 0, ∀ x,
      0 < (ContinuousLinearMap.id ℝ (Vec k) + h • fderiv ℝ b x).det ∧
      |Real.log (ContinuousLinearMap.id ℝ (Vec k) + h • fderiv ℝ b x).det| ≤
        |h| * K := by
  let d : (Vec k →L[ℝ] Vec k) → ℝ :=
    fun A => (ContinuousLinearMap.id ℝ (Vec k) + A).det
  have hd : ContDiff ℝ 1 d := smoothStep_det_smooth
  have hd0 : d 0 = 1 := by simp [d, smoothStep_det_zero]
  have hlog : ContDiffAt ℝ 1 (fun A => Real.log (d A)) 0 :=
    hd.contDiffAt.log (by rw [hd0]; norm_num)
  obtain ⟨L, S, hS, hL⟩ := hlog.exists_lipschitzOnWith
  have hp : {A | 0 < d A} ∈ 𝓝 (0 : Vec k →L[ℝ] Vec k) :=
    hd.continuous.continuousAt.preimage_mem_nhds
      (Ioi_mem_nhds (by rw [hd0]; norm_num))
  obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.mp (inter_mem hS hp)
  obtain ⟨B, hB⟩ := (hc.fderiv ℝ).exists_bound_of_continuous
    (hb.continuous_fderiv one_ne_zero)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨(L : ℝ) * B, by positivity, ?_⟩
  have ev : ∀ᶠ h : ℝ in 𝓝 0, |h| * B < r := by
    have ht : Continuous (fun h : ℝ => |h| * B) := by fun_prop
    exact (ht.tendsto 0).eventually (Iio_mem_nhds (by simpa using hr))
  filter_upwards [ev] with h hh
  intro x
  let A := h • fderiv ℝ b x
  have hA : ‖A‖ ≤ |h| * B := by
    dsimp only [A]
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg _)
  have hm : A ∈ S ∩ {A | 0 < d A} := by
    apply hrS
    rw [Metric.mem_ball, dist_zero_right]
    exact hA.trans_lt hh
  have h0 : (0 : Vec k →L[ℝ] Vec k) ∈ S := mem_of_mem_nhds hS
  refine ⟨hm.2, ?_⟩
  have hdist := hL.dist_le_mul A hm.1 0 h0
  rw [Real.dist_eq, hd0, Real.log_one, sub_zero, dist_zero_right] at hdist
  change |Real.log (d A)| ≤ _
  calc
    _ ≤ (L : ℝ) * ‖A‖ := hdist
    _ ≤ (L : ℝ) * (|h| * B) := mul_le_mul_of_nonneg_left hA L.coe_nonneg
    _ = _ := by ring

private lemma smoothStep_shift_int {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (hV : SmoothPotential V α β) (s t : ℝ) {b : Vec k → Vec k}
    (hb : Continuous b) (hc : HasCompactSupport b) :
    Integrable (fun x => Real.exp (-V ((s, x) + t • ((1 : ℝ), b x)))) := by
  let f : Vec k → ℝ := fun x => Real.exp (-V ((s, x) + t • ((1 : ℝ), b x)))
  let g : Vec k → ℝ := fun x => Real.exp (-V (s + t, x))
  have hv := hV.smooth.continuous
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hgi : Integrable g := by
    apply Integrable.of_integral_ne_zero
    exact ((lineLog_smooth hV).2.2 (s + t)).ne'
  have hsub : HasCompactSupport (f - g) := by
    apply hc.mono
    intro x hx
    change b x ≠ 0
    intro hbx
    apply hx
    simp [f, g, hbx, Prod.smul_mk, Prod.mk_add_mk]
  have hi := (hf.sub hg).integrable_of_hasCompactSupport
    (μ := (volume : Measure (Vec k))) hsub
  have h := hi.add hgi
  rw [sub_add_cancel] at h
  exact h

private lemma smoothStep_majorant {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (hV : SmoothPotential V α β) (s : ℝ) {b : Vec k → Vec k}
    (hb : Continuous b) (hc : HasCompactSupport b) (L : ℝ) (hL : 0 ≤ L) :
    ∃ A : Vec k → ℝ, (∀ x, 0 ≤ A x) ∧
      Integrable (fun x => Real.exp (5 * A x) * lineFiber (expPot V) s x) ∧
      ∀ h : ℝ, |h| ≤ 1 → ∀ x,
        |V ((s, x) + h • ((1 : ℝ), b x)) - V (s, x)| + |h| * L ≤
          |h| * A x := by
  let p : Vec k → ℝ := fun x => fderiv ℝ V (s, x) (1, b x)
  have hp : Continuous p := by
    have hd := hV.smooth.continuous_fderiv (by simp)
    exact (hd.comp (continuous_const.prodMk continuous_id)).clm_apply
      (continuous_const.prodMk hb)
  have hb2 : HasCompactSupport (fun x => sqNorm (b x)) :=
    hc.comp_left (g := sqNorm) (by simp [sqNorm])
  obtain ⟨B, hB⟩ := hb2.exists_bound_of_continuous
    (smoothStep_sq_continuous.comp hb)
  have hbb (x : Vec k) : sqNorm (b x) ≤ B := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (smoothStep_sq_nonneg _)] using hB x
  have hB0 := (smoothStep_sq_nonneg (b 0)).trans (hbb 0)
  have hβ := hV.alpha_pos.trans_le hV.le
  let C := β * (1 + B) / 2
  have hC : 0 ≤ C := by unfold C; positivity
  let A : Vec k → ℝ := fun x => |p x| + C + L
  have hA : ∀ x, 0 ≤ A x := fun x =>
    add_nonneg (add_nonneg (abs_nonneg _) hC) hL
  have hup (t : ℝ) (x : Vec k) :
      V ((s, x) + t • ((1 : ℝ), b x)) ≤ V (s, x) + t * p x + C * t ^ 2 := by
    have hu := (smoothStep_taylor hV (s, x) (1, b x) t).2
    have hcx : β * ((1 : ℝ) ^ 2 + sqNorm (b x)) / 2 ≤ C := by
      unfold C
      nlinarith [mul_le_mul_of_nonneg_left (hbb x) hβ.le]
    exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcx (sq_nonneg t)))
  have hlo (t : ℝ) (x : Vec k) :
      V (s, x) + t * p x ≤ V ((s, x) + t • ((1 : ℝ), b x)) := by
    have hl := (smoothStep_taylor hV (s, x) (1, b x) t).1
    have ha := hV.alpha_pos
    have hn := smoothStep_sq_nonneg (b x)
    exact (le_add_of_nonneg_right (by positivity)).trans hl
  refine ⟨A, hA, ?_, ?_⟩
  · let M := Real.exp (5 * (C + L) + 25 * C - lineLog (expPot V) s)
    let g : ℝ → Vec k → ℝ := fun t x =>
      Real.exp (-V ((s, x) + t • ((1 : ℝ), b x)))
    have hi : Integrable (fun x => M * (g 5 x + g (-5) x)) :=
      ((smoothStep_shift_int hV s 5 hb hc).add
        (smoothStep_shift_int hV s (-5) hb hc)).const_mul M
    have hac : Continuous A := by unfold A; fun_prop
    have hfc := smoothStep_fiber_cont hV s
    refine hi.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_pos
      (mul_pos (Real.exp_pos _) (smoothStep_fiber_pos hV s x)),
      smoothStep_fiber_exp hV]
    have hm : 0 < M := Real.exp_pos _
    by_cases hpx : 0 ≤ p x
    · apply le_trans _ (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (show 0 ≤ g 5 x from (Real.exp_pos _).le)) hm.le)
      unfold M g A
      rw [abs_of_nonneg hpx, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith [hup (-5) x]
    · apply le_trans _ (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (show 0 ≤ g (-5) x from (Real.exp_pos _).le)) hm.le)
      unfold M g A
      rw [abs_of_neg (lt_of_not_ge hpx), ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith [hup 5 x]
  · intro h hh x
    have hc' : C * h ^ 2 ≤ |h| * C := by
      have he : h ^ 2 ≤ |h| := by
        nlinarith [sq_abs h, abs_nonneg h]
      nlinarith [mul_le_mul_of_nonneg_left he hC]
    have he : |V ((s, x) + h • ((1 : ℝ), b x)) - V (s, x)| ≤
        |h| * |p x| + |h| * C := by
      have hl := hlo h x
      have hu := hup h x
      have hp' := abs_le.mp
        (show |h * p x| ≤ |h| * |p x| by rw [abs_mul])
      apply abs_le.mpr
      constructor
      · linarith [mul_nonneg (abs_nonneg h) hC]
      · linarith
    unfold A
    linarith

private lemma smoothStep_exp_bound {u h a : ℝ}
    (ha : 0 ≤ a) (hh : |h| ≤ 1) (hu : |u| ≤ |h| * a) :
    ((Real.exp u - 1) / h) ^ 2 * Real.exp (-u) ≤ Real.exp (5 * a) := by
  have hua : |u| ≤ a := hu.trans (by nlinarith)
  have hpa : Real.exp u ≤ Real.exp a :=
    Real.exp_le_exp.mpr ((le_abs_self u).trans hua)
  have hna : Real.exp (-u) ≤ Real.exp a :=
    Real.exp_le_exp.mpr ((neg_le_abs u).trans hua)
  have hea : 1 ≤ Real.exp a := by
    simpa using Real.exp_le_exp.mpr ha
  have he : |Real.exp u - 1| ≤ |u| * Real.exp a := by
    have he1 := Real.add_one_le_exp u
    have he2 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u))
      (Real.exp_pos u).le
    have he3 : Real.exp (-u) * Real.exp u = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    apply abs_le.mpr
    constructor
    · have h1 := mul_le_mul_of_nonneg_left hea (abs_nonneg u)
      linarith [neg_le_abs u]
    · have h1 := mul_le_mul_of_nonneg_right (le_abs_self u) (Real.exp_pos u).le
      have h2 := mul_le_mul_of_nonneg_left hpa (abs_nonneg u)
      linarith
  have hq : |(Real.exp u - 1) / h| ≤ Real.exp a * Real.exp a := by
    by_cases hz : h = 0
    · subst h
      simp [mul_nonneg (Real.exp_pos a).le (Real.exp_pos a).le]
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hz)]
    have h1 : a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
    calc
      _ ≤ |u| * Real.exp a := he
      _ ≤ (|h| * a) * Real.exp a :=
        mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
      _ ≤ (|h| * Real.exp a) * Real.exp a :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (Real.exp_pos _).le
      _ = _ := by ring
  have hsq : ((Real.exp u - 1) / h) ^ 2 ≤ (Real.exp a * Real.exp a) ^ 2 := by
    apply sq_le_sq.mpr
    rw [abs_of_pos (mul_pos (Real.exp_pos a) (Real.exp_pos a))]
    exact hq
  calc
    _ ≤ (Real.exp a * Real.exp a) ^ 2 * Real.exp a :=
      mul_le_mul hsq hna (Real.exp_pos _).le (sq_nonneg _)
    _ = Real.exp (5 * a) := by
      rw [show 5 * a = (a + a) + (a + a) + a by ring]
      simp only [Real.exp_add, pow_two]

private lemma smoothStep_dct {f D : Vec k → ℝ} {u : ℝ → Vec k → ℝ}
    (hf : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hu : ∀ h, Measurable (u h)) (hz : ∀ x, u 0 x = 0)
    (hd : ∀ x, HasDerivAt (fun h => u h x) (D x) 0)
    {A : Vec k → ℝ} (hA : ∀ x, 0 ≤ A x)
    (hi : Integrable (fun x => Real.exp (5 * A x) * f x))
    (hb : ∀ᶠ h : ℝ in 𝓝 0, ∀ x, |u h x| ≤ |h| * A x)
    {ε : ℝ} (hε : 0 < ε) (herr : (∫ x, D x ^ 2 * f x) ≤ ε) :
    ∀ᶠ h : ℝ in 𝓝 0,
      Integrable (fun x => (Real.exp (u h x) - 1) ^ 2 * Real.exp (-u h x) * f x) ∧
      (∫ x, (Real.exp (u h x) - 1) ^ 2 * Real.exp (-u h x) * f x) ≤
        h ^ 2 * (2 * ε) := by
  let F : ℝ → Vec k → ℝ := fun h x =>
    ((Real.exp (u h x) - 1) / h) ^ 2 * Real.exp (-u h x) * f x
  let B : Vec k → ℝ := fun x => Real.exp (5 * A x) * f x
  have hm (h : ℝ) : AEStronglyMeasurable (F h) volume := by
    have hmh := hu h
    unfold F
    fun_prop
  have ev1 : ∀ᶠ h : ℝ in 𝓝 0, |h| ≤ 1 := by
    filter_upwards [Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 by norm_num)] with h hh
    exact abs_le.mpr ⟨hh.1.le, hh.2.le⟩
  have hdom : ∀ᶠ h : ℝ in 𝓝 0, ∀ᵐ x, ‖F h x‖ ≤ B x := by
    filter_upwards [ev1, hb] with h hh hbh
    refine ae_of_all _ fun x => ?_
    dsimp only [F, B]
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (hn x))]
    exact mul_le_mul_of_nonneg_right (smoothStep_exp_bound (hA x) hh (hbh x)) (hn x)
  have hlim (x : Vec k) :
      Tendsto (fun h => F h x) (𝓝[≠] (0 : ℝ)) (𝓝 (D x ^ 2 * f x)) := by
    have he : HasDerivAt (fun h => Real.exp (u h x)) (D x) 0 := by
      simpa only [hz x, Real.exp_zero, one_mul] using (hd x).exp
    have hs : Tendsto (fun h => (Real.exp (u h x) - 1) / h)
        (𝓝[≠] (0 : ℝ)) (𝓝 (D x)) := by
      have e : (fun h : ℝ => (Real.exp (u h x) - 1) / h) =
          _root_.slope (fun h : ℝ => Real.exp (u h x)) (0 : ℝ) := by
        funext h
        rw [slope_def_field, hz, Real.exp_zero, sub_zero]
      rw [e]
      exact hasDerivAt_iff_tendsto_slope.mp he
    have ht : Tendsto (fun h => Real.exp (-u h x))
        (𝓝[≠] (0 : ℝ)) (𝓝 1) := by
      have hc0 : ContinuousAt (fun h : ℝ => Real.exp (-u h x)) (0 : ℝ) :=
        Real.continuous_exp.continuousAt.comp (hd x).continuousAt.neg
      have hc := hc0.tendsto.mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      simpa only [hz, neg_zero, Real.exp_zero] using hc
    have ht' := ((hs.pow 2).mul ht).mul
      (tendsto_const_nhds (x := f x))
    simpa only [F, mul_one] using ht'
  have ht : Tendsto (fun h => ∫ x, F h x) (𝓝[≠] (0 : ℝ))
      (𝓝 (∫ x, D x ^ 2 * f x)) :=
    tendsto_integral_filter_of_dominated_convergence B
      (Eventually.of_forall hm) (hdom.filter_mono nhdsWithin_le_nhds)
      hi (ae_of_all _ hlim)
  have hev : ∀ᶠ h : ℝ in 𝓝[≠] 0, (∫ x, F h x) < 2 * ε :=
    ht.eventually (Iio_mem_nhds (by linarith))
  filter_upwards [hdom, eventually_nhdsWithin_iff.mp hev] with h hdh heh
  by_cases hh : h = 0
  · subst h
    simp [hz]
  have hif : Integrable (F h) := hi.mono' (hm h) hdh
  have heq :
      (fun x => (Real.exp (u h x) - 1) ^ 2 * Real.exp (-u h x) * f x) =
        fun x => h ^ 2 * F h x := by
    funext x
    unfold F
    field_simp
  rw [heq]
  refine ⟨hif.const_mul _, ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (heh hh).le (sq_nonneg _)

private lemma smoothStep_direction {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (hV : SmoothPotential V α β) (s : ℝ) (q : Vec k → ℝ) (x : Vec k) :
    fderiv ℝ V (s, x) (1, fun i => -pder i q x) =
      deriv (fun t => V (t, x)) s -
        ∑ i, pder i (fun w => V (s, w)) x * pder i q x := by
  let L := fderiv ℝ V (s, x)
  let U : Vec k → ℝ := fun w => V (s, w)
  let v : Vec k := fun i => -pder i q x
  have hd := (hV.smooth.differentiable (by simp) (s, x)).hasFDerivAt
  have h1 : L (1, 0) = deriv (fun t => V (t, x)) s := by
    have h := hd.comp s (hasFDerivAt_prodMk_left (𝕜 := ℝ) s x)
    have e := congrArg (fun A : ℝ →L[ℝ] ℝ => A 1) h.fderiv
    exact e.symm
  have h2 : L (0, v) = fderiv ℝ U x v := by
    have h := hd.comp x (hasFDerivAt_prodMk_right (𝕜 := ℝ) s x)
    have e := congrArg (fun A : Vec k →L[ℝ] ℝ => A v) h.fderiv
    exact e.symm
  have hv : v = ∑ i, v i • (Pi.single i 1 : Vec k) := by
    calc
      v = ∑ i, (Pi.single i (v i) : Vec k) := (Finset.univ_sum_single v).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← Pi.single_smul', smul_eq_mul, mul_one]
  have h3 : fderiv ℝ U x v =
      -(∑ i, pder i U x * pder i q x) := by
    conv_lhs => rw [hv, map_sum]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul, smul_eq_mul]
    change -pder i q x * pder i U x = _
    ring
  change L (1, v) = _
  rw [show ((1 : ℝ), v) = (1, (0 : Vec k)) + (0, v) by simp,
    map_add, h1, h2, h3]
  rfl

private lemma smoothStep_trace {q : Vec k → ℝ}
    (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) (x : Vec k) :
    (LinearMap.toMatrix'
      (fderiv ℝ (fun x i => -pder i q x) x).toLinearMap).trace =
        -(∑ i, pder i (pder i q) x) := by
  let b : Vec k → Vec k := fun x i => -pder i q x
  have hb : DifferentiableAt ℝ b x :=
    (smoothStep_velocity_regular hq hc).1.differentiable one_ne_zero x
  change (LinearMap.toMatrix' (fderiv ℝ b x).toLinearMap).trace = _
  rw [Matrix.trace, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := fderiv_apply hb i
  have he : (fun y => b y i) = fun y => -pder i q y := rfl
  rw [he, fderiv_fun_neg] at h
  have h' := congrArg (fun A : Vec k →L[ℝ] ℝ => A (Pi.single i 1)) h
  change fderiv ℝ b x (Pi.single i 1) i = -pder i (pder i q) x
  exact h'.symm

private lemma smoothStep_error {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (hV : SmoothPotential V α β) (s : ℝ) {q : Vec k → ℝ}
    (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q)
    {ε : ℝ} (hε : 0 < ε)
    (herr : (∫ y, (generator (fun w => V (s, w)) q y - forcing V s y) ^ 2 *
      lineFiber (expPot V) s y) ≤ ε) :
    let b : Vec k → Vec k := fun x i => -pder i q x
    let m := ∫ x, deriv (fun t => V (t, x)) s * lineFiber (expPot V) s x
    let J := fun (h : ℝ) (x : Vec k) =>
      (ContinuousLinearMap.id ℝ (Vec k) + h • fderiv ℝ b x).det
    let u := fun (h : ℝ) (x : Vec k) =>
      Real.log (J h x) - (V ((s, x) + h • ((1 : ℝ), b x)) - V (s, x)) + h * m
    ∀ᶠ h : ℝ in 𝓝 0, (∀ x, 0 < J h x) ∧ Measurable (u h) ∧
      Integrable (fun x => (Real.exp (u h x) - 1) ^ 2 *
        Real.exp (-u h x) * lineFiber (expPot V) s x) ∧
      (∫ x, (Real.exp (u h x) - 1) ^ 2 *
        Real.exp (-u h x) * lineFiber (expPot V) s x) ≤ h ^ 2 * (2 * ε) := by
  intro b m J u
  obtain ⟨hb, hbc⟩ := smoothStep_velocity_regular hq hc
  have hb' : ContDiff ℝ 1 b := hb
  have hbc' : HasCompactSupport b := hbc
  obtain ⟨K, hK, hJ⟩ := smoothStep_det_bound hb' hbc'
  obtain ⟨A, hA, hi, hbound⟩ := smoothStep_majorant hV s hb'.continuous hbc'
    (K + |m|) (add_nonneg hK (abs_nonneg _))
  have hJ0 (x : Vec k) : J 0 x = 1 := by
    simp only [J, zero_smul, add_zero, smoothStep_det_zero]
  have hu0 (x : Vec k) : u 0 x = 0 := by
    simp [u, hJ0]
  have hum (h : ℝ) : Measurable (u h) := by
    have hd := hb'.continuous_fderiv one_ne_zero
    have hd2 : Continuous (fun x => h • fderiv ℝ b x) := hd.const_smul h
    have hcont : Continuous (J h) :=
      ContinuousLinearMap.continuous_det.comp (continuous_const.add hd2)
    have hv := hV.smooth.continuous
    have hbc'' := hb'.continuous
    have hm := hcont.measurable.log
    unfold u
    fun_prop
  have hder (x : Vec k) :
      HasDerivAt (fun h => u h x)
        (generator (fun w => V (s, w)) q x - forcing V s x) 0 := by
    have hj : HasDerivAt (fun h => J h x)
        (LinearMap.toMatrix' (fderiv ℝ b x).toLinearMap).trace 0 :=
      smoothStep_det_deriv _
    have hl := hj.log (by rw [hJ0]; norm_num)
    have hv := smoothStep_line_deriv (hV.smooth.differentiable (by simp))
      (s, x) ((1 : ℝ), b x)
    have hh := (hl.sub (hv.sub_const (V (s, x)))).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const m)
    apply hh.congr_deriv
    have htr : (LinearMap.toMatrix' (fderiv ℝ b x).toLinearMap).trace =
        -(∑ i, pder i (pder i q) x) := smoothStep_trace hq hc x
    have hdir : fderiv ℝ V (s, x) (1, b x) =
        deriv (fun t => V (t, x)) s -
          ∑ i, pder i (fun w => V (s, w)) x * pder i q x :=
      smoothStep_direction hV s q x
    rw [hJ0, htr, hdir]
    unfold generator forcing
    dsimp only [m]
    ring
  have hev : ∀ᶠ h : ℝ in 𝓝 0, ∀ x, |u h x| ≤ |h| * A x := by
    filter_upwards [hJ, Ioo_mem_nhds (show (-1 : ℝ) < 0 by norm_num)
      (show (0 : ℝ) < 1 by norm_num)] with h hj hh
    intro x
    have hh' : |h| ≤ 1 := abs_le.mpr ⟨hh.1.le, hh.2.le⟩
    have he := hbound h hh' x
    have hlog : |Real.log (J h x)| ≤ |h| * K := (hj x).2
    let v := V ((s, x) + h • ((1 : ℝ), b x)) - V (s, x)
    have hs : |Real.log (J h x) - v| ≤ |Real.log (J h x)| + |v| := by
      simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (Real.log (J h x)) (-v)
    change |Real.log (J h x) - v + h * m| ≤ _
    have hm : |h * m| = |h| * |m| := abs_mul _ _
    have he' : |v| + |h| * (K + |m|) ≤ |h| * A x := he
    linarith [abs_add_le (Real.log (J h x) - v) (h * m)]
  have hres := smoothStep_dct (smoothStep_fiber_cont hV s).measurable
    (fun x => (smoothStep_fiber_pos hV s x).le) hum hu0 hder hA hi hev hε herr
  filter_upwards [hJ, hres] with h hj hr
  exact ⟨fun x => (hj x).1, hum h, hr⟩

private lemma smoothStep_change (T : Vec k ≃ₜ Vec k)
    (D : Vec k → Vec k →L[ℝ] Vec k)
    (hd : ∀ x, HasFDerivAt T (D x) x) (hp : ∀ x, 0 < (D x).det)
    (p : Vec k → ℝ) :
    (Integrable p ↔ Integrable (fun x => (D x).det * p (T x))) ∧
      (∫ y, p y) = ∫ x, (D x).det * p (T x) := by
  have hdu : ∀ x ∈ (univ : Set (Vec k)), HasFDerivWithinAt T (D x) univ x :=
    fun x _ => (hd x).hasFDerivWithinAt
  have he : T '' (univ : Set (Vec k)) = univ := by
    rw [image_univ, T.surjective.range_eq]
  have ha : (fun x => |(D x).det| • p (T x)) =
      fun x => (D x).det * p (T x) := by
    funext x
    rw [abs_of_pos (hp x), smul_eq_mul]
  constructor
  · have h := integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume MeasurableSet.univ hdu T.injective.injOn p
    rw [he, integrableOn_univ, ha, integrableOn_univ] at h
    exact h
  · have h := integral_image_eq_integral_abs_det_fderiv_smul
      volume MeasurableSet.univ hdu T.injective.injOn p
    rw [he, setIntegral_univ, ha, setIntegral_univ] at h
    exact h

private lemma smoothStep_inverse_law (T : Vec k ≃ₜ Vec k)
    (D : Vec k → Vec k →L[ℝ] Vec k)
    (hd : ∀ x, HasFDerivAt T (D x) x) (hp : ∀ x, 0 < (D x).det)
    {f g : Vec k → ℝ} (he : ∀ x, (D x).det * g (T x) = f x) :
    (densityLaw g).map T.symm = densityLaw f := by
  ext S hS
  unfold densityLaw
  rw [Measure.map_apply T.symm.continuous.measurable hS,
    withDensity_apply _ (hS.preimage T.symm.continuous.measurable),
    withDensity_apply _ hS, ← T.image_eq_preimage_symm]
  have hds : ∀ x ∈ S, HasFDerivWithinAt T (D x) S x :=
    fun x _ => (hd x).hasFDerivWithinAt
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hS hds T.injective.injOn]
  apply lintegral_congr
  intro x
  rw [abs_of_pos (hp x), ← ENNReal.ofReal_mul (hp x).le, he]

private lemma smoothStep_chi {ρ g : Vec k → ℝ} {a : ℝ}
    (hg : (∫ x, g x) = 1) (hr : (∫ x, ρ x * g x) = 1)
    (hi : Integrable (fun x => (ρ x - a) ^ 2 * g x)) :
    Integrable (fun x => ρ x ^ 2 * g x) ∧
      (∫ x, (ρ x - 1) ^ 2 * g x) ≤ ∫ x, (ρ x - a) ^ 2 * g x := by
  have hgi : Integrable g := Integrable.of_integral_ne_zero (by rw [hg]; norm_num)
  have hri : Integrable (fun x => ρ x * g x) :=
    Integrable.of_integral_ne_zero (by rw [hr]; norm_num)
  have aux (t : ℝ) :
      Integrable (fun x => (ρ x - t) ^ 2 * g x) ∧
        (∫ x, (ρ x - t) ^ 2 * g x) =
          (∫ x, (ρ x - a) ^ 2 * g x) + 2 * (a - t) + (t ^ 2 - a ^ 2) := by
    have e : (fun x => (ρ x - t) ^ 2 * g x) =
        fun x => (ρ x - a) ^ 2 * g x + (2 * (a - t)) * (ρ x * g x) +
          (t ^ 2 - a ^ 2) * g x := by
      funext x
      ring
    have hi1 := hri.const_mul (2 * (a - t))
    have hi2 := hgi.const_mul (t ^ 2 - a ^ 2)
    rw [e]
    have hi3 : Integrable (fun x => (ρ x - a) ^ 2 * g x +
        (2 * (a - t)) * (ρ x * g x)) := hi.add hi1
    refine ⟨hi3.add hi2, ?_⟩
    rw [integral_add hi3 hi2, integral_add hi hi1,
      integral_const_mul, integral_const_mul, hr, hg]
    ring
  constructor
  · simpa using (aux 0).1
  · rw [(aux 1).2]
    nlinarith [sq_nonneg (a - 1)]

private lemma smoothStep_ratio {a u J g f : ℝ}
    (he : J * (a * Real.exp (-u) * g) = f) :
    J * ((a * Real.exp (-u) - a) ^ 2 * g) =
      a * ((Real.exp u - 1) ^ 2 * Real.exp (-u) * f) := by
  rw [← he, Real.exp_neg]
  have hn := (Real.exp_pos u).ne'
  field_simp
  <;> ring

private lemma smoothStep_plan {α : ℝ} (ha : 0 < α)
    (T : Vec k ≃ₜ Vec k) (D : Vec k → Vec k →L[ℝ] Vec k)
    (hd : ∀ x, HasFDerivAt T (D x) x) (hp : ∀ x, 0 < (D x).det)
    (U : Vec k → ℝ) (hU : Continuous U)
    (hconv : ∀ x y, U ((1 / 2 : ℝ) • (x + y)) ≤
      (U x + U y) / 2 - α * sqNorm (x - y) / 8)
    (hm : (∫ x, Real.exp (-U x)) = 1)
    (f : Vec k → ℝ) (hf : (∫ x, f x) = 1)
    (u : Vec k → ℝ) (hu : Measurable u)
    (a B : ℝ) (ha0 : 0 < a) (ha2 : a ≤ 2) (hB : 0 ≤ B)
    (he : ∀ x, (D x).det *
      (a * Real.exp (-u x) * Real.exp (-U (T x))) = f x)
    (hi : Integrable (fun x => (Real.exp (u x) - 1) ^ 2 * Real.exp (-u x) * f x))
    (hb : (∫ x, (Real.exp (u x) - 1) ^ 2 * Real.exp (-u x) * f x) ≤ B) :
    ∃ π : Measure (Vec k × Vec k),
      Coupling π (densityLaw f) (densityLaw fun y => Real.exp (-U y)) ∧
      Integrable (fun z => sqNorm (T z.1 - z.2)) π ∧
      (∫ z, sqNorm (T z.1 - z.2) ∂π) ≤ 4 / α * (2 * B) := by
  let g : Vec k → ℝ := fun y => Real.exp (-U y)
  let ρ : Vec k → ℝ := fun y => a * Real.exp (-u (T.symm y))
  have hr : Measurable ρ :=
    measurable_const.mul (hu.comp T.symm.continuous.measurable).neg.exp
  have hr0 (y : Vec k) : 0 ≤ ρ y :=
    mul_nonneg ha0.le (Real.exp_pos _).le
  have hρ (x : Vec k) : ρ (T x) = a * Real.exp (-u x) := by
    simp [ρ]
  have hident (x : Vec k) : (D x).det * (ρ (T x) * g (T x)) = f x := by
    rw [hρ]
    exact he x
  have hmρ : (∫ y, ρ y * g y) = 1 := by
    rw [(smoothStep_change T D hd hp (fun y => ρ y * g y)).2]
    simp_rw [hident]
    exact hf
  have hchi : (fun x => (D x).det * ((ρ (T x) - a) ^ 2 * g (T x))) =
      fun x => a * ((Real.exp (u x) - 1) ^ 2 * Real.exp (-u x) * f x) := by
    funext x
    rw [hρ]
    exact smoothStep_ratio (he x)
  have hc := smoothStep_change T D hd hp (fun y => (ρ y - a) ^ 2 * g y)
  have hci : Integrable (fun y => (ρ y - a) ^ 2 * g y) := by
    apply hc.1.mpr
    rw [hchi]
    exact hi.const_mul a
  have hcb : (∫ y, (ρ y - a) ^ 2 * g y) ≤ 2 * B := by
    rw [hc.2, hchi, integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hb ha0.le).trans
      (mul_le_mul_of_nonneg_right ha2 hB)
  obtain ⟨hr2, hc1⟩ := smoothStep_chi (g := g) hm hmρ hci
  obtain ⟨π, hπ, hπi, hπc⟩ :=
    transport_le_chiSq (V := U) (ρ := ρ) ha hU hconv hm hr hr0 hmρ hr2
  have hlaw : (densityLaw (fun y => ρ y * g y)).map T.symm = densityLaw f :=
    smoothStep_inverse_law T D hd hp hident
  let S : Vec k × Vec k → Vec k × Vec k := fun z => (T.symm z.1, z.2)
  have hS : Measurable S :=
    (T.symm.continuous.measurable.comp measurable_fst).prodMk measurable_snd
  have hcost : Continuous (fun z : Vec k × Vec k => sqNorm (T z.1 - z.2)) :=
    smoothStep_sq_continuous.comp ((T.continuous.comp continuous_fst).sub continuous_snd)
  have hcomp : (fun z : Vec k × Vec k => sqNorm (T z.1 - z.2)) ∘ S =
      fun z => sqNorm (z.1 - z.2) := by
    funext z
    simp [S]
  refine ⟨π.map S, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hS]
    change π.map (T.symm ∘ Prod.fst) = _
    rw [← Measure.map_map T.symm.continuous.measurable measurable_fst, hπ.fst]
    exact hlaw
  · rw [Measure.map_map measurable_snd hS]
    exact hπ.snd
  · rw [integrable_map_measure hcost.aestronglyMeasurable hS.aemeasurable, hcomp]
    exact hπi
  · rw [integral_map hS.aemeasurable hcost.aestronglyMeasurable]
    simp only [S, Homeomorph.apply_symm_apply]
    exact hπc.trans (mul_le_mul_of_nonneg_left (hc1.trans hcb) (by positivity))

private lemma smoothStep_transport_aux {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (hV : SmoothPotential V α β) (s : ℝ) {q : Vec k → ℝ}
    (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q)
    {ε : ℝ} (hε : 0 < ε)
    (herr : (∫ y, (generator (fun w => V (s, w)) q y - forcing V s y) ^ 2 *
      lineFiber (expPot V) s y) ≤ ε) :
    ∀ᶠ h : ℝ in 𝓝 0, ∃ π : Measure (Vec k × Vec k),
      Coupling π (densityLaw (lineFiber (expPot V) s))
        (densityLaw (lineFiber (expPot V) (s + h))) ∧
      Integrable (fun z =>
        sqNorm (z.1 + h • (fun i => -pder i q z.1) - z.2)) π ∧
      (∫ z, sqNorm (z.1 + h • (fun i => -pder i q z.1) - z.2) ∂π) ≤
        4 / α * (2 * (h ^ 2 * (2 * ε))) := by
  let b : Vec k → Vec k := fun x i => -pder i q x
  let m := ∫ x, deriv (fun t => V (t, x)) s * lineFiber (expPot V) s x
  let J := fun (h : ℝ) (x : Vec k) =>
    (ContinuousLinearMap.id ℝ (Vec k) + h • fderiv ℝ b x).det
  let u := fun (h : ℝ) (x : Vec k) =>
    Real.log (J h x) - (V ((s, x) + h • ((1 : ℝ), b x)) - V (s, x)) + h * m
  let a : ℝ → ℝ := fun h =>
    Real.exp (lineLog (expPot V) (s + h) - lineLog (expPot V) s + h * m)
  have hl := (lineLog_smooth hV).1.continuous
  have hac : Continuous a := by unfold a; fun_prop
  have ha : ∀ᶠ h : ℝ in 𝓝 0, a h < 2 :=
    (hac.tendsto 0).eventually (Iio_mem_nhds (by norm_num [a]))
  obtain ⟨hb, hbc⟩ := smoothStep_velocity_regular hq hc
  have ht := smoothStep_homeomorph hb hbc
  have he := smoothStep_error hV s hq hc hε herr
  filter_upwards [ha, ht, he] with h hah hth heh
  obtain ⟨T, hT, hd⟩ := hth
  obtain ⟨hp, hum, hi, hB⟩ := heh
  let U : Vec k → ℝ := fun y => V (s + h, y) + lineLog (expPot V) (s + h)
  let D : Vec k → Vec k →L[ℝ] Vec k :=
    fun x => ContinuousLinearMap.id ℝ (Vec k) + h • fderiv ℝ b x
  have huc : Continuous U := by
    have hv := hV.smooth.continuous
    unfold U
    fun_prop
  have hconv (x y : Vec k) :
      U ((1 / 2 : ℝ) • (x + y)) ≤
        (U x + U y) / 2 - α * sqNorm (x - y) / 8 := by
    unfold U
    linarith [smoothStep_midpoint hV (s + h) x y]
  have hg : (fun y => Real.exp (-U y)) = lineFiber (expPot V) (s + h) := by
    funext y
    exact (smoothStep_fiber_exp hV (s + h) y).symm
  have hm : (∫ y, Real.exp (-U y)) = 1 := by
    rw [hg]
    exact smoothStep_mass hV _
  have hrel (x : Vec k) :
      (D x).det * (a h * Real.exp (-u h x) * Real.exp (-U (T x))) =
        lineFiber (expPot V) s x := by
    have hj : 0 < J h x := hp x
    have ht' : (s, x) + h • ((1 : ℝ), b x) = (s + h, T x) := by
      rw [hT]
      simp [b, Prod.smul_mk, Prod.mk_add_mk]
    change J h x * (a h * Real.exp (-u h x) * Real.exp (-U (T x))) = _
    rw [smoothStep_fiber_exp hV]
    conv_lhs =>
      lhs
      rw [← Real.exp_log hj]
    dsimp only [a, u, U]
    rw [ht', ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    apply congrArg Real.exp
    ring
  obtain ⟨π, hπ, hπi, hπc⟩ :=
    smoothStep_plan hV.alpha_pos T D hd hp U huc hconv hm
      (lineFiber (expPot V) s) (smoothStep_mass hV s)
      (u h) hum (a h) (h ^ 2 * (2 * ε)) (Real.exp_pos _) hah.le
      (by positivity) hrel hi hB
  rw [hg] at hπ
  refine ⟨π, hπ, ?_, ?_⟩
  · simpa only [hT] using hπi
  · simpa only [hT] using hπc

private lemma smoothStep_center {Ω : Type*} [MeasurableSpace Ω]
    (π : Measure Ω) [IsProbabilityMeasure π]
    (X : Ω → Vec k) (m c : Vec k)
    (hi : ∀ i, Integrable (fun z => X z i) π)
    (hm : ∀ i, (∫ z, X z i ∂π) = m i)
    (hc : Integrable (fun z => sqNorm (X z - c)) π) :
    (∫ z, sqNorm (X z - m) ∂π) ≤ ∫ z, sqNorm (X z - c) ∂π := by
  let d : Fin k → Ω → ℝ := fun i z =>
    (2 * (m i - c i)) * (X z i - m i)
  have hdi (i : Fin k) : Integrable (d i) π :=
    ((hi i).sub' (integrable_const (m i))).const_mul _
  have hdz (i : Fin k) : (∫ z, d i z ∂π) = 0 := by
    unfold d
    rw [integral_const_mul, integral_sub (hi i) (integrable_const _), hm]
    simp
  have hsi : Integrable (fun z => ∑ i, d i z) π :=
    integrable_finsetSum _ fun i _ => hdi i
  have hsz : (∫ z, ∑ i, d i z ∂π) = 0 := by
    rw [integral_finsetSum _ (fun i _ => hdi i)]
    simp [hdz]
  have hle (z : Ω) :
      sqNorm (X z - m) ≤ sqNorm (X z - c) - ∑ i, d i z := by
    rw [le_sub_iff_add_le]
    simp only [sqNorm, Pi.sub_apply, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    dsimp only [d]
    nlinarith [sq_nonneg (m i - c i)]
  calc
    _ ≤ ∫ z, sqNorm (X z - c) - ∑ i, d i z ∂π :=
      integral_mono_of_nonneg (ae_of_all _ fun z => smoothStep_sq_nonneg _)
        (hc.sub' hsi) (ae_of_all _ hle)
    _ = _ := by rw [integral_sub hc hsi, hsz, sub_zero]

private lemma smoothStep_coordinate {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (hV : SmoothPotential V α β) (s : ℝ) (i : Fin k)
    {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω} {X : Ω → Vec k}
    (hX : Measurable X)
    (hlaw : π.map X = densityLaw (lineFiber (expPot V) s)) :
    Integrable (fun z => X z i) π ∧
      (∫ z, X z i ∂π) = mean (lineFiber (expPot V) s) i := by
  have hf := (smoothStep_fiber_cont hV s).measurable
  have hn := fun x => (smoothStep_fiber_pos hV s x).le
  let p : Vec k → ℝ := fun x => x i
  have hp : Continuous p := continuous_apply i
  have hi : Integrable p (π.map X) := by
    rw [hlaw, smoothStep_density_integrable hf hn]
    exact smoothStep_coord_int hV s i
  refine ⟨hi.comp_measurable hX, ?_⟩
  have he := integral_map hX.aemeasurable
    (hp.aestronglyMeasurable (μ := π.map X))
  rw [hlaw, smoothStep_density_integral hf hn] at he
  exact he.symm

private lemma smoothStep_energy {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (hV : SmoothPotential V α β) (s : ℝ)
    {b : Vec k → Vec k} (hb : Continuous b) (hc : HasCompactSupport b)
    (w : Vec k) {π : Measure (Vec k × Vec k)}
    (hlaw : π.map Prod.fst = densityLaw (lineFiber (expPot V) s)) :
    Integrable (fun z => sqNorm (b z.1 - w)) π ∧
      (∫ z, sqNorm (b z.1 - w) ∂π) =
        ∫ x, sqNorm (b x - w) * lineFiber (expPot V) s x := by
  let p : Vec k → ℝ := fun x => sqNorm (b x - w)
  have hp : Continuous p := smoothStep_sq_continuous.comp (hb.sub continuous_const)
  have hf := smoothStep_fiber_cont hV s
  have hn := fun x => (smoothStep_fiber_pos hV s x).le
  let c := sqNorm ((0 : Vec k) - w)
  have hcp : HasCompactSupport (fun x => (p x - c) * lineFiber (expPot V) s x) := by
    apply hc.mono
    intro x hx
    change b x ≠ 0
    intro he
    apply hx
    simp [p, c, he]
  have hi0 : Integrable (fun x => (p x - c) * lineFiber (expPot V) s x) :=
    ((hp.sub continuous_const).mul hf).integrable_of_hasCompactSupport hcp
  have hi1 := (smoothStep_fiber_int hV s).const_mul c
  have hi : Integrable p (π.map Prod.fst) := by
    rw [hlaw, smoothStep_density_integrable hf.measurable hn]
    have e : (fun x => p x * lineFiber (expPot V) s x) =
        (fun x => (p x - c) * lineFiber (expPot V) s x) +
          (fun x => c * lineFiber (expPot V) s x) := by
      funext x
      simp only [Pi.add_apply]
      ring
    rw [e]
    exact hi0.add hi1
  refine ⟨hi.comp_measurable measurable_fst, ?_⟩
  have he := integral_map (measurable_fst.aemeasurable (μ := π))
    (hp.aestronglyMeasurable (μ := π.map Prod.fst))
  rw [hlaw, smoothStep_density_integral hf.measurable hn] at he
  exact he.symm

private lemma smoothStep_cost {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (hV : SmoothPotential V α β) (s h : ℝ)
    {b : Vec k → Vec k} (hb : Continuous b) (hc : HasCompactSupport b)
    (w : Vec k) {π : Measure (Vec k × Vec k)}
    (hπ : Coupling π (densityLaw (lineFiber (expPot V) s))
      (densityLaw (lineFiber (expPot V) (s + h))))
    (hi : Integrable (fun z => sqNorm (z.1 + h • b z.1 - z.2)) π) :
    Integrable (fun z => sqNorm (z.1 - z.2)) π ∧
      (∫ z, sqNorm ((z.1 - mean (lineFiber (expPot V) s)) -
        (z.2 - mean (lineFiber (expPot V) (s + h)))) ∂π) ≤
        2 * (∫ z, sqNorm (z.1 + h • b z.1 - z.2) ∂π) +
        (2 * h ^ 2) * ∫ x, sqNorm (b x - w) * lineFiber (expPot V) s x := by
  haveI : IsProbabilityMeasure π := by
    haveI := smoothStep_probability hV s
    constructor
    have he := congrArg (fun μ : Measure (Vec k) => μ univ) hπ.fst
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,
      preimage_univ, measure_univ] using he
  let X : Vec k × Vec k → Vec k := fun z => z.1 - z.2
  let m := mean (lineFiber (expPot V) s) - mean (lineFiber (expPot V) (s + h))
  have hfst (i : Fin k) :=
    smoothStep_coordinate hV s i measurable_fst hπ.fst
  have hsnd (i : Fin k) :=
    smoothStep_coordinate hV (s + h) i measurable_snd hπ.snd
  have hXi (i : Fin k) : Integrable (fun z => X z i) π :=
    (hfst i).1.sub' (hsnd i).1
  have hXm (i : Fin k) : (∫ z, X z i ∂π) = m i := by
    change (∫ z, z.1 i - z.2 i ∂π) = _
    rw [integral_sub (hfst i).1 (hsnd i).1, (hfst i).2, (hsnd i).2]
    rfl
  have aux (v : Vec k) :
      Integrable (fun z => sqNorm (X z - (-h) • v)) π ∧
      (∫ z, sqNorm (X z - (-h) • v) ∂π) ≤
        2 * (∫ z, sqNorm (z.1 + h • b z.1 - z.2) ∂π) +
        (2 * h ^ 2) * ∫ x, sqNorm (b x - v) * lineFiber (expPot V) s x := by
    obtain ⟨hvi, hve⟩ := smoothStep_energy hV s hb hc v hπ.fst
    have hbound (z : Vec k × Vec k) :
        sqNorm (X z - (-h) • v) ≤
          2 * sqNorm (z.1 + h • b z.1 - z.2) +
            (2 * h ^ 2) * sqNorm (b z.1 - v) := by
      have e : X z - (-h) • v =
          (z.1 + h • b z.1 - z.2) - h • (b z.1 - v) := by
        unfold X
        rw [neg_smul, smul_sub]
        abel
      rw [e]
      have hs := smoothStep_sq_sub (z.1 + h • b z.1 - z.2) (h • (b z.1 - v))
      rw [smoothStep_sq_smul] at hs
      linarith
    have hbi : Integrable (fun z =>
        2 * sqNorm (z.1 + h • b z.1 - z.2) +
          (2 * h ^ 2) * sqNorm (b z.1 - v)) π :=
      (hi.const_mul 2).add (hvi.const_mul (2 * h ^ 2))
    have hXc : Continuous X := continuous_fst.sub continuous_snd
    have hci : Continuous (fun z => sqNorm (X z - (-h) • v)) :=
      smoothStep_sq_continuous.comp (hXc.sub continuous_const)
    have hsi : Integrable (fun z => sqNorm (X z - (-h) • v)) π := by
      refine hbi.mono' hci.aestronglyMeasurable (ae_of_all _ fun z => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (smoothStep_sq_nonneg _)]
      exact hbound z
    refine ⟨hsi, (integral_mono hsi hbi hbound).trans_eq ?_⟩
    rw [integral_add (hi.const_mul 2) (hvi.const_mul (2 * h ^ 2)),
      integral_const_mul, integral_const_mul, hve]
  constructor
  · simpa only [X, smul_zero, sub_zero] using (aux 0).1
  · have he : (fun z : Vec k × Vec k =>
        sqNorm ((z.1 - mean (lineFiber (expPot V) s)) -
          (z.2 - mean (lineFiber (expPot V) (s + h))))) =
        fun z => sqNorm (X z - m) := by
      funext z
      apply congrArg sqNorm
      unfold X m
      abel
    rw [he]
    exact (smoothStep_center π X m ((-h) • w) hXi hXm (aux w).1).trans (aux w).2

private lemma smoothStep_energy_sign (q : Vec k → ℝ) (f : Vec k → ℝ) :
    (∫ x, sqNorm ((fun i => -pder i q x) -
      (fun i => -(∫ y, pder i q y * f y))) * f x) =
    ∫ x, (∑ i, (pder i q x - ∫ y, pder i q y * f y) ^ 2) * f x := by
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  apply congrArg (fun r : ℝ => r * f x)
  unfold sqNorm
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.sub_apply]
  ring

private lemma smoothStep_constants {C R κ α δ ε h : ℝ}
    (hC : 0 < C) (hR : 0 ≤ R) (hκ : 0 ≤ κ) (ha : 0 < α)
    (hδ : 0 < δ) (he : (2 * C * R + 32 / α) * ε = δ ^ 2) :
    2 * (4 / α * (2 * (h ^ 2 * (2 * ε)))) +
      (2 * h ^ 2) * (C * R * (κ + ε)) ≤
        (|h| * (Real.sqrt (2 * C) * Real.sqrt (R * κ) + δ)) ^ 2 := by
  have h1 := Real.sq_sqrt (show 0 ≤ 2 * C by positivity)
  have h2 := Real.sq_sqrt (mul_nonneg hR hκ)
  have h3 : (Real.sqrt (2 * C) * Real.sqrt (R * κ)) ^ 2 = 2 * C * R * κ := by
    rw [mul_pow, h1, h2]
    ring
  have hx : 2 * C * R * κ + δ ^ 2 ≤
      (Real.sqrt (2 * C) * Real.sqrt (R * κ) + δ) ^ 2 := by
    have hn : 0 ≤ Real.sqrt (2 * C) * Real.sqrt (R * κ) * δ := by positivity
    nlinarith only [h3, hn]
  calc
    _ = h ^ 2 * (2 * C * R * κ + (2 * C * R + 32 / α) * ε) := by ring
    _ = h ^ 2 * (2 * C * R * κ + δ ^ 2) := by rw [he]
    _ ≤ h ^ 2 * (Real.sqrt (2 * C) * Real.sqrt (R * κ) + δ) ^ 2 :=
      mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    _ = _ := by rw [mul_pow, sq_abs]

/-- One short step: near `s` the centered sections are joined by a coupling of small cost. -/
theorem step_transport (hSZ : Inputs.SongZhang) : ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℕ) (V : ℝ × Vec k → ℝ) (α β : ℝ), SmoothPotential V α β →
    ∀ (s R δ : ℝ), 0 ≤ R → 0 < δ →
      (∀ v, quad (cov (lineFiber (expPot V) s)) v ≤ R * sqNorm v) →
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, |h| < h₀ →
        ∃ π : Measure (Vec k × Vec k),
          Coupling π (densityLaw (lineFiber (expPot V) s))
            (densityLaw (lineFiber (expPot V) (s + h))) ∧
          Integrable (fun z => sqNorm (z.1 - z.2)) π ∧
          (∫ z, sqNorm ((z.1 - mean (lineFiber (expPot V) s)) -
            (z.2 - mean (lineFiber (expPot V) (s + h)))) ∂π) ≤
            (|h| * (C * Real.sqrt (R * curvature V s) + δ)) ^ 2 := by
  obtain ⟨C, hC, hvel⟩ := approx_velocity hSZ
  refine ⟨Real.sqrt (2 * C), by positivity, ?_⟩
  intro k V α β hV s R δ hR hδ hcov
  have ha := hV.alpha_pos
  have hκ := (lineLog_smooth hV).2.1 s
  let ε := δ ^ 2 / (2 * C * R + 32 / α)
  have hden : 0 < 2 * C * R + 32 / α := by positivity
  have hε : 0 < ε := by unfold ε; positivity
  have he : (2 * C * R + 32 / α) * ε = δ ^ 2 :=
    mul_div_cancel₀ _ hden.ne'
  obtain ⟨q, hq, hc, herr, henergy⟩ :=
    hvel k V α β hV s R ε hR hε hcov
  obtain ⟨hb, hbc⟩ := smoothStep_velocity_regular hq hc
  obtain ⟨h₀, hh₀, hstep⟩ := Metric.eventually_nhds_iff.mp
    (smoothStep_transport_aux hV s hq hc hε herr)
  refine ⟨h₀, hh₀, ?_⟩
  intro h hh
  obtain ⟨π, hπ, hi, hcost⟩ := hstep (y := h) (by
    rw [Real.dist_eq, sub_zero]
    exact hh)
  let w : Vec k := fun i => -(∫ y, pder i q y * lineFiber (expPot V) s y)
  obtain ⟨hpi, hpc⟩ := smoothStep_cost hV s h hb.continuous hbc w hπ hi
  refine ⟨π, hπ, hpi, hpc.trans ?_⟩
  have hE : (∫ x, sqNorm ((fun i => -pder i q x) - w) *
      lineFiber (expPot V) s x) ≤ C * R * (curvature V s + ε) := by
    rw [show w = (fun i => -(∫ y, pder i q y * lineFiber (expPot V) s y)) from rfl,
      smoothStep_energy_sign]
    exact henergy
  exact (add_le_add
    (mul_le_mul_of_nonneg_left hcost (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hE (by positivity))).trans
      (smoothStep_constants hC hR hκ ha hδ he)

end CubeMarginal
