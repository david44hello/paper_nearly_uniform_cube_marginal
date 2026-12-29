-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Chord
public import CubeMarginal.Core.ChordSmoothDefs
public import CubeMarginal.Core.SmoothSpeed
public import CubeMarginal.Core.MatrixLogFirst
public import CubeMarginal.Core.MatrixLogContinuous
public import CubeMarginal.Core.MatrixLogSecond

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal Matrix

namespace CubeMarginal

variable {k : ℕ}

private def smoothPath_cov (V : ℝ × Vec k → ℝ) (t : ℝ) : Mat k :=
  cov (lineFiber (expPot V) t)

private lemma smoothPath_symm (f : Vec k → ℝ) : (cov f).IsSymm := by
  change (cov f)ᵀ = cov f
  ext i j
  simp only [Matrix.transpose_apply, cov, Matrix.of_apply]
  apply integral_congr_ae
  filter_upwards with x
  ring

private lemma smoothPath_frob_nonneg (A : Mat k) : 0 ≤ frobSq A := by
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

private lemma smoothPath_sq_nonneg (v : Vec k) : 0 ≤ sqNorm v := by
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

private lemma smoothPath_frob_sub_comm (A B : Mat k) :
    frobSq (A - B) = frobSq (B - A) := by
  unfold frobSq
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [Matrix.sub_apply]
  ring

private lemma smoothPath_quad_one (v : Vec k) : quad (1 : Mat k) v = sqNorm v := by
  simp [quad, sqNorm, Matrix.one_apply, mul_ite, ite_mul, pow_two]

private lemma smoothPath_quad_congr (H A : Mat k) (v : Vec k) :
    quad (H * A * Hᵀ) v = quad A (Hᵀ.mulVec v) := by
  have hq (M : Mat k) (x : Vec k) :
      quad M x = dotProduct x (M.mulVec x) := by
    simp only [quad, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hd (x : Vec k) :
      dotProduct v (H.mulVec x) = dotProduct (Hᵀ.mulVec v) x := by
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [hq, hq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hd]

private lemma smoothPath_mulVec_sq (H : Mat k) (x : Vec k) :
    sqNorm (H.mulVec x) ≤ frobSq H * sqNorm x := by
  unfold sqNorm frobSq
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => H i j) x

private lemma smoothPath_prod_bound (H : Mat k) (u : ℝ) (x : Vec k) :
    u ^ 2 + sqNorm (H.mulVec x) ≤
      (1 + frobSq H) * (u ^ 2 + sqNorm x) := by
  nlinarith [smoothPath_mulVec_sq H x, smoothPath_sq_nonneg x,
    mul_nonneg (smoothPath_frob_nonneg H) (sq_nonneg u)]

private lemma smoothPath_pullback {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (H G : Mat k) (hGH : G * H = 1) :
    SmoothPotential (fun z : ℝ × Vec k => V (z.1, H.mulVec z.2))
      (α / (1 + frobSq G)) (β * (1 + frobSq H)) := by
  let T : ℝ × Vec k → ℝ × Vec k := fun z => (z.1, H.mulVec z.2)
  have hlin (z w : ℝ × Vec k) (t : ℝ) :
      T (z + t • w) = T z + t • T w := by
    apply Prod.ext
    · rfl
    · change H.mulVec (z.2 + t • w.2) = H.mulVec z.2 + t • H.mulVec w.2
      rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  have hG : 0 < 1 + frobSq G := by linarith [smoothPath_frob_nonneg G]
  have hβ : 0 < β := lt_of_lt_of_le h.alpha_pos h.le
  refine ⟨div_pos h.alpha_pos hG, ?_, ?_, ?_, ?_⟩
  · calc
      α / (1 + frobSq G) ≤ α :=
        div_le_self h.alpha_pos.le (by linarith [smoothPath_frob_nonneg G])
      _ ≤ β := h.le
      _ ≤ β * (1 + frobSq H) := by
        nlinarith [mul_nonneg hβ.le (smoothPath_frob_nonneg H)]
  · let L : Vec k →L[ℝ] Vec k := (Matrix.toLin' H).toContinuousLinearMap
    have hT : ContDiff ℝ ∞ T := by
      change ContDiff ℝ ∞ (fun z : ℝ × Vec k => (z.1, L z.2))
      fun_prop
    exact h.smooth.comp hT
  · intro z w
    change _ ≤ iteratedDeriv 2 (fun t : ℝ => V (T (z + t • w))) 0
    simp_rw [hlin]
    refine le_trans ?_ (h.lower (T z) (T w))
    change α / (1 + frobSq G) * (w.1 ^ 2 + sqNorm w.2) ≤
      α * (w.1 ^ 2 + sqNorm (H.mulVec w.2))
    have hb := smoothPath_prod_bound G w.1 (H.mulVec w.2)
    rw [Matrix.mulVec_mulVec, hGH, Matrix.one_mulVec] at hb
    rw [div_mul_eq_mul_div, div_le_iff₀ hG]
    calc
      _ ≤ α * ((1 + frobSq G) * (w.1 ^ 2 + sqNorm (H.mulVec w.2))) :=
        mul_le_mul_of_nonneg_left hb h.alpha_pos.le
      _ = _ := by ring
  · intro z w
    change iteratedDeriv 2 (fun t : ℝ => V (T (z + t • w))) 0 ≤ _
    simp_rw [hlin]
    refine le_trans (h.upper (T z) (T w)) ?_
    change β * (w.1 ^ 2 + sqNorm (H.mulVec w.2)) ≤
      β * (1 + frobSq H) * (w.1 ^ 2 + sqNorm w.2)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (smoothPath_prod_bound H w.1 w.2) hβ.le

private lemma smoothPath_expect {ι : Type*} [Fintype ι]
    (f : Vec k → ℝ) (c : ι → ℝ) (z : ι → Vec k → ℝ)
    (hz : ∀ i, Integrable (fun x => z i x * f x)) :
    Integrable (fun x => (∑ i, c i * z i x) * f x) ∧
    (∫ x, (∑ i, c i * z i x) * f x) = ∑ i, c i * ∫ x, z i x * f x := by
  have hi (i : ι) : Integrable (fun x => c i * (z i x * f x)) :=
    (hz i).const_mul (c i)
  simp only [Finset.sum_mul, mul_assoc]
  constructor
  · exact integrable_finsetSum _ (fun i _ => hi i)
  · rw [integral_finsetSum _ (fun i _ => hi i)]
    simp_rw [integral_const_mul]

private lemma smoothPath_tilt {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (i : Fin k) (c : ℝ) :
    SmoothPotential (fun z => V z + c * z.2 i) α β := by
  have he (z w : ℝ × Vec k) :
      iteratedDeriv 2 (fun t : ℝ => V (z + t • w) + c * (z + t • w).2 i) 0 =
        iteratedDeriv 2 (fun t : ℝ => V (z + t • w)) 0 := by
    let f : ℝ → ℝ := fun t => V (z + t • w)
    have hf : Differentiable ℝ f :=
      (h.smooth.differentiable (by simp)).comp
        (show Differentiable ℝ (fun t : ℝ => z + t • w) by fun_prop)
    have hd :
        deriv (fun t : ℝ => f t + c * (z.2 i + t * w.2 i)) =
          fun t => deriv f t + c * w.2 i := by
      funext t
      have hg := (((hasDerivAt_id' t).mul_const (w.2 i)).const_add
        (z.2 i)).const_mul c
      have hsum := ((hf t).hasDerivAt.add hg).deriv
      simp only [one_mul] at hsum
      exact hsum
    change iteratedDeriv 2 (fun t : ℝ => f t + c * (z.2 i + t * w.2 i)) 0 =
      iteratedDeriv 2 f 0
    simp only [show (2 : ℕ) = Nat.succ (Nat.succ 0) by rfl,
      iteratedDeriv_succ, iteratedDeriv_zero, hd, deriv_add_const]
  refine ⟨h.alpha_pos, h.le, ?_, ?_, ?_⟩
  · exact h.smooth.add (by fun_prop)
  · intro z w
    rw [he]
    exact h.lower z w
  · intro z w
    rw [he]
    exact h.upper z w

private lemma smoothPath_fiber_continuous {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    Continuous (lineFiber (expPot V) s) := by
  have hv : Continuous (fun x : Vec k => V (s, x)) :=
    h.smooth.continuous.comp
      (show Continuous (fun x : Vec k => (s, x)) by fun_prop)
  exact (Real.continuous_exp.comp hv.neg).div_const (lineMass (expPot V) s)

private lemma smoothPath_section_integrable {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    Integrable (fun x : Vec k => expPot V (s, x)) := by
  by_contra hn
  exact ((lineLog_smooth h).2.2 s).ne' (integral_undef hn)

private lemma smoothPath_moments {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    (∀ i, Integrable (fun x : Vec k => x i * lineFiber (expPot V) s x)) ∧
    ∀ i j, Integrable (fun x : Vec k =>
      (x i - mean (lineFiber (expPot V) s) i) *
        (x j - mean (lineFiber (expPot V) s) j) * lineFiber (expPot V) s x) := by
  let f := lineFiber (expPot V) s
  have hm := (lineLog_smooth h).2.2 s
  have hp (x : Vec k) : 0 < f x := div_pos (Real.exp_pos _) hm
  have hc : Continuous f := smoothPath_fiber_continuous h s
  have h0 : Integrable f :=
    (smoothPath_section_integrable h s).div_const (lineMass (expPot V) s)
  have h2 (i : Fin k) : Integrable (fun x : Vec k => x i ^ 2 * f x) := by
    have ht (c : ℝ) : Integrable (fun x : Vec k => Real.exp (c * x i) * f x) := by
      let W : ℝ × Vec k → ℝ := fun z => V z + (-c) * z.2 i
      have hw : SmoothPotential W α β := smoothPath_tilt h i (-c)
      have hi : Integrable (fun x : Vec k => expPot W (s, x)) :=
        smoothPath_section_integrable hw s
      refine (hi.div_const (lineMass (expPot V) s)).congr ?_
      filter_upwards with x
      dsimp [W, f, lineFiber, expPot]
      rw [show -(V (s, x) + -c * x i) = c * x i + -V (s, x) by ring,
        Real.exp_add, mul_div_assoc]
    refine ((ht 2).add (ht (-2))).mono'
      (show AEStronglyMeasurable (fun x : Vec k => x i ^ 2 * f x) volume from
        (show Continuous (fun x : Vec k => x i ^ 2 * f x) by fun_prop).aestronglyMeasurable)
      ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp x).le)]
    change x i ^ 2 * f x ≤ Real.exp (2 * x i) * f x + Real.exp (-2 * x i) * f x
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (hp x).le
    rw [show (2 : ℝ) * x i = x i + x i by ring,
      show (-2 : ℝ) * x i = -x i + -x i by ring, Real.exp_add, Real.exp_add]
    rcases le_total 0 (x i) with hx | hx
    · have hu : x i ≤ Real.exp (x i) := by linarith [Real.add_one_le_exp (x i)]
      nlinarith [pow_le_pow_left₀ hx hu 2, sq_nonneg (Real.exp (-x i))]
    · have hu : -x i ≤ Real.exp (-x i) := by linarith [Real.add_one_le_exp (-x i)]
      nlinarith [pow_le_pow_left₀ (neg_nonneg.mpr hx) hu 2, sq_nonneg (Real.exp (x i))]
  have hs (i : Fin k) (a : ℝ) :
      Integrable (fun x : Vec k => (x i - a) ^ 2 * f x) := by
    refine (((h2 i).const_mul 2).add (h0.const_mul (2 * a ^ 2))).mono'
      (show AEStronglyMeasurable (fun x : Vec k => (x i - a) ^ 2 * f x) volume from
        (show Continuous (fun x : Vec k => (x i - a) ^ 2 * f x) by
          fun_prop).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hp x).le)]
    change (x i - a) ^ 2 * f x ≤ 2 * (x i ^ 2 * f x) + 2 * a ^ 2 * f x
    have hx : (x i - a) ^ 2 ≤ 2 * x i ^ 2 + 2 * a ^ 2 := by
      nlinarith [sq_nonneg (x i + a)]
    nlinarith [mul_le_mul_of_nonneg_right hx (hp x).le]
  constructor
  · intro i
    change Integrable (fun x : Vec k => x i * f x)
    refine ((h2 i).add h0).mono'
      (show AEStronglyMeasurable (fun x : Vec k => x i * f x) volume from
        (show Continuous (fun x : Vec k => x i * f x) by fun_prop).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp x)]
    change |x i| * f x ≤ x i ^ 2 * f x + f x
    have hx : |x i| ≤ x i ^ 2 + 1 := by
      nlinarith [sq_nonneg (|x i| - 1), sq_abs (x i)]
    nlinarith [mul_le_mul_of_nonneg_right hx (hp x).le]
  · intro i j
    let a := mean f i
    let b := mean f j
    change Integrable (fun x : Vec k => (x i - a) * (x j - b) * f x)
    refine ((hs i a).add (hs j b)).mono'
      (show AEStronglyMeasurable
        (fun x : Vec k => (x i - a) * (x j - b) * f x) volume from
        (show Continuous (fun x : Vec k => (x i - a) * (x j - b) * f x) by
          fun_prop).aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (hp x), abs_mul]
    change |x i - a| * |x j - b| * f x ≤
      (x i - a) ^ 2 * f x + (x j - b) ^ 2 * f x
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (hp x).le
    nlinarith [sq_nonneg (|x i - a| - |x j - b|), sq_abs (x i - a),
      sq_abs (x j - b), sq_nonneg (x i - a), sq_nonneg (x j - b)]

private lemma smoothPath_posDef {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) : (smoothPath_cov V s).PosDef := by
  let f := lineFiber (expPot V) s
  have hm := (lineLog_smooth h).2.2 s
  have hp (x : Vec k) : 0 < f x := div_pos (Real.exp_pos _) hm
  have hc : Continuous f := smoothPath_fiber_continuous h s
  have hsym : (cov f).IsHermitian := by
    change (cov f)ᴴ = cov f
    ext i j
    simpa [Matrix.conjTranspose_apply] using
      congrArg (fun M : Mat k => M i j) (show (cov f)ᵀ = cov f from smoothPath_symm f)
  have hquad (v : Vec k) (hv : v ≠ 0) :
      0 < dotProduct (star v) ((cov f).mulVec v) := by
    let φ : Vec k → ℝ := fun x => ∑ i, v i * (x i - mean f i)
    let z : Fin k × Fin k → Vec k → ℝ :=
      fun p x => (x p.1 - mean f p.1) * (x p.2 - mean f p.2)
    let c : Fin k × Fin k → ℝ := fun p => v p.1 * v p.2
    have he (x : Vec k) : φ x ^ 2 = ∑ p, c p * z p x := by
      dsimp [φ, c, z]
      rw [pow_two, Finset.sum_mul_sum, Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hi := smoothPath_expect f c z
      (fun p => (smoothPath_moments h s).2 p.1 p.2)
    have hfun : (fun x => φ x ^ 2 * f x) = fun x => (∑ p, c p * z p x) * f x := by
      funext x
      rw [he]
    rw [← hfun] at hi
    have hφ : Continuous φ := by
      dsimp [φ]
      fun_prop
    have hv' : ∃ i, v i ≠ 0 := by
      by_contra! hn
      exact hv (funext hn)
    obtain ⟨i, hi'⟩ := hv'
    have hφp : 0 < φ (v + mean f) := by
      simp only [φ, Pi.add_apply, add_sub_cancel_right, ← sq]
      exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi'⟩
    have hpos : 0 < ∫ x, φ x ^ 2 * f x := by
      apply (integral_pos_iff_support_of_nonneg
        (fun x => mul_nonneg (sq_nonneg _) (hp x).le) hi.1).2
      have ho : IsOpen (Function.support (fun x => φ x ^ 2 * f x)) :=
        isOpen_ne_fun ((hφ.pow 2).mul hc) continuous_const
      exact ho.measure_pos volume
        ⟨v + mean f, (mul_pos (sq_pos_of_pos hφp) (hp _)).ne'⟩
    rw [hi.2, Fintype.sum_prod_type] at hpos
    have hstar : star v = v := by ext j; simp
    rw [hstar]
    convert hpos using 1
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, cov, Matrix.of_apply, c, z]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  change (cov f).PosDef
  first
  | exact Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨hsym, hquad⟩
  | exact ⟨hsym, hquad⟩

open scoped MatrixOrder in
private lemma smoothPath_factor {A : Mat k} (hA : A.PosDef) :
    ∃ H G : Mat k, A = H * Hᵀ ∧ G * H = 1 ∧ H * G = 1 := by
  have hnn : 0 ≤ A := by
    first
    | exact Matrix.nonneg_iff_posSemidef.mpr hA.posSemidef
    | exact hA.posSemidef.nonneg
  let H := CFC.sqrt A
  have hn : 0 ≤ H := by
    first
    | exact CFC.sqrt_nonneg A
    | exact CFC.sqrt_nonneg
  have hself : Hᴴ = H := by
    first
    | exact (Matrix.nonneg_iff_posSemidef.mp hn).isHermitian
    | exact IsSelfAdjoint.of_nonneg hn
  have ht : Hᵀ = H := by
    have hc : Hᴴ = Hᵀ := by ext i j; simp
    exact hc.symm.trans hself
  have he : A = H * Hᵀ := by
    rw [ht]
    symm
    first
    | exact CFC.sqrt_mul_sqrt_self hnn
    | exact CFC.sqrt_mul_sqrt_self A hnn
    | rw [← pow_two]
      exact CFC.sq_sqrt A hnn
  have hu : IsUnit H.det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    apply hA.det_pos.ne'
    rw [he, Matrix.det_mul, hz, zero_mul]
  exact ⟨H, H⁻¹, he, Matrix.nonsing_inv_mul H hu, Matrix.mul_nonsing_inv H hu⟩

private lemma smoothPath_volume (H G : Mat k) (hGH : G * H = 1) (hHG : H * G = 1) :
    ∃ J : ℝ, ∀ F : Vec k → ℝ, (∫ x, F x) = J * ∫ y, F (H.mulVec y) := by
  let T : Vec k →L[ℝ] Vec k := (Matrix.toLin' H).toContinuousLinearMap
  have hinj : Function.Injective T := by
    intro x y hxy
    have he := congrArg G.mulVec (show H.mulVec x = H.mulVec y from hxy)
    simpa only [Matrix.mulVec_mulVec, hGH, Matrix.one_mulVec] using he
  have hsurj : Function.Surjective T := by
    intro x
    refine ⟨G.mulVec x, ?_⟩
    change H.mulVec (G.mulVec x) = x
    rw [Matrix.mulVec_mulVec, hHG, Matrix.one_mulVec]
  refine ⟨|T.det|, ?_⟩
  intro F
  have he := integral_image_eq_integral_abs_det_fderiv_smul
    (μ := volume) (f := ⇑T) (f' := fun _ => T)
    (s := (univ : Set (Vec k))) MeasurableSet.univ
    (fun x _ => T.hasFDerivAt.hasFDerivWithinAt) hinj.injOn F
  rw [Set.image_univ, hsurj.range_eq, setIntegral_univ, setIntegral_univ] at he
  simp only [smul_eq_mul, integral_const_mul] at he
  exact he

private lemma smoothPath_cov_change (f g : Vec k → ℝ) (H : Mat k)
    (he : ∀ φ : Vec k → ℝ, (∫ x, φ x * f x) = ∫ y, φ (H.mulVec y) * g y)
    (hm : ∀ i, Integrable (fun x : Vec k => x i * g x))
    (hc : ∀ i j, Integrable (fun x : Vec k =>
      (x i - mean g i) * (x j - mean g j) * g x)) :
    cov f = H * cov g * Hᵀ := by
  have hmean : mean f = H.mulVec (mean g) := by
    funext i
    change (∫ x, x i * f x) = ∑ j, H i j * ∫ y, y j * g y
    rw [he (fun x => x i)]
    exact (smoothPath_expect g (fun j => H i j) (fun j y => y j) hm).2
  ext i j
  let c : Fin k × Fin k → ℝ := fun p => H i p.1 * H j p.2
  let z : Fin k × Fin k → Vec k → ℝ :=
    fun p y => (y p.1 - mean g p.1) * (y p.2 - mean g p.2)
  have hcoord (a : Fin k) (y : Vec k) :
      H.mulVec y a - mean f a = ∑ b, H a b * (y b - mean g b) := by
    rw [hmean]
    simp only [Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
  have hexpand (y : Vec k) :
      (H.mulVec y i - mean f i) * (H.mulVec y j - mean f j) =
        ∑ p, c p * z p y := by
    rw [hcoord, hcoord, Finset.sum_mul_sum, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    dsimp [c, z]
    ring
  change (∫ x, (x i - mean f i) * (x j - mean f j) * f x) = _
  rw [he (fun x => (x i - mean f i) * (x j - mean f j))]
  simp_rw [hexpand]
  rw [(smoothPath_expect g c z (fun p => hc p.1 p.2)).2, Fintype.sum_prod_type]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, cov, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  dsimp [c, z]
  ring

private lemma smoothPath_normalize {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    ∃ (W : ℝ × Vec k → ℝ) (γ δ : ℝ) (H G : Mat k),
      SmoothPotential W γ δ ∧ curvature W = curvature V ∧
      smoothPath_cov W s = 1 ∧ G * H = 1 ∧
      ∀ t, smoothPath_cov V t = H * smoothPath_cov W t * Hᵀ := by
  obtain ⟨H, G, hA, hGH, hHG⟩ := smoothPath_factor (smoothPath_posDef h s)
  let W : ℝ × Vec k → ℝ := fun z => V (z.1, H.mulVec z.2)
  have hw : SmoothPotential W (α / (1 + frobSq G)) (β * (1 + frobSq H)) :=
    smoothPath_pullback h H G hGH
  obtain ⟨J, hJ⟩ := smoothPath_volume H G hGH hHG
  have hmass (t : ℝ) : lineMass (expPot V) t = J * lineMass (expPot W) t :=
    hJ (fun x => expPot V (t, x))
  have hJp : 0 < J := by
    have hv := (lineLog_smooth h).2.2 s
    rw [hmass] at hv
    exact pos_of_mul_pos_left hv ((lineLog_smooth hw).2.2 s).le
  have hlog : lineLog (expPot V) = fun t => Real.log J + lineLog (expPot W) t := by
    funext t
    unfold lineLog
    rw [hmass, Real.log_mul hJp.ne' ((lineLog_smooth hw).2.2 t).ne']
  have hder : deriv (lineLog (expPot V)) = deriv (lineLog (expPot W)) := by
    rw [hlog]
    funext t
    simp only [deriv_const_add]
  have hcurv : curvature W = curvature V := by
    funext t
    unfold curvature
    rw [hder]
  have hall (t : ℝ) : smoothPath_cov V t = H * smoothPath_cov W t * Hᵀ := by
    let f := lineFiber (expPot V) t
    let g := lineFiber (expPot W) t
    have hg (y : Vec k) : g y = J * f (H.mulVec y) := by
      change expPot V (t, H.mulVec y) / lineMass (expPot W) t =
        J * (expPot V (t, H.mulVec y) / lineMass (expPot V) t)
      rw [hmass]
      field_simp [hJp.ne', ((lineLog_smooth hw).2.2 t).ne']
    have he (φ : Vec k → ℝ) :
        (∫ x, φ x * f x) = ∫ y, φ (H.mulVec y) * g y := by
      rw [hJ (fun x => φ x * f x), ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with y
      rw [hg]
      ring
    exact smoothPath_cov_change f g H he (smoothPath_moments hw t).1
      (smoothPath_moments hw t).2
  have hone : smoothPath_cov W s = 1 := by
    have h1 : G * smoothPath_cov V s * Gᵀ = 1 := by
      rw [hA, ← mul_assoc, hGH, one_mul, ← Matrix.transpose_mul, hGH,
        Matrix.transpose_one]
    rw [hall s, ← mul_assoc, ← mul_assoc, hGH, one_mul, mul_assoc,
      ← Matrix.transpose_mul, hGH, Matrix.transpose_one, mul_one] at h1
    exact h1
  exact ⟨W, _, _, H, G, hw, hcurv, hone, hGH, hall⟩

private def smoothPath_speed (C : ℝ) : Prop :=
  ∀ (n : ℕ) (W : ℝ × Vec n → ℝ) (γ δ : ℝ), SmoothPotential W γ δ →
    ∀ s : ℝ, smoothPath_cov W s = 1 →
    ∀ H : Mat n, H.IsSymm →
      HasDerivAt (fun t => ∑ i, ∑ j, H i j * smoothPath_cov W t i j)
        (deriv (fun t => ∑ i, ∑ j, H i j * smoothPath_cov W t i j) s) s ∧
      |deriv (fun t => ∑ i, ∑ j, H i j * smoothPath_cov W t i j) s| ≤
        C * Real.sqrt (curvature W s) * Real.sqrt (H * H).trace

private lemma smoothPath_speed_exists (hSZ : Inputs.SongZhang) :
    ∃ C : ℝ, 0 < C ∧ smoothPath_speed C := by
  obtain ⟨C, hC, hspeed⟩ := centered_speed hSZ
  refine ⟨C, hC, ?_⟩
  intro n W γ δ hw s hs H hH
  have hr (v : Vec n) :
      quad (cov (lineFiber (expPot W) s)) v ≤ 1 * sqNorm v := by
    change quad (smoothPath_cov W s) v ≤ _
    rw [hs, smoothPath_quad_one, one_mul]
  have he := hspeed n W γ δ hw s 1 zero_le_one hr H hH
  unfold smoothPath_cov at hs
  simpa only [smoothPath_cov, hs, mul_one, one_mul] using he

private lemma smoothPath_trace_sq {D : Mat k} (hd : D.IsSymm) :
    (D * D).trace = frobSq D := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, frobSq]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  have he : D j i = D i j :=
    congrArg (fun M : Mat k => M i j) (show Dᵀ = D from hd)
  rw [he, pow_two]

private lemma smoothPath_entry {B : ℝ → Mat k} (s : ℝ)
    (hsym : ∀ t, (B t).IsSymm)
    (hd : ∀ H : Mat k, H.IsSymm →
      DifferentiableAt ℝ (fun t => ∑ i, ∑ j, H i j * B t i j) s)
    (i j : Fin k) : DifferentiableAt ℝ (fun t => B t i j) s := by
  let E : Mat k := Matrix.of fun a b =>
    if a = i then if b = j then 1 else 0 else 0
  have hE : (E + Eᵀ).IsSymm := by
    change (E + Eᵀ)ᵀ = E + Eᵀ
    rw [Matrix.transpose_add, Matrix.transpose_transpose, add_comm]
  have htest (M : Mat k) : (∑ a, ∑ b, E a b * M a b) = M i j := by
    simp [E, ite_mul, Finset.sum_ite_irrel]
  have ht (t : ℝ) : (∑ a, ∑ b, E b a * B t a b) = B t i j := by
    rw [Finset.sum_comm]
    have he (a b : Fin k) : B t b a = B t a b :=
      congrArg (fun M : Mat k => M a b) (show (B t)ᵀ = B t from hsym t)
    calc
      _ = ∑ a, ∑ b, E a b * B t a b := by
        apply Finset.sum_congr rfl
        intro a _
        apply Finset.sum_congr rfl
        intro b _
        rw [he a b]
      _ = _ := htest _
  have heq : (fun t => (∑ a, ∑ b, (E + Eᵀ) a b * B t a b) / 2) =
      fun t => B t i j := by
    funext t
    simp only [Matrix.add_apply, Matrix.transpose_apply, add_mul, Finset.sum_add_distrib]
    rw [htest, ht]
    ring
  rw [← heq]
  exact (hd _ hE).div_const 2

private lemma smoothPath_derivative {C : ℝ} (hC : 0 < C) (hspeed : smoothPath_speed C)
    {W : ℝ × Vec k → ℝ} {γ δ : ℝ} (hw : SmoothPotential W γ δ)
    (s : ℝ) (hs : smoothPath_cov W s = 1) :
    ∃ D : Mat k,
      (∀ i j, HasDerivAt (fun t => smoothPath_cov W t i j) (D i j) s) ∧
      Real.sqrt (D * D).trace ≤ C * Real.sqrt (curvature W s) := by
  let B := smoothPath_cov W
  have hsym (t : ℝ) : (B t).IsSymm := smoothPath_symm _
  have htest := hspeed k W γ δ hw s hs
  let D : Mat k := Matrix.of fun i j => deriv (fun t => B t i j) s
  have hd (i j : Fin k) : HasDerivAt (fun t => B t i j) (D i j) s :=
    (smoothPath_entry s hsym
      (fun H hH => (htest H hH).1.differentiableAt) i j).hasDerivAt
  have hD : D.IsSymm := by
    change Dᵀ = D
    ext i j
    change deriv (fun t => B t j i) s = deriv (fun t => B t i j) s
    have he : (fun t => B t j i) = fun t => B t i j := by
      funext t
      exact congrArg (fun M : Mat k => M i j) (show (B t)ᵀ = B t from hsym t)
    rw [he]
  have hsum : HasDerivAt (fun t => ∑ i, ∑ j, D i j * B t i j)
      (∑ i, ∑ j, D i j * D i j) s := by
    first | apply HasDerivAt.fun_sum | apply HasDerivAt.sum
    intro i _
    first | apply HasDerivAt.fun_sum | apply HasDerivAt.sum
    intro j _
    exact (hd i j).const_mul (D i j)
  have hb := (htest D hD).2
  change |deriv (fun t => ∑ i, ∑ j, D i j * B t i j) s| ≤
    C * Real.sqrt (curvature W s) * Real.sqrt (D * D).trace at hb
  rw [hsum.deriv, smoothPath_trace_sq hD] at hb
  have hsq : (∑ i, ∑ j, D i j * D i j) = frobSq D := by
    simp only [frobSq, pow_two]
  rw [hsq, abs_of_nonneg (smoothPath_frob_nonneg D)] at hb
  refine ⟨D, hd, ?_⟩
  rw [smoothPath_trace_sq hD]
  rcases (Real.sqrt_nonneg (frobSq D)).eq_or_lt with hz | hz
  · rw [← hz]
    exact mul_nonneg hC.le (Real.sqrt_nonneg _)
  · apply le_of_mul_le_mul_right _ hz
    rw [← pow_two, Real.sq_sqrt (smoothPath_frob_nonneg D)]
    exact hb

private lemma smoothPath_tendsto_matrix {X : Type*} {l : Filter X}
    {F : X → Mat k} {M : Mat k}
    (h : ∀ i j, Tendsto (fun x => F x i j) l (𝓝 (M i j))) :
    Tendsto F l (𝓝 M) := by
  change Tendsto (fun x i j => F x i j) l (𝓝 (fun i j => M i j))
  exact tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => h i j

private lemma smoothPath_inv_continuous {A : ℝ → Mat k} {s : ℝ}
    (ha : ContinuousAt A s) (hp : (A s).PosDef) :
    ContinuousAt (fun t => (A t)⁻¹) s := by
  have hi : ContinuousAt (fun M : Mat k => M⁻¹) (A s) := by
    first
    | exact continuousAt_matrix_inv (isUnit_iff_ne_zero.mpr hp.det_pos.ne')
    | exact continuousAt_matrix_inv hp.det_pos.ne'
    | have hid : Continuous (fun M : Mat k => M) := continuous_id
      have hd : Continuous (fun M : Mat k => M.det) := hid.matrix_det
      have hj : Continuous (fun M : Mat k => M.adjugate) := hid.matrix_adjugate
      simp only [Matrix.inv_def, Ring.inverse_eq_inv]
      exact (hd.continuousAt.inv₀ hp.det_pos.ne').smul hj.continuousAt
  exact hi.comp ha

private lemma smoothPath_trace_limit (A : Mat k) (hA : A.PosDef)
    (H G D : Mat k) (he : A = H * Hᵀ) (hGH : G * H = 1) :
    (A⁻¹ * (H * D * Hᵀ) * A⁻¹ * (H * D * Hᵀ)).trace = (D * D).trace := by
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hr : H * (Hᵀ * A⁻¹) = 1 := by
    rw [← mul_assoc, ← he, Matrix.mul_nonsing_inv A hu]
  have hg : Hᵀ * A⁻¹ = G := by
    calc
      _ = G * (H * (Hᵀ * A⁻¹)) := by rw [← mul_assoc, hGH, one_mul]
      _ = G := by rw [hr, mul_one]
  let P := A⁻¹ * H
  have hP : Hᵀ * P = 1 := by
    unfold P
    rw [← mul_assoc, hg, hGH]
  calc
    _ = (P * D * Hᵀ * P * D * Hᵀ).trace := by simp only [P, mul_assoc]
    _ = (Hᵀ * (P * D * Hᵀ * P * D)).trace := Matrix.trace_mul_comm _ _
    _ = ((Hᵀ * P) * D * (Hᵀ * P) * D).trace := by simp only [mul_assoc]
    _ = (D * D).trace := by rw [hP, one_mul, mul_one]

private lemma smoothPath_local (A B : ℝ → Mat k) (H G D : Mat k) (s : ℝ)
    (hp : ∀ t, (A t).PosDef) (he : ∀ t, A t = H * B t * Hᵀ)
    (hGH : G * H = 1) (hs : B s = 1)
    (hd : ∀ i j, HasDerivAt (fun t => B t i j) (D i j) s) :
    ContinuousAt A s ∧
    ∀ r : ℝ, Real.sqrt (D * D).trace < r →
      ∀ᶠ t in 𝓝[>] s,
        Real.sqrt (frobSq (matLog (A t) - matLog (A s))) ≤ (t - s) * r := by
  have hb : ContinuousAt B s :=
    smoothPath_tendsto_matrix fun i j => (hd i j).continuousAt
  have ha : ContinuousAt A s := by
    have hf : A = fun t => H * B t * Hᵀ := funext he
    rw [hf]
    exact (continuousAt_const.mul hb).mul continuousAt_const
  refine ⟨ha, ?_⟩
  let X : ℝ → Mat k := fun t => (t - s)⁻¹ • (B t - B s)
  have hsub : 𝓝[>] s ≤ 𝓝[≠] s :=
    nhdsWithin_mono s (show Ioi s ⊆ {s}ᶜ from fun _ ht => ne_of_gt ht)
  have hx : Tendsto X (𝓝[>] s) (𝓝 D) := by
    apply smoothPath_tendsto_matrix
    intro i j
    have hsl := (hasDerivAt_iff_tendsto_slope.mp (hd i j)).mono_left hsub
    have heq : (fun t => X t i j) = _root_.slope (fun t => B t i j) s := by
      funext t
      rw [slope_def_field, div_eq_inv_mul]
      rfl
    rw [heq]
    exact hsl
  let E : ℝ → Mat k := fun t => H * X t * Hᵀ
  have hE : Tendsto E (𝓝[>] s) (𝓝 (H * D * Hᵀ)) :=
    (tendsto_const_nhds.mul hx).mul tendsto_const_nhds
  let L : ℝ → ℝ := fun t => ((A t)⁻¹ * E t * (A s)⁻¹ * E t).trace
  have hi : Tendsto (fun t => (A t)⁻¹) (𝓝[>] s) (𝓝 (A s)⁻¹) :=
    (smoothPath_inv_continuous ha (hp s)).continuousWithinAt
  have ht : Continuous (fun M : Mat k => M.trace) := by
    simp only [Matrix.trace, Matrix.diag_apply]
    fun_prop
  have hlim : Tendsto L (𝓝[>] s) (𝓝 (D * D).trace) := by
    have ha' : A s = H * Hᵀ := by rw [he s, hs, mul_one]
    rw [← smoothPath_trace_limit (A s) (hp s) H G D ha' hGH]
    exact ht.continuousAt.tendsto.comp
      (((hi.mul hE).mul tendsto_const_nhds).mul hE)
  intro r hr
  have hlt : ∀ᶠ t in 𝓝[>] s, Real.sqrt (L t) < r :=
    (hlim.sqrt).eventually (gt_mem_nhds hr)
  filter_upwards [hlt, self_mem_nhdsWithin] with t htr hts
  have hts' : 0 < t - s := sub_pos.mpr hts
  have hX : (t - s) • X t = B t - B s :=
    smul_inv_smul₀ hts'.ne' _
  have hdiff : A t - A s = (t - s) • E t := by
    calc
      _ = H * (B t - B s) * Hᵀ := by rw [he t, he s, mul_sub, sub_mul]
      _ = H * ((t - s) • X t) * Hᵀ := by rw [hX]
      _ = _ := by simp only [E, mul_smul_comm, smul_mul_assoc]
  have hbound := Real.sqrt_le_sqrt (frobSq_log_sub_le (hp t) (hp s))
  rw [hdiff] at hbound
  simp only [mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul] at hbound
  change Real.sqrt (frobSq (matLog (A t) - matLog (A s))) ≤
    Real.sqrt ((t - s) * ((t - s) * L t)) at hbound
  rw [← mul_assoc, ← pow_two, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq_eq_abs, abs_of_pos hts'] at hbound
  exact hbound.trans (mul_le_mul_of_nonneg_left htr.le hts'.le)

private lemma smoothPath_triangle (A B O : Mat k) :
    Real.sqrt (frobSq (A - O)) - Real.sqrt (frobSq (B - O)) ≤
      Real.sqrt (frobSq (A - B)) := by
  let F : Mat k → EuclideanSpace ℝ (Fin k × Fin k) :=
    fun M => WithLp.toLp 2 (fun p => M p.1 p.2)
  have hn (M : Mat k) : Real.sqrt (frobSq M) = ‖F M‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (F M)), EuclideanSpace.norm_sq_eq]
    simp [F, frobSq, Fintype.sum_prod_type, Real.norm_eq_abs]
  have hd : F (A - B) = F (A - O) - F (B - O) := by
    ext p
    simp [F]
  rw [hn, hn, hn, hd]
  exact norm_sub_norm_le _ _

private lemma smoothPath_compare {f w : ℝ → ℝ} (hf : Continuous f) (hw : Continuous w)
    (hslope : ∀ s r : ℝ, w s < r →
      ∀ᶠ t in 𝓝[>] s, f t - f s ≤ (t - s) * r)
    {a b : ℝ} (hab : a ≤ b) :
    f b ≤ f a + ∫ t in a..b, w t := by
  rcases hab.eq_or_lt with heq | hlt
  · subst b
    simp
  by_contra! hbad
  let ε := (f b - (f a + ∫ t in a..b, w t)) / (2 * (b - a))
  have hε : 0 < ε := div_pos (sub_pos.mpr hbad) (by linarith)
  have hεeq : ε * (2 * (b - a)) = f b - (f a + ∫ t in a..b, w t) :=
    div_mul_cancel₀ _ (by linarith)
  let G : ℝ → ℝ := fun x => (∫ t in a..x, w t) + ε * x
  have hG (x : ℝ) : HasDerivAt G (w x + ε) x := by
    have hi : HasDerivAt (fun y => ∫ t in a..y, w t) (w x) x :=
      intervalIntegral.integral_hasDerivAt_right
        (hw.intervalIntegrable a x) (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt
    have hsum := hi.add ((hasDerivAt_id' x).const_mul ε)
    simp only [mul_one] at hsum
    exact hsum
  have hGc : Continuous G := continuous_iff_continuousAt.mpr fun x => (hG x).continuousAt
  obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab)
    (hGc.sub hf).continuousOn
  have hsb : s = b := by
    by_contra hne
    have hsb' : s < b := lt_of_le_of_ne hs.2 hne
    let r := w s + ε / 2
    have hr : w s < r := by dsimp [r]; linarith
    have hr' : r < w s + ε := by dsimp [r]; linarith
    have hsub : 𝓝[>] s ≤ 𝓝[≠] s :=
      nhdsWithin_mono s (show Ioi s ⊆ {s}ᶜ from fun _ ht => ne_of_gt ht)
    have hsl := (hasDerivAt_iff_tendsto_slope.mp (hG s)).mono_left hsub
    have hgt : ∀ᶠ t in 𝓝[>] s, r < _root_.slope G s t :=
      hsl.eventually (lt_mem_nhds hr')
    have hnear : ∀ᶠ t in 𝓝[>] s, t < b :=
      (eventually_lt_nhds hsb').filter_mono nhdsWithin_le_nhds
    have hright : ∀ᶠ t in 𝓝[>] s, s < t := self_mem_nhdsWithin
    obtain ⟨t, ht, h1, h2, h3⟩ :=
      (hright.and ((hslope s r hr).and (hgt.and hnear))).exists
    have hst : s < t := ht
    rw [slope_def_field] at h2
    have hh := (lt_div_iff₀ (sub_pos.mpr hst)).mp h2
    have hm := hmax (show t ∈ Icc a b from ⟨hs.1.trans hst.le, h3.le⟩)
    change G t - f t ≤ G s - f s at hm
    nlinarith
  subst s
  have hm := hmax (show a ∈ Icc a b from ⟨le_rfl, hab⟩)
  change G a - f a ≤ G b - f b at hm
  dsimp [G] at hm
  rw [intervalIntegral.integral_same] at hm
  nlinarith

private lemma smoothPath_curvature_continuous {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) : Continuous (curvature V) := by
  have hlog := (lineLog_smooth h).1
  have hdd : Continuous (iteratedDeriv 2 (lineLog (expPot V))) := by
    first
    | exact hlog.continuous_iteratedDeriv (by norm_num)
    | exact hlog.continuous_iteratedDeriv 2 (by norm_num)
    | exact (contDiff_iff_continuous_differentiable.mp hlog).1 2 (by norm_num)
  simp only [show (2 : ℕ) = Nat.succ (Nat.succ 0) by rfl,
    iteratedDeriv_succ, iteratedDeriv_zero] at hdd
  exact hdd.neg

private lemma smoothPath_log {C : ℝ} (hC : 0 < C) (hspeed : smoothPath_speed C)
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β)
    {a b : ℝ} (hab : a ≤ b) :
    frobSq (matLog (smoothPath_cov V a) - matLog (smoothPath_cov V b)) ≤
      (C * curveLength V a b) ^ 2 := by
  let A := smoothPath_cov V
  let w : ℝ → ℝ := fun s => C * Real.sqrt (curvature V s)
  have hw : Continuous w := continuous_const.mul (smoothPath_curvature_continuous h).sqrt
  have hp (t : ℝ) : (A t).PosDef := smoothPath_posDef h t
  have hlocal (s : ℝ) :
      ContinuousAt A s ∧ ∀ r : ℝ, w s < r →
        ∀ᶠ t in 𝓝[>] s,
          Real.sqrt (frobSq (matLog (A t) - matLog (A s))) ≤ (t - s) * r := by
    obtain ⟨W, γ, δ, H, G, hW, hcurv, hs, hGH, he⟩ := smoothPath_normalize h s
    obtain ⟨D, hd, hD⟩ := smoothPath_derivative hC hspeed hW s hs
    have hl := smoothPath_local A (smoothPath_cov W) H G D s hp he hGH hs hd
    refine ⟨hl.1, ?_⟩
    intro r hr
    rw [hcurv] at hD
    exact hl.2 r (lt_of_le_of_lt hD hr)
  have ha : Continuous A := continuous_iff_continuousAt.mpr fun s => (hlocal s).1
  have hlog : Continuous (fun t => matLog (A t)) := by
    exact matLog_continuousOn.comp_continuous ha (fun t => hp t)
  let f : ℝ → ℝ := fun t => Real.sqrt (frobSq (matLog (A t) - matLog (A a)))
  have hf : Continuous f := by
    have hc : Continuous (fun t => matLog (A t) - matLog (A a)) :=
      hlog.sub continuous_const
    unfold f frobSq
    fun_prop
  have hsl (s r : ℝ) (hr : w s < r) :
      ∀ᶠ t in 𝓝[>] s, f t - f s ≤ (t - s) * r := by
    filter_upwards [(hlocal s).2 r hr] with t ht
    exact (smoothPath_triangle (matLog (A t)) (matLog (A s)) (matLog (A a))).trans ht
  have hb := smoothPath_compare hf hw hsl hab
  have hfa : f a = 0 := by simp [f, frobSq]
  rw [hfa, zero_add] at hb
  change f b ≤ ∫ t in a..b, C * Real.sqrt (curvature V t) at hb
  rw [intervalIntegral.integral_const_mul] at hb
  change Real.sqrt (frobSq (matLog (A b) - matLog (A a))) ≤ C * curveLength V a b at hb
  rw [smoothPath_frob_sub_comm]
  have hb' := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
  rw [Real.sq_sqrt (smoothPath_frob_nonneg _)] at hb'
  exact hb'

private lemma smoothPath_quad_bound {C : ℝ} (hC : 0 < C) (hspeed : smoothPath_speed C)
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β)
    {a b : ℝ} (hab : a ≤ b) (s t : ℝ)
    (hst : (s = a ∧ t = b) ∨ (s = b ∧ t = a)) (v : Vec k) :
    quad (smoothPath_cov V t) v ≤
      Real.exp (C * curveLength V a b) * quad (smoothPath_cov V s) v := by
  obtain ⟨W, γ, δ, H, G, hW, hcurv, hs, _, he⟩ := smoothPath_normalize h s
  have hlen : curveLength W a b = curveLength V a b := by
    unfold curveLength
    rw [hcurv]
  have hlog :
      frobSq (matLog (smoothPath_cov W s) - matLog (smoothPath_cov W t)) ≤
        (C * curveLength V a b) ^ 2 := by
    have hl := smoothPath_log hC hspeed hW hab
    rw [hlen] at hl
    rcases hst with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hl
    · rw [smoothPath_frob_sub_comm]
      exact hl
  have hh : 0 ≤ C * curveLength V a b := by
    apply mul_nonneg hC.le
    exact intervalIntegral.integral_nonneg hab (fun _ _ => Real.sqrt_nonneg _)
  have hr (x : Vec k) : quad (smoothPath_cov W s) x ≤ 1 * sqNorm x := by
    rw [hs, smoothPath_quad_one, one_mul]
  have hq := quad_le_of_log_close (smoothPath_posDef hW s) (smoothPath_posDef hW t)
    hh hr hlog (Hᵀ.mulVec v)
  rw [he t, he s, smoothPath_quad_congr, smoothPath_quad_congr, hs,
    smoothPath_quad_one]
  simpa only [mul_one] using hq

/-- Equation (4.2) after integration: the covariances along a smooth segment are
comparable, and their logarithms are close. -/
theorem covariance_path (hSZ : Inputs.SongZhang) : ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℕ) (V : ℝ × Vec k → ℝ) (α β : ℝ), SmoothPotential V α β →
    ∀ a b : ℝ, a ≤ b →
      (∀ v, quad (cov (lineFiber (expPot V) a)) v ≤
        Real.exp (C * curveLength V a b) * quad (cov (lineFiber (expPot V) b)) v ∧
        quad (cov (lineFiber (expPot V) b)) v ≤
        Real.exp (C * curveLength V a b) * quad (cov (lineFiber (expPot V) a)) v) ∧
      frobSq (matLog (cov (lineFiber (expPot V) a)) - matLog (cov (lineFiber (expPot V) b))) ≤
        (C * curveLength V a b) ^ 2 := by
  obtain ⟨C, hC, hspeed⟩ := smoothPath_speed_exists hSZ
  refine ⟨C, hC, ?_⟩
  intro k V α β h a b hab
  refine ⟨?_, smoothPath_log hC hspeed h hab⟩
  intro v
  exact ⟨smoothPath_quad_bound hC hspeed h hab b a (Or.inr ⟨rfl, rfl⟩) v,
    smoothPath_quad_bound hC hspeed h hab a b (Or.inl ⟨rfl, rfl⟩) v⟩

end CubeMarginal
