-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Chord
public import CubeMarginal.Core.ChordSmoothDefs
public import CubeMarginal.Core.FiberMarginal

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal

namespace CubeMarginal

variable {k : ℕ}

private lemma smoothMass_inc {f f' : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hf : ∀ x, HasDerivAt f (f' x) x)
    (hp : ∀ x ∈ Icc a b, 0 ≤ f' x) : f a ≤ f b := by
  have hd : Differentiable ℝ f := fun x => (hf x).differentiableAt
  have hm : MonotoneOn f (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b)
      hd.continuous.continuousOn hd.differentiableOn
    intro x hx
    rw [(hf x).deriv]
    exact hp x (interior_subset hx)
  exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

private lemma smoothMass_taylor_lower {f f' f'' : ℝ → ℝ} {A : ℝ}
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hA : ∀ x, A ≤ f'' x) :
    f 0 + f' 0 + A / 2 ≤ f 1 := by
  have hs : ∀ x : ℝ, 0 ≤ x → f' 0 + A * x ≤ f' x := by
    intro x hx
    have h := smoothMass_inc hx
      (fun t => (hf' t).sub ((hasDerivAt_id' t).const_mul A))
      (by
        intro t _
        simp only [mul_one]
        linarith [hA t])
    change f' 0 - A * 0 ≤ f' x - A * x at h
    linarith only [h]
  have h := smoothMass_inc (show (0 : ℝ) ≤ 1 by norm_num)
    (fun t => (hf t).sub (((hasDerivAt_id' t).mul_const (f' 0)).add
      (((hasDerivAt_id' t).pow 2).const_mul (A / 2))))
    (by
      intro t ht
      have := hs t ht.1
      norm_num
      linarith)
  change f 0 - (0 * f' 0 + A / 2 * (0 : ℝ) ^ 2) ≤
    f 1 - (1 * f' 0 + A / 2 * (1 : ℝ) ^ 2) at h
  linarith only [h]

def smoothMass_D (V : ℝ × Vec k → ℝ) (w z : ℝ × Vec k) : ℝ :=
  fderiv ℝ V z w

private lemma smoothMass_D_smooth {V : ℝ × Vec k → ℝ}
    (h : ContDiff ℝ ∞ V) (w : ℝ × Vec k) :
    ContDiff ℝ ∞ (smoothMass_D V w) := by
  unfold smoothMass_D
  exact (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma smoothMass_ray_deriv {V : ℝ × Vec k → ℝ}
    (h : ContDiff ℝ ∞ V) (z w : ℝ × Vec k) (t : ℝ) :
    HasDerivAt (fun u : ℝ => V (z + u • w))
      (smoothMass_D V w (z + t • w)) t := by
  have hw : HasDerivAt (fun u : ℝ => z + u • w) w t := by
    simpa using ((hasDerivAt_id' t).smul_const w).const_add z
  exact ((h.differentiable (by simp) (z + t • w)).hasFDerivAt.comp_hasDerivAt t hw)

private lemma smoothMass_ray_eq {V : ℝ × Vec k → ℝ}
    (h : ContDiff ℝ ∞ V) (z w : ℝ × Vec k) :
    deriv (fun u : ℝ => V (z + u • w)) =
      fun t => smoothMass_D V w (z + t • w) := by
  funext t
  exact (smoothMass_ray_deriv h z w t).deriv

private lemma smoothMass_hessian {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (z w : ℝ × Vec k) :
    α * (w.1 ^ 2 + sqNorm w.2) ≤ smoothMass_D (smoothMass_D V w) w z ∧
      smoothMass_D (smoothMass_D V w) w z ≤ β * (w.1 ^ 2 + sqNorm w.2) := by
  have he :
      iteratedDeriv 2 (fun t : ℝ => V (z + t • w)) 0 =
        smoothMass_D (smoothMass_D V w) w z := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
      smoothMass_ray_eq h.smooth, smoothMass_ray_eq (smoothMass_D_smooth h.smooth w)]
    simp
  have hl := h.lower z w
  have hu := h.upper z w
  rw [he] at hl hu
  exact ⟨hl, hu⟩

lemma smoothMass_taylor {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (z w : ℝ × Vec k) :
    V z + smoothMass_D V w z + α * (w.1 ^ 2 + sqNorm w.2) / 2 ≤ V (z + w) ∧
      V (z + w) ≤ V z + smoothMass_D V w z + β * (w.1 ^ 2 + sqNorm w.2) / 2 := by
  have hd := smoothMass_D_smooth h.smooth w
  have hl := smoothMass_taylor_lower
    (smoothMass_ray_deriv h.smooth z w)
    (smoothMass_ray_deriv hd z w)
    (fun t => (smoothMass_hessian h (z + t • w) w).1)
  have hu := smoothMass_taylor_lower
    (fun t => (smoothMass_ray_deriv h.smooth z w t).neg)
    (fun t => (smoothMass_ray_deriv hd z w t).neg)
    (fun t => neg_le_neg (smoothMass_hessian h (z + t • w) w).2)
  simp only [Pi.neg_apply, zero_smul, one_smul, add_zero] at hl hu
  exact ⟨hl, by linarith⟩

private lemma smoothMass_sq_nonneg (y : Vec k) : 0 ≤ sqNorm y := by
  unfold sqNorm
  exact Finset.sum_nonneg fun i _ => sq_nonneg (y i)

private lemma smoothMass_norm_sq_le (z : ℝ × Vec k) :
    ‖z‖ ^ 2 ≤ z.1 ^ 2 + sqNorm z.2 := by
  have hy : ‖z.2‖ ≤ Real.sqrt (sqNorm z.2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr ?_
    intro i
    rw [Real.norm_eq_abs]
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact Finset.single_le_sum (f := fun j => z.2 j ^ 2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  have hy' : ‖z.2‖ ^ 2 ≤ sqNorm z.2 := by
    calc
      _ ≤ Real.sqrt (sqNorm z.2) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) hy 2
      _ = _ := Real.sq_sqrt (smoothMass_sq_nonneg _)
  change max ‖z.1‖ ‖z.2‖ ^ 2 ≤ _
  rcases le_total ‖z.1‖ ‖z.2‖ with h | h
  · rw [max_eq_right h]
    linarith [sq_nonneg z.1]
  · rw [max_eq_left h, Real.norm_eq_abs, sq_abs]
    linarith [smoothMass_sq_nonneg z.2]

private lemma smoothMass_growth {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) :
    ∃ C : ℝ, ∀ z : ℝ × Vec k, C + α / 4 * sqNorm z.2 ≤ V z := by
  let L := fderiv ℝ V 0
  refine ⟨V 0 - ‖L‖ ^ 2 / α, ?_⟩
  intro z
  have hl := (smoothMass_taylor h 0 z).1
  rw [zero_add] at hl
  change V 0 + L z + α * (z.1 ^ 2 + sqNorm z.2) / 2 ≤ V z at hl
  have hop : -(‖L‖ * ‖z‖) ≤ L z := by
    have hp := L.le_opNorm z
    rw [Real.norm_eq_abs] at hp
    exact (abs_le.mp hp).1
  have hw : ‖L‖ * ‖z‖ - α / 4 * ‖z‖ ^ 2 ≤ ‖L‖ ^ 2 / α := by
    rw [le_div_iff₀ h.alpha_pos]
    nlinarith only [sq_nonneg (2 * ‖L‖ - α * ‖z‖)]
  have hn := mul_le_mul_of_nonneg_left (smoothMass_norm_sq_le z) h.alpha_pos.le
  have hz := mul_nonneg h.alpha_pos.le (sq_nonneg z.1)
  linarith only [hl, hop, hw, hn, hz]

private lemma smoothMass_support {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (x y : ℝ × Vec k) :
    V x + fderiv ℝ V x (y - x) ≤ V y := by
  have ht := (smoothMass_taylor h x (y - x)).1
  rw [add_sub_cancel] at ht
  have hp := mul_nonneg h.alpha_pos.le
    (add_nonneg (sq_nonneg (y - x).1) (smoothMass_sq_nonneg (y - x).2))
  unfold smoothMass_D at ht
  linarith

lemma smoothMass_logConcave {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) : LogConcave (expPot V) := by
  intro x y t ht ht'
  let z := (1 - t) • x + t • y
  have hx := smoothMass_support h z x
  have hy := smoothMass_support h z y
  have he : (1 - t) • (x - z) + t • (y - z) = 0 := by
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, sub_add_cancel, one_smul]
    exact sub_self z
  have he' := congrArg (fderiv ℝ V z) he
  rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul] at he'
  have hc : V z ≤ (1 - t) * V x + t * V y := by
    have hx' := mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht'.le)
    have hy' := mul_le_mul_of_nonneg_left hy ht.le
    linarith only [hx', hy', he']
  unfold expPot
  rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add, Real.exp_le_exp]
  change -V x * (1 - t) + -V y * t ≤ -V z
  linarith

private lemma smoothMass_gaussian (a : ℝ) (ha : 0 < a) :
    Integrable (fun y : Vec k => Real.exp (-a * sqNorm y)) := by
  let f : ℝ → ℝ := fun t => Real.exp (-a * t ^ 2)
  have hi : Integrable f := integrable_exp_neg_mul_sq ha
  have hp : ∀ t, 0 < f t := fun _ => Real.exp_pos _
  have hf : 0 < ∫ t, f t := by
    have hs : Function.support f = univ := by
      ext t
      simp [Function.mem_support, (hp t).ne']
    rw [integral_pos_iff_support_of_nonneg (fun t => (hp t).le) hi, hs]
    exact isOpen_univ.measure_pos volume univ_nonempty
  have he : (∫ y : Vec k, Real.exp (-a * sqNorm y)) =
      ∏ _i : Fin k, (∫ t, f t) := by
    have hfun : (fun y : Vec k => Real.exp (-a * sqNorm y)) =
        fun y : Vec k => ∏ i, f (y i) := by
      funext y
      simp only [sqNorm, Finset.mul_sum, Real.exp_sum, f]
    rw [hfun]
    apply integral_fintype_prod_eq_prod (E := fun _ : Fin k => ℝ) (fun _ => f)
    all_goals exact fun _ => hi
  have hpos : 0 < ∫ y : Vec k, Real.exp (-a * sqNorm y) := by
    rw [he]
    exact Finset.prod_pos fun _ _ => hf
  by_contra hn
  exact hpos.ne' (integral_undef hn)

private lemma smoothMass_gradient_bound {V : ℝ × Vec k → ℝ} {α β C : ℝ}
    (h : SmoothPotential V α β)
    (hc : ∀ z : ℝ × Vec k, C + α / 4 * sqNorm z.2 ≤ V z)
    (z : ℝ × Vec k) :
    smoothMass_D V (1, 0) z ^ 2 ≤
      2 * β * (V z - (C + α / 4 * sqNorm z.2)) := by
  let d := smoothMass_D V (1, 0) z
  let w : ℝ × Vec k := (-d / β, 0)
  have hb : 0 < β := h.alpha_pos.trans_le h.le
  have hw : w = (-d / β) • ((1, 0) : ℝ × Vec k) := by
    ext <;> simp [w]
  have hd : smoothMass_D V w z = (-d / β) * d := by
    rw [hw]
    unfold smoothMass_D
    rw [map_smul, smul_eq_mul]
    rfl
  have hu := (smoothMass_taylor h z w).2
  rw [hd] at hu
  have hu' : V (z + w) ≤ V z + (-d / β) * d + β * (-d / β) ^ 2 / 2 := by
    simpa [w, sqNorm] using hu
  have hl : C + α / 4 * sqNorm z.2 ≤ V (z + w) := by
    simpa [w] using hc (z + w)
  have he : C + α / 4 * sqNorm z.2 ≤
      V z + (-d / β) * d + β * (-d / β) ^ 2 / 2 := hl.trans hu'
  change d ^ 2 ≤ _
  field_simp at he
  linarith only [he]

private lemma smoothMass_exp_bounds {v b d a β : ℝ}
    (hb : b ≤ v) (hβ : 0 < β) (ha : 0 ≤ a) (ha' : a ≤ β)
    (hd : d ^ 2 ≤ 2 * β * (v - b)) :
    ‖Real.exp (-v)‖ ≤ (1 + 3 * β) * Real.exp (-b) ∧
    ‖-d * Real.exp (-v)‖ ≤ (1 + 3 * β) * Real.exp (-b) ∧
    ‖(d ^ 2 - a) * Real.exp (-v)‖ ≤ (1 + 3 * β) * Real.exp (-b) := by
  have hv := (Real.exp_pos (-v)).le
  have he := (Real.exp_pos (-b)).le
  have h0 : Real.exp (-v) ≤ Real.exp (-b) :=
    Real.exp_le_exp.mpr (neg_le_neg hb)
  have h1 : d ^ 2 * Real.exp (-v) ≤ 2 * β * Real.exp (-b) := by
    calc
      _ ≤ 2 * β * (v - b) * Real.exp (-v) :=
        mul_le_mul_of_nonneg_right hd hv
      _ ≤ 2 * β * Real.exp (v - b) * Real.exp (-v) := by
        apply mul_le_mul_of_nonneg_right _ hv
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith [Real.add_one_le_exp (v - b)]
      _ = _ := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
  have h2 : a * Real.exp (-v) ≤ β * Real.exp (-b) :=
    mul_le_mul ha' h0 hv hβ.le
  have h3 := mul_nonneg ha hv
  have h4 := mul_nonneg (sq_nonneg d) hv
  have h5 := mul_nonneg hβ.le he
  have hp : d * Real.exp (-v) ≤ (1 + d ^ 2) * Real.exp (-v) := by
    apply mul_le_mul_of_nonneg_right _ hv
    nlinarith [sq_nonneg (d - 1)]
  have hn : -d * Real.exp (-v) ≤ (1 + d ^ 2) * Real.exp (-v) := by
    apply mul_le_mul_of_nonneg_right _ hv
    nlinarith [sq_nonneg (d + 1)]
  simp only [Real.norm_eq_abs, abs_le]
  constructor
  · constructor <;> linarith only [h0, hv, he, h5]
  constructor
  · constructor <;> linarith only [hp, hn, h0, h1, h5]
  · constructor <;> linarith only [h1, h2, h3, h4, he, h5]

lemma smoothMass_section_deriv {V : ℝ × Vec k → ℝ}
    (h : ContDiff ℝ ∞ V) (s : ℝ) (y : Vec k) :
    HasDerivAt (fun t : ℝ => V (t, y)) (smoothMass_D V (1, 0) (s, y)) s := by
  have hp : HasDerivAt (fun t : ℝ => (t, y)) ((1, 0) : ℝ × Vec k) s := by
    exact (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
  exact (h.differentiable (by simp) (s, y)).hasFDerivAt.comp_hasDerivAt s hp

private lemma smoothMass_contDiff_two_iff {f : ℝ → ℝ} :
    ContDiff ℝ 2 f ↔ Differentiable ℝ f ∧ Differentiable ℝ (deriv f) ∧
      Continuous (deriv (deriv f)) := by
  rw [show (2 : WithTop ENat) = 1 + 1 by norm_num,
    contDiff_succ_iff_deriv, contDiff_one_iff_deriv] <;> simp

private lemma smoothMass_integral_deriv
    {F G : ℝ × Vec k → ℝ} {B : Vec k → ℝ}
    (hF : Continuous F) (hG : Continuous G)
    (hi : ∀ s, Integrable (fun y => F (s, y)))
    (hB : Integrable B)
    (hb : ∀ z : ℝ × Vec k, ‖G z‖ ≤ B z.2)
    (hd : ∀ s y, HasDerivAt (fun t : ℝ => F (t, y)) (G (s, y)) s)
    (s : ℝ) :
    HasDerivAt (lineMass F) (lineMass G s) s := by
  have hm : ∀ t : ℝ, AEStronglyMeasurable (fun y => F (t, y)) volume :=
    fun t => (hi t).aestronglyMeasurable
  have hm' : AEStronglyMeasurable (fun y => G (s, y)) volume :=
    (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t y => F (t, y)) (F' := fun t y => G (t, y))
    (bound := B) (x₀ := s) (s := univ) univ_mem
    (Eventually.of_forall hm) (hi s) hm'
    (Eventually.of_forall fun y t _ => hb (t, y))
    hB (Eventually.of_forall fun y t _ => hd t y)).2

private lemma smoothMass_integral_smooth
    {F G H : ℝ × Vec k → ℝ} {B : Vec k → ℝ}
    (hF : Continuous F) (hG : Continuous G) (hH : Continuous H)
    (hB : Integrable B)
    (hb : ∀ z : ℝ × Vec k, ‖F z‖ ≤ B z.2 ∧ ‖G z‖ ≤ B z.2 ∧ ‖H z‖ ≤ B z.2)
    (hd : ∀ s y, HasDerivAt (fun t : ℝ => F (t, y)) (G (s, y)) s)
    (hd' : ∀ s y, HasDerivAt (fun t : ℝ => G (t, y)) (H (s, y)) s) :
    ContDiff ℝ 2 (lineMass F) ∧ ∀ s, Integrable (fun y => F (s, y)) := by
  have hi : ∀ s, Integrable (fun y => F (s, y)) := by
    intro s
    exact hB.mono'
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => (hb (s, y)).1)
  have hi' : ∀ s, Integrable (fun y => G (s, y)) := by
    intro s
    exact hB.mono'
      (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun y => (hb (s, y)).2.1)
  have hdF := smoothMass_integral_deriv hF hG hi hB (fun z => (hb z).2.1) hd
  have hdG := smoothMass_integral_deriv hG hH hi' hB (fun z => (hb z).2.2) hd'
  have heF : deriv (lineMass F) = lineMass G := funext fun s => (hdF s).deriv
  have heG : deriv (lineMass G) = lineMass H := funext fun s => (hdG s).deriv
  have hc : Continuous (lineMass H) := by
    unfold lineMass
    apply continuous_of_dominated (bound := B)
    · intro s
      exact (hH.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    · intro s
      exact Eventually.of_forall fun y => (hb (s, y)).2.2
    · exact hB
    · exact Eventually.of_forall fun y =>
        hH.comp (continuous_id.prodMk continuous_const)
  refine ⟨smoothMass_contDiff_two_iff.mpr ?_, hi⟩
  rw [heF, heG]
  exact ⟨fun s => (hdF s).differentiableAt, fun s => (hdG s).differentiableAt, hc⟩

private lemma smoothMass_regular {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) :
    ContDiff ℝ 2 (lineMass (expPot V)) ∧
      ∀ s, Integrable (fun y => expPot V (s, y)) := by
  obtain ⟨C, hc⟩ := smoothMass_growth h
  let e : ℝ × Vec k := (1, 0)
  let D := smoothMass_D V e
  let A := smoothMass_D D e
  let F := expPot V
  let G : ℝ × Vec k → ℝ := fun z => -D z * F z
  let H : ℝ × Vec k → ℝ := fun z => (D z ^ 2 - A z) * F z
  let B : Vec k → ℝ := fun y =>
    (1 + 3 * β) * Real.exp (-(C + α / 4 * sqNorm y))
  have hD : ContDiff ℝ ∞ D := smoothMass_D_smooth h.smooth e
  have hA : ContDiff ℝ ∞ A := smoothMass_D_smooth hD e
  have hF : Continuous F := Real.continuous_exp.comp h.smooth.continuous.neg
  have hG : Continuous G := hD.continuous.neg.mul hF
  have hH : Continuous H := ((hD.continuous.pow 2).sub hA.continuous).mul hF
  have hB : Integrable B := by
    have hg := smoothMass_gaussian (k := k) (α / 4)
      (div_pos h.alpha_pos (by norm_num))
    have heq : B = fun y : Vec k =>
        ((1 + 3 * β) * Real.exp (-C)) * Real.exp (-(α / 4) * sqNorm y) := by
      funext y
      dsimp [B]
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [heq]
    exact hg.const_mul _
  have hb : ∀ z : ℝ × Vec k, ‖F z‖ ≤ B z.2 ∧ ‖G z‖ ≤ B z.2 ∧
      ‖H z‖ ≤ B z.2 := by
    intro z
    have ha : α ≤ A z ∧ A z ≤ β := by
      simpa [A, D, e, sqNorm] using smoothMass_hessian h z e
    exact smoothMass_exp_bounds (hc z) (h.alpha_pos.trans_le h.le)
      (h.alpha_pos.le.trans ha.1) ha.2 (smoothMass_gradient_bound h hc z)
  have hd : ∀ s y, HasDerivAt (fun t : ℝ => F (t, y)) (G (s, y)) s := by
    intro s y
    have ht := (smoothMass_section_deriv h.smooth s y).neg.exp
    simpa [F, G, D, e, expPot, mul_comm] using ht
  have hd' : ∀ s y, HasDerivAt (fun t : ℝ => G (t, y)) (H (s, y)) s := by
    intro s y
    have ht := (smoothMass_section_deriv hD s y).neg.mul (hd s y)
    convert ht using 1
    dsimp [H, G, A, e]
    ring
  exact smoothMass_integral_smooth hF hG hH hB hb hd hd'

private lemma smoothMass_positive {V : ℝ × Vec k → ℝ}
    (hi : ∀ s, Integrable (fun y => expPot V (s, y))) (s : ℝ) :
    0 < lineMass (expPot V) s := by
  have hp : ∀ y : Vec k, 0 < expPot V (s, y) := fun _ => Real.exp_pos _
  have hs : Function.support (fun y : Vec k => expPot V (s, y)) = univ := by
    ext y
    simp [Function.mem_support, (hp y).ne']
  unfold lineMass
  rw [integral_pos_iff_support_of_nonneg (fun y => (hp y).le) (hi s), hs]
  exact isOpen_univ.measure_pos volume univ_nonempty

private lemma smoothMass_prekopa {q : ℝ × Vec k → ℝ}
    (hc : Continuous q) (hp : ∀ z, 0 < q z)
    (hi : ∀ s, Integrable (fun y => q (s, y)))
    (hl : LogConcave q) :
    LogConcave (lineMass q) := by
  let p : Vec 1 × Vec k → ℝ := fun z => q (z.1 0, z.2)
  have hproj : Continuous (fun z : Vec 1 × Vec k => (z.1 0, z.2)) := by
    fun_prop
  have hm : Measurable p := (hc.comp hproj).measurable
  have hn : ∀ z, 0 ≤ p z := fun z => (hp (z.1 0, z.2)).le
  have hl' : LogConcave p := by
    intro x y t ht ht'
    exact hl (x.1 0, x.2) (y.1 0, y.2) t ht ht'
  have hi' : ∀ x : Vec 1, Integrable (fun y => p (x, y)) :=
    fun x => hi (x 0)
  have hlog : LogConcave (marginal p) := by
    apply marginal_logConcave (p := p) hn hm hl'
    all_goals exact hi'
  intro x y t ht ht'
  exact hlog (fun _ => x) (fun _ => y) t ht ht'

private lemma smoothMass_log_concave {f : ℝ → ℝ}
    (hp : ∀ x, 0 < f x) (hl : LogConcave f) :
    ConcaveOn ℝ univ (fun x => Real.log (f x)) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  rcases ha.eq_or_lt with ha | ha
  · subst a
    simp at hab
    subst b
    simp
  rcases hb.eq_or_lt with hb | hb
  · subst b
    simp at hab
    subst a
    simp
  have hb' : b < 1 := by linarith
  have he : 1 - b = a := by linarith
  have h := hl x y b hb hb'
  rw [he] at h
  have hx := Real.rpow_pos_of_pos (hp x) a
  have hy := Real.rpow_pos_of_pos (hp y) b
  have ht := Real.log_le_log (mul_pos hx hy) h
  rw [Real.log_mul hx.ne' hy.ne', Real.log_rpow (hp x), Real.log_rpow (hp y)] at ht
  simpa only [smul_eq_mul] using ht

private lemma smoothMass_second_nonpos {f : ℝ → ℝ}
    (hc : ContDiff ℝ 2 f) (h : ConcaveOn ℝ univ f) (s : ℝ) :
    deriv (deriv f) s ≤ 0 := by
  have hd := (smoothMass_contDiff_two_iff.mp hc).1
  have hm : Antitone (deriv f) := by
    intro x y hxy
    exact h.antitoneOn_deriv (fun z _ => hd z)
      (mem_univ x) (mem_univ y) hxy
  exact hm.deriv_nonpos

/-- The log mass of a smooth potential is twice continuously differentiable and concave. -/
theorem lineLog_smooth {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β) :
    ContDiff ℝ 2 (lineLog (expPot V)) ∧ (∀ s, 0 ≤ curvature V s) ∧
      ∀ s, 0 < lineMass (expPot V) s := by
  obtain ⟨hr, hi⟩ := smoothMass_regular h
  have hp := smoothMass_positive hi
  have hc : ContDiff ℝ 2 (lineLog (expPot V)) :=
    hr.log (fun s => (hp s).ne')
  have hl : LogConcave (lineMass (expPot V)) :=
    smoothMass_prekopa (q := expPot V)
      (Real.continuous_exp.comp h.smooth.continuous.neg)
      (fun _ => Real.exp_pos _) hi (smoothMass_logConcave h)
  have hconc : ConcaveOn ℝ univ (lineLog (expPot V)) :=
    smoothMass_log_concave hp hl
  exact ⟨hc, fun s => neg_nonneg.mpr (smoothMass_second_nonpos hc hconc s), hp⟩

private def smoothMass_w (x : ℝ) : ℝ := max 0 (min x (1 - x))

private lemma smoothMass_w_continuous : Continuous smoothMass_w := by
  unfold smoothMass_w
  fun_prop

private lemma smoothMass_w_nonneg (x : ℝ) : 0 ≤ smoothMass_w x :=
  le_max_left _ _

private lemma smoothMass_w_left {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    smoothMass_w x = x := by
  unfold smoothMass_w
  rw [min_eq_left (by linarith [hx.2] : x ≤ 1 - x), max_eq_right hx.1]

private lemma smoothMass_w_right {x : ℝ} (hx : x ∈ Icc (1 / 2 : ℝ) 1) :
    smoothMass_w x = 1 - x := by
  unfold smoothMass_w
  rw [min_eq_right (by linarith [hx.1] : 1 - x ≤ x),
    max_eq_right (sub_nonneg.mpr hx.2)]

private lemma smoothMass_w_le_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    smoothMass_w x ≤ 1 := by
  exact max_le zero_le_one ((min_le_left _ _).trans hx.2)

private lemma smoothMass_w_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    0 < smoothMass_w x := by
  exact lt_of_lt_of_le (lt_min hx.1 (sub_pos.mpr hx.2)) (le_max_right _ _)

private lemma smoothMass_ftc {f p : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hi : IntervalIntegrable f volume a b)
    (hp : ∀ x ∈ Icc a b, HasDerivAt p (f x) x) :
    (∫ x in a..b, f x) = p b - p a := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hi
  rw [uIcc_of_le hab]
  exact hp

private lemma smoothMass_total {f g : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (deriv f x) x)
    (hd : ∀ x, HasDerivAt (deriv f) (-g x) x)
    (hg : Continuous g) (hp : ∀ x, 0 ≤ g x) :
    (∫ x in (0 : ℝ)..1, g x) ≤ f 0 - f (-1) + (f 1 - f 2) := by
  have hm : Antitone (deriv f) := by
    intro x y hxy
    have h := smoothMass_inc hxy (fun t => (hd t).neg)
      (by
        intro t _
        simpa using hp t)
    simpa using h
  have hl := smoothMass_inc (show (-1 : ℝ) ≤ 0 by norm_num)
    (fun t => (hf t).sub ((hasDerivAt_id' t).mul_const (deriv f 0)))
    (by
      intro t ht
      simp only [one_mul]
      exact sub_nonneg.mpr (hm ht.2))
  have hr := smoothMass_inc (show (1 : ℝ) ≤ 2 by norm_num)
    (fun t => ((hasDerivAt_id' t).mul_const (deriv f 1)).sub (hf t))
    (by
      intro t ht
      simp only [one_mul]
      exact sub_nonneg.mpr (hm ht.1))
  have he : (∫ x in (0 : ℝ)..1, g x) = -deriv f 1 - -deriv f 0 := by
    refine smoothMass_ftc (p := fun x => -deriv f x)
      zero_le_one (hg.intervalIntegrable 0 1) ?_
    intro x _
    have ht := (hd x).neg
    rw [neg_neg] at ht
    exact ht
  rw [he]
  norm_num at hl hr
  linarith

private lemma smoothMass_weighted {f g : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (deriv f x) x)
    (hd : ∀ x, HasDerivAt (deriv f) (-g x) x)
    (hg : Continuous g) :
    (∫ x in (0 : ℝ)..1, smoothMass_w x * g x) =
      2 * (f (1 / 2) - (f 0 + f 1) / 2) := by
  have hw : Continuous (fun x => smoothMass_w x * g x) :=
    smoothMass_w_continuous.mul hg
  have hl : (∫ x in (0 : ℝ)..(1 / 2), smoothMass_w x * g x) =
      (f (1 / 2) - 1 / 2 * deriv f (1 / 2)) - (f 0 - 0 * deriv f 0) := by
    refine smoothMass_ftc (p := fun x => f x - x * deriv f x)
      (by norm_num) (hw.intervalIntegrable 0 (1 / 2)) ?_
    intro x hx
    rw [smoothMass_w_left hx]
    convert (hf x).sub ((hasDerivAt_id' x).mul (hd x)) using 1
    ring
  have hr : (∫ x in (1 / 2 : ℝ)..1, smoothMass_w x * g x) =
      (-f 1 - (1 - 1) * deriv f 1) -
        (-f (1 / 2) - (1 - 1 / 2) * deriv f (1 / 2)) := by
    refine smoothMass_ftc (p := fun x => -f x - (1 - x) * deriv f x)
      (by norm_num) (hw.intervalIntegrable (1 / 2) 1) ?_
    intro x hx
    rw [smoothMass_w_right hx]
    convert (hf x).neg.sub (((hasDerivAt_id' x).const_sub 1).mul (hd x)) using 1
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hw.intervalIntegrable 0 (1 / 2)) (hw.intervalIntegrable (1 / 2) 1), hl, hr]
  ring

private lemma smoothMass_reciprocal {θ : ℝ} (ht : 0 < θ) :
    (∫ x in (0 : ℝ)..1, 1 / (smoothMass_w x + θ)) =
      2 * Real.log (1 + 1 / (2 * θ)) := by
  have hpos : ∀ x, 0 < smoothMass_w x + θ :=
    fun x => add_pos_of_nonneg_of_pos (smoothMass_w_nonneg x) ht
  have hc : Continuous (fun x => 1 / (smoothMass_w x + θ)) :=
    continuous_const.div (smoothMass_w_continuous.add continuous_const)
      (fun x => (hpos x).ne')
  have hl : (∫ x in (0 : ℝ)..(1 / 2), 1 / (smoothMass_w x + θ)) =
      Real.log (1 / 2 + θ) - Real.log (0 + θ) := by
    refine smoothMass_ftc (p := fun x => Real.log (x + θ))
      (by norm_num) (hc.intervalIntegrable 0 (1 / 2)) ?_
    intro x hx
    rw [smoothMass_w_left hx]
    exact ((hasDerivAt_id' x).add_const θ).log
      (add_pos_of_nonneg_of_pos hx.1 ht).ne'
  have hr : (∫ x in (1 / 2 : ℝ)..1, 1 / (smoothMass_w x + θ)) =
      -Real.log (1 - 1 + θ) - -Real.log (1 - 1 / 2 + θ) := by
    refine smoothMass_ftc (p := fun x => -Real.log (1 - x + θ))
      (by norm_num) (hc.intervalIntegrable (1 / 2) 1) ?_
    intro x hx
    rw [smoothMass_w_right hx]
    have hx' : 0 < 1 - x + θ :=
      add_pos_of_nonneg_of_pos (sub_nonneg.mpr hx.2) ht
    convert ((((hasDerivAt_id' x).const_sub 1).add_const θ).log hx'.ne').neg using 1
    ring
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable 0 (1 / 2)) (hc.intervalIntegrable (1 / 2) 1), hl, hr]
  have he : 1 + 1 / (2 * θ) = (1 / 2 + θ) / θ := by
    field_simp
    ring
  rw [he, Real.log_div (by positivity) ht.ne']
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, sub_self, zero_add]
  ring

private lemma smoothMass_young {g : ℝ → ℝ}
    (hg : Continuous g) (hp : ∀ x, 0 ≤ g x) {θ : ℝ} (ht : 0 < θ) (a : ℝ) :
    2 * a * (∫ x in (0 : ℝ)..1, Real.sqrt (g x)) ≤
      a ^ 2 * (2 * Real.log (1 + 1 / (2 * θ))) +
        ((∫ x in (0 : ℝ)..1, smoothMass_w x * g x) +
          θ * (∫ x in (0 : ℝ)..1, g x)) := by
  have hw := smoothMass_w_continuous
  have hpos : ∀ x, 0 < smoothMass_w x + θ :=
    fun x => add_pos_of_nonneg_of_pos (smoothMass_w_nonneg x) ht
  have hr : Continuous (fun x => 1 / (smoothMass_w x + θ)) :=
    continuous_const.div (hw.add continuous_const) (fun x => (hpos x).ne')
  have hl : Continuous (fun x => 2 * a * Real.sqrt (g x)) :=
    continuous_const.mul hg.sqrt
  have h₁ : Continuous (fun x => a ^ 2 * (1 / (smoothMass_w x + θ))) :=
    continuous_const.mul hr
  have h₂ : Continuous (fun x => smoothMass_w x * g x) := hw.mul hg
  have h₃ : Continuous (fun x => θ * g x) := continuous_const.mul hg
  have h₂₃ : Continuous (fun x => smoothMass_w x * g x + θ * g x) :=
    h₂.add h₃
  have hsum : Continuous (fun x => a ^ 2 * (1 / (smoothMass_w x + θ)) +
      (smoothMass_w x * g x + θ * g x)) :=
    h₁.add h₂₃
  have h := intervalIntegral.integral_mono_on (μ := volume)
    (show (0 : ℝ) ≤ 1 by norm_num)
    (hl.intervalIntegrable 0 1)
    (hsum.intervalIntegrable 0 1)
    (by
      intro x _
      have ht' := hpos x
      have hs := sq_nonneg (a - (smoothMass_w x + θ) * Real.sqrt (g x))
      rw [sub_sq, mul_pow, Real.sq_sqrt (hp x)] at hs
      change 2 * a * Real.sqrt (g x) ≤
        a ^ 2 * (1 / (smoothMass_w x + θ)) + (smoothMass_w x * g x + θ * g x)
      field_simp
      linarith only [hs])
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (h₁.intervalIntegrable 0 1)
      (h₂₃.intervalIntegrable 0 1),
    intervalIntegral.integral_add (h₂.intervalIntegrable 0 1) (h₃.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    smoothMass_reciprocal ht] at h
  exact h

private lemma smoothMass_zero_length {g : ℝ → ℝ}
    (hg : Continuous g) (hp : ∀ x, 0 ≤ g x)
    (hz : (∫ x in (0 : ℝ)..1, smoothMass_w x * g x) = 0) :
    (∫ x in (0 : ℝ)..1, Real.sqrt (g x)) = 0 := by
  have hw := smoothMass_w_continuous.mul hg
  have hi : IntegrableOn (fun x => smoothMass_w x * g x) (Ioc (0 : ℝ) 1) :=
    (hw.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [intervalIntegral.integral_of_le zero_le_one] at hz ⊢
  have hae : (fun x => smoothMass_w x * g x) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x => mul_nonneg (smoothMass_w_nonneg x) (hp x)) hi).mp hz
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 := by
    simp [ae_iff]
  have hzero : (fun x => Real.sqrt (g x)) =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] 0 := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne]
      with x he hx hn
    have hw' := smoothMass_w_pos (show x ∈ Ioo (0 : ℝ) 1 from
      ⟨hx.1, lt_of_le_of_ne hx.2 hn⟩)
    have he' : smoothMass_w x * g x = 0 := he
    have eg := (mul_eq_zero.mp he').resolve_left hw'.ne'
    simp [eg]
  rw [integral_congr_ae hzero]
  simp

private lemma smoothMass_numeric {L γ τ M : ℝ}
    (hg : 0 < γ) (ht : 0 < τ) (hm : M ≤ τ)
    (hy : ∀ a : ℝ, 2 * a * L ≤
      a ^ 2 * (2 * Real.log (1 + 1 / (2 * (γ / τ)))) + (2 * γ + γ / τ * M)) :
    L ^ 2 ≤ 6 * chordCost γ τ := by
  let r := 2 * Real.log (1 + τ / (2 * γ))
  have hr : 0 < r := by
    have hp : 0 < τ / (2 * γ) := by positivity
    exact mul_pos (by norm_num) (Real.log_pos (by linarith))
  have he : 1 + 1 / (2 * (γ / τ)) = 1 + τ / (2 * γ) := by
    field_simp
  let a := L / r
  have ha : a * r = L := div_mul_cancel₀ L hr.ne'
  have h := hy a
  rw [he] at h
  change 2 * a * L ≤ a ^ 2 * r + (2 * γ + γ / τ * M) at h
  have hm' : γ / τ * M ≤ γ := by
    calc
      _ ≤ γ / τ * τ := mul_le_mul_of_nonneg_left hm (by positivity)
      _ = _ := div_mul_cancel₀ γ ht.ne'
  have hb : a ^ 2 * r ≤ 3 * γ := by
    rw [← ha] at h
    linarith only [h, hm']
  calc
    L ^ 2 = (a ^ 2 * r) * r := by rw [← ha]; ring
    _ ≤ (3 * γ) * r := mul_le_mul_of_nonneg_right hb hr.le
    _ = 6 * chordCost γ τ := by unfold chordCost r; ring

private lemma smoothMass_length_bound {f g : ℝ → ℝ}
    (hf : ∀ x, HasDerivAt f (deriv f x) x)
    (hd : ∀ x, HasDerivAt (deriv f) (-g x) x)
    (hg : Continuous g) (hp : ∀ x, 0 ≤ g x) :
    (∫ x in (0 : ℝ)..1, Real.sqrt (g x)) ^ 2 ≤
      6 * chordCost (f (1 / 2) - (f 0 + f 1) / 2)
        (f 0 - f (-1) + (f 1 - f 2)) := by
  let γ := f (1 / 2) - (f 0 + f 1) / 2
  let τ := f 0 - f (-1) + (f 1 - f 2)
  let M := ∫ x in (0 : ℝ)..1, g x
  let W := ∫ x in (0 : ℝ)..1, smoothMass_w x * g x
  have hm : M ≤ τ := smoothMass_total hf hd hg hp
  have he : W = 2 * γ := smoothMass_weighted hf hd hg
  have hw : 0 ≤ W := by
    exact intervalIntegral.integral_nonneg zero_le_one
      (fun x _ => mul_nonneg (smoothMass_w_nonneg x) (hp x))
  have hwm : W ≤ M := by
    apply intervalIntegral.integral_mono_on zero_le_one
      ((smoothMass_w_continuous.mul hg).intervalIntegrable 0 1)
      (hg.intervalIntegrable 0 1)
    intro x hx
    exact mul_le_of_le_one_left (hp x) (smoothMass_w_le_one hx)
  have hγ : 0 ≤ γ := by linarith
  change (∫ x in (0 : ℝ)..1, Real.sqrt (g x)) ^ 2 ≤ 6 * chordCost γ τ
  rcases hγ.eq_or_lt with hz | hγ'
  · have hz' : W = 0 := by linarith
    rw [smoothMass_zero_length hg hp hz', ← hz]
    simp [chordCost]
  · have ht : 0 < τ := by linarith
    refine smoothMass_numeric hγ' ht hm ?_
    intro a
    have hy := smoothMass_young hg hp (div_pos hγ' ht) a
    change 2 * a * (∫ x in (0 : ℝ)..1, Real.sqrt (g x)) ≤
      a ^ 2 * (2 * Real.log (1 + 1 / (2 * (γ / τ)))) + (W + γ / τ * M) at hy
    rw [he] at hy
    exact hy

/-- The curvature integral is bounded by the midpoint defect and the outer secants. -/
theorem curveLength_sq_le {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β) :
    curveLength V 0 1 ^ 2 ≤ 6 * chordCost (lineGamma (expPot V)) (lineTau (expPot V)) := by
  obtain ⟨hc, hp, _⟩ := lineLog_smooth h
  obtain ⟨hf, hd, hdd⟩ := smoothMass_contDiff_two_iff.mp hc
  have hg : Continuous (curvature V) := hdd.neg
  have hd' : ∀ x, HasDerivAt (deriv (lineLog (expPot V))) (-curvature V x) x := by
    intro x
    simpa only [curvature, neg_neg] using (hd x).hasDerivAt
  exact smoothMass_length_bound (fun x => (hf x).hasDerivAt) hd' hg hp

end CubeMarginal
