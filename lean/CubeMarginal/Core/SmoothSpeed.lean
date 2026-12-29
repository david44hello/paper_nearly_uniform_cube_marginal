-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Chord
public import CubeMarginal.Core.ChordSmoothDefs
public import CubeMarginal.Core.SmoothMass
public import CubeMarginal.Core.SmoothVelocity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal

namespace CubeMarginal

variable {k : ℕ}

set_option maxHeartbeats 1200000

private def smoothSpeed_E (f g : Vec k → ℝ) : ℝ :=
  ∫ y, g y * f y

private abbrev smoothSpeed_I (f g : Vec k → ℝ) :=
  Integrable (fun y => g y * f y)

private lemma smoothSpeed_iadd {f g b : Vec k → ℝ}
    (hg : smoothSpeed_I f g) (hb : smoothSpeed_I f b) :
    smoothSpeed_I f (fun y => g y + b y) := by
  simp only [smoothSpeed_I, add_mul]
  exact hg.add hb

private lemma smoothSpeed_isub {f g b : Vec k → ℝ}
    (hg : smoothSpeed_I f g) (hb : smoothSpeed_I f b) :
    smoothSpeed_I f (fun y => g y - b y) := by
  simp only [smoothSpeed_I, sub_mul]
  exact hg.sub hb

private lemma smoothSpeed_imul {f g : Vec k → ℝ}
    (hg : smoothSpeed_I f g) (a : ℝ) :
    smoothSpeed_I f (fun y => a * g y) := by
  simpa only [smoothSpeed_I, mul_assoc] using hg.const_mul a

private lemma smoothSpeed_isum {ι : Type*} [Fintype ι]
    {f : Vec k → ℝ} {g : ι → Vec k → ℝ}
    (hg : ∀ i, smoothSpeed_I f (g i)) :
    smoothSpeed_I f (fun y => ∑ i, g i y) := by
  classical
  unfold smoothSpeed_I
  simp only [Finset.sum_mul]
  exact integrable_finsetSum _ fun i _ => hg i

private lemma smoothSpeed_eadd {f g b : Vec k → ℝ}
    (hg : smoothSpeed_I f g) (hb : smoothSpeed_I f b) :
    smoothSpeed_E f (fun y => g y + b y) =
      smoothSpeed_E f g + smoothSpeed_E f b := by
  unfold smoothSpeed_E
  simp only [add_mul]
  exact integral_add hg hb

private lemma smoothSpeed_esub {f g b : Vec k → ℝ}
    (hg : smoothSpeed_I f g) (hb : smoothSpeed_I f b) :
    smoothSpeed_E f (fun y => g y - b y) =
      smoothSpeed_E f g - smoothSpeed_E f b := by
  unfold smoothSpeed_E
  simp only [sub_mul]
  exact integral_sub hg hb

private lemma smoothSpeed_emul (f g : Vec k → ℝ) (a : ℝ) :
    smoothSpeed_E f (fun y => a * g y) = a * smoothSpeed_E f g := by
  unfold smoothSpeed_E
  simp only [mul_assoc, integral_const_mul]

private lemma smoothSpeed_esum {ι : Type*} [Fintype ι]
    {f : Vec k → ℝ} {g : ι → Vec k → ℝ}
    (hg : ∀ i, smoothSpeed_I f (g i)) :
    smoothSpeed_E f (fun y => ∑ i, g i y) =
      ∑ i, smoothSpeed_E f (g i) := by
  classical
  unfold smoothSpeed_E
  simp only [Finset.sum_mul]
  exact integral_finsetSum _ fun i _ => hg i

private lemma smoothSpeed_econst {f : Vec k → ℝ} (hf : (∫ y, f y) = 1)
    (a : ℝ) : smoothSpeed_E f (fun _ => a) = a := by
  simp [smoothSpeed_E, integral_const_mul, hf]

private lemma smoothSpeed_enonneg {f g : Vec k → ℝ}
    (hf : ∀ y, 0 ≤ f y) (hg : ∀ y, 0 ≤ g y) :
    0 ≤ smoothSpeed_E f g :=
  integral_nonneg fun y => mul_nonneg (hg y) (hf y)

private lemma smoothSpeed_deriv_sum {ι : Type*} [Fintype ι]
    {g : ι → ℝ → ℝ} {d : ι → ℝ} {s : ℝ}
    (hg : ∀ i, HasDerivAt (g i) (d i) s) :
    HasDerivAt (fun t => ∑ i, g i t) (∑ i, d i) s := by
  classical
  suffices ∀ u : Finset ι,
      HasDerivAt (fun t => ∑ i ∈ u, g i t) (∑ i ∈ u, d i) s from
    this Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty => simpa using hasDerivAt_const s (0 : ℝ)
  | @insert i u hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hg i).add ih

private lemma smoothSpeed_deriv_sum_zero {ι : Type*} [Fintype ι]
    {g : ι → ℝ → ℝ} {s : ℝ}
    (hg : ∀ i, HasDerivAt (g i) 0 s) :
    HasDerivAt (fun t => ∑ i, g i t) 0 s := by
  simpa using (smoothSpeed_deriv_sum (d := fun _ => 0) hg)

private lemma smoothSpeed_raw_integrable
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β) (s : ℝ) :
    Integrable (fun y => expPot V (s, y)) := by
  by_contra hn
  have hz : lineMass (expPot V) s = 0 := integral_undef hn
  exact (ne_of_gt ((lineLog_smooth h).2.2 s)) hz

private lemma smoothSpeed_mass
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β) (s : ℝ) :
    (∫ y, lineFiber (expPot V) s y) = 1 := by
  have hp := (lineLog_smooth h).2.2 s
  unfold lineFiber
  rw [integral_div]
  exact div_self hp.ne'

private lemma smoothSpeed_pos
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β)
    (s : ℝ) (y : Vec k) :
    0 ≤ lineFiber (expPot V) s y :=
  (div_pos (Real.exp_pos _) ((lineLog_smooth h).2.2 s)).le

private lemma smoothSpeed_fiber_smooth
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β) (s : ℝ) :
    ContDiff ℝ ∞ (lineFiber (expPot V) s) := by
  have hv : ContDiff ℝ ∞ (fun y : Vec k => V (s, y)) :=
    h.smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun y : Vec k => (s, y)))
  unfold lineFiber expPot
  exact hv.neg.exp.div_const _

private lemma smoothSpeed_tilt
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β)
    (a : ℝ) (i : Fin k) :
    SmoothPotential (fun z => V z - a * z.2 i) α β := by
  have he (z w : ℝ × Vec k) :
      iteratedDeriv 2 (fun t : ℝ => V (z + t • w) - a * (z + t • w).2 i) 0 =
        iteratedDeriv 2 (fun t : ℝ => V (z + t • w)) 0 := by
    let u := fun t : ℝ => V (z + t • w)
    have hu : ContDiff ℝ ∞ u :=
      h.smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => z + t • w))
    have hu' : ContDiff ℝ ∞ (deriv u) :=
      ContDiff.deriv' (hu.of_le (by simp))
    have hfirst :
        deriv (fun t : ℝ => V (z + t • w) - a * (z + t • w).2 i) =
          fun t => deriv u t - a * w.2 i := by
      funext t
      have hd : HasDerivAt (fun r : ℝ => (z + r • w).2 i) (w.2 i) t := by
        simpa using (((hasDerivAt_id' t).mul_const (w.2 i)).const_add (z.2 i))
      exact (((hu.differentiable (by simp) t).hasDerivAt).sub
        (hd.const_mul a)).deriv
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, hfirst]
    exact (((hu'.differentiable (by simp) 0).hasDerivAt).sub_const
      (a * w.2 i)).deriv
  refine ⟨h.alpha_pos, h.le, ?_, ?_, ?_⟩
  · exact h.smooth.sub (by fun_prop)
  · intro z w
    rw [he]
    exact h.lower z w
  · intro z w
    rw [he]
    exact h.upper z w

private def smoothSpeed_good (b : Vec k → ℝ) : Prop :=
  ∀ (V : ℝ × Vec k → ℝ) (α β : ℝ), SmoothPotential V α β →
    ∀ s : ℝ, Integrable (fun y => b y * expPot V (s, y))

private def smoothSpeed_poly (g : Vec k → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ ∀ b : Vec k → ℝ, Continuous b → smoothSpeed_good b →
    smoothSpeed_good (fun y => g y * b y)

private lemma smoothSpeed_poly_const (a : ℝ) :
    smoothSpeed_poly (fun _ : Vec k => a) := by
  refine ⟨contDiff_const, ?_⟩
  intro b _ hb V α β h s
  simpa only [mul_assoc] using (hb V α β h s).const_mul a

private lemma smoothSpeed_poly_coord (i : Fin k) :
    smoothSpeed_poly (fun y : Vec k => y i) := by
  refine ⟨by fun_prop, ?_⟩
  intro b hbc hb V α β h s
  let W := fun (a : ℝ) (z : ℝ × Vec k) => V z - a * z.2 i
  have hi (a : ℝ) : Integrable (fun y => b y * expPot (W a) (s, y)) :=
    hb (W a) α β (smoothSpeed_tilt h a i) s
  have hc : Continuous (fun y : Vec k => expPot V (s, y)) :=
    Real.continuous_exp.comp (h.smooth.continuous.comp
      (by fun_prop : Continuous (fun y : Vec k => (s, y)))).neg
  refine ((hi 1).norm.add (hi (-1)).norm).mono'
    (((continuous_apply i).mul hbc).mul hc).aestronglyMeasurable ?_
  filter_upwards with y
  have ha : |y i| ≤ Real.exp (y i) + Real.exp (-(y i)) := by
    have h₁ := Real.add_one_le_exp (y i)
    have h₂ := Real.add_one_le_exp (-(y i))
    rw [abs_le]
    constructor <;> linarith [Real.exp_pos (y i), Real.exp_pos (-(y i))]
  have hw₁ : expPot (W 1) (s, y) = Real.exp (y i) * expPot V (s, y) := by
    unfold expPot W
    rw [← Real.exp_add]
    congr 1
    ring
  have hw₂ : expPot (W (-1)) (s, y) = Real.exp (-(y i)) * expPot V (s, y) := by
    unfold expPot W
    rw [← Real.exp_add]
    congr 1
    ring
  have hp : 0 < expPot V (s, y) := Real.exp_pos _
  simp only [Pi.add_apply, Real.norm_eq_abs, hw₁, hw₂, abs_mul, abs_of_pos hp,
    abs_of_pos (Real.exp_pos _)]
  nlinarith only [mul_le_mul_of_nonneg_right ha
    (mul_nonneg (abs_nonneg (b y)) hp.le)]

private lemma smoothSpeed_poly_add {g b : Vec k → ℝ}
    (hg : smoothSpeed_poly g) (hb : smoothSpeed_poly b) :
    smoothSpeed_poly (fun y => g y + b y) := by
  refine ⟨hg.1.add hb.1, ?_⟩
  intro c hc hci V α β h s
  simp only [add_mul]
  exact (hg.2 c hc hci V α β h s).add (hb.2 c hc hci V α β h s)

private lemma smoothSpeed_poly_sub {g b : Vec k → ℝ}
    (hg : smoothSpeed_poly g) (hb : smoothSpeed_poly b) :
    smoothSpeed_poly (fun y => g y - b y) := by
  refine ⟨hg.1.sub hb.1, ?_⟩
  intro c hc hci V α β h s
  simp only [sub_mul]
  exact (hg.2 c hc hci V α β h s).sub (hb.2 c hc hci V α β h s)

private lemma smoothSpeed_poly_mul {g b : Vec k → ℝ}
    (hg : smoothSpeed_poly g) (hb : smoothSpeed_poly b) :
    smoothSpeed_poly (fun y => g y * b y) := by
  refine ⟨hg.1.mul hb.1, ?_⟩
  intro c hc hci
  simpa only [mul_assoc] using
    hg.2 (fun y => b y * c y) (hb.1.continuous.mul hc) (hb.2 c hc hci)

private lemma smoothSpeed_poly_sq {g : Vec k → ℝ} (hg : smoothSpeed_poly g) :
    smoothSpeed_poly (fun y => g y ^ 2) := by
  simpa only [sq] using smoothSpeed_poly_mul hg hg

private lemma smoothSpeed_poly_sum {ι : Type*} [Fintype ι]
    {g : ι → Vec k → ℝ} (hg : ∀ i, smoothSpeed_poly (g i)) :
    smoothSpeed_poly (fun y => ∑ i, g i y) := by
  classical
  suffices ∀ u : Finset ι, smoothSpeed_poly (fun y => ∑ i ∈ u, g i y) from
    this Finset.univ
  intro u
  induction u using Finset.induction_on with
  | empty => simpa using (smoothSpeed_poly_const (k := k) 0)
  | @insert i u hi ih =>
    simpa only [Finset.sum_insert hi] using smoothSpeed_poly_add (hg i) ih

private lemma smoothSpeed_poly_raw {g : Vec k → ℝ} (hg : smoothSpeed_poly g) :
    smoothSpeed_good g := by
  have h1 : smoothSpeed_good (fun _ : Vec k => 1) := by
    intro V α β h s
    simpa using smoothSpeed_raw_integrable h s
  simpa only [mul_one] using hg.2 (fun _ => 1) continuous_const h1

private lemma smoothSpeed_poly_int
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β)
    (s : ℝ) {g : Vec k → ℝ} (hg : smoothSpeed_poly g) :
    smoothSpeed_I (lineFiber (expPot V) s) g := by
  simpa only [smoothSpeed_I, lineFiber, mul_div_assoc] using
    (smoothSpeed_poly_raw hg V α β h s).div_const (lineMass (expPot V) s)

private def smoothSpeed_D (V : ℝ × Vec k → ℝ) (s : ℝ) (y : Vec k) : ℝ :=
  deriv (fun t => V (t, y)) s

private lemma smoothSpeed_D_cont
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β) (s : ℝ) :
    Continuous (smoothSpeed_D V s) := by
  have he : smoothSpeed_D V s =
      fun y : Vec k => fderiv ℝ V (s, y) (1, 0) := by
    funext y
    have hd : HasDerivAt (fun t : ℝ => (t, y)) (1, 0) s :=
      (hasDerivAt_id' s).prodMk (hasDerivAt_const s y)
    exact (((h.smooth.differentiable (by simp) (s, y)).hasFDerivAt
      ).comp_hasDerivAt s hd).deriv
  rw [he]
  have hv : ContDiff ℝ ∞ (fderiv ℝ V) := h.smooth.fderiv_right (by simp)
  exact (hv.continuous.comp
    (by fun_prop : Continuous (fun y : Vec k => (s, y)))).clm_apply continuous_const

private lemma smoothSpeed_taylor
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β)
    (y : Vec k) (a b : ℝ) :
    V (b, y) ≤ V (a, y) + smoothSpeed_D V a y * (b - a) + β * (b - a) ^ 2 := by
  let u := fun t : ℝ => V (t, y)
  have hu : ContDiff ℝ ∞ u :=
    h.smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun t : ℝ => (t, y)))
  have hu' : ContDiff ℝ ∞ (deriv u) :=
    ContDiff.deriv' (hu.of_le (by simp))
  have hd := hu.differentiable (by simp)
  have hd' := hu'.differentiable (by simp)
  have hshift (g : ℝ → ℝ) (hg : Differentiable ℝ g) (x : ℝ) :
      deriv (fun r => g (x + r)) = fun r => deriv g (x + r) := by
    funext r
    simpa only [Function.comp_def, mul_one] using
      ((hg (x + r)).hasDerivAt.comp r ((hasDerivAt_id' r).const_add x)).deriv
  have hsecond (x : ℝ) : deriv (deriv u) x ≤ β := by
    have hh := h.upper (x, y) (1, 0)
    have he : (fun r : ℝ => V ((x, y) + r • ((1 : ℝ), (0 : Vec k)))) =
        fun r => u (x + r) := by
      funext r
      simp [u, Prod.mk_add_mk]
    rw [he] at hh
    simp only [iteratedDeriv_succ, iteratedDeriv_zero, hshift u hd x,
      hshift (deriv u) hd' x, add_zero] at hh
    simpa [sqNorm] using hh
  have hinc (x z : ℝ) (hxz : x < z) :
      deriv u z - deriv u x ≤ β * (z - x) := by
    obtain ⟨c, _, hc⟩ := exists_deriv_eq_slope (deriv u) hxz
      hu'.continuous.continuousOn hd'.differentiableOn
    have hl := hsecond c
    rw [hc] at hl
    exact (div_le_iff₀ (sub_pos.mpr hxz)).mp hl
  have hβ := h.alpha_pos.trans_le h.le
  change u b ≤ u a + deriv u a * (b - a) + β * (b - a) ^ 2
  rcases lt_trichotomy a b with hab | hab | hab
  · obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope u hab
      hu.continuous.continuousOn hd.differentiableOn
    have he' := (eq_div_iff (sub_pos.mpr hab).ne').mp he
    have hi : deriv u c - deriv u a ≤ β * (b - a) :=
      (hinc a c hc.1).trans
        (mul_le_mul_of_nonneg_left (by linarith [hc.2]) hβ.le)
    nlinarith only [he', mul_le_mul_of_nonneg_right hi (sub_pos.mpr hab).le]
  · subst b
    simp
  · obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope u hab
      hu.continuous.continuousOn hd.differentiableOn
    have he' := (eq_div_iff (sub_pos.mpr hab).ne').mp he
    have hi : deriv u a - deriv u c ≤ β * (a - b) :=
      (hinc c a hc.2).trans
        (mul_le_mul_of_nonneg_left (by linarith [hc.1]) hβ.le)
    nlinarith only [he', mul_le_mul_of_nonneg_right hi (sub_pos.mpr hab).le]

private def smoothSpeed_major (V : ℝ × Vec k → ℝ) (β s : ℝ) (y : Vec k) : ℝ :=
  Real.exp (16 * β) * (expPot V (s - 3, y) + expPot V (s + 3, y))

private lemma smoothSpeed_major_bound
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β)
    (s : ℝ) (y : Vec k) (t : ℝ) (ht : t ∈ Metric.ball s 1) :
    (1 + |smoothSpeed_D V t y| + smoothSpeed_D V t y ^ 2) * expPot V (t, y) ≤
      smoothSpeed_major V β s y := by
  let d := smoothSpeed_D V t y
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht
  have hβ := (h.alpha_pos.trans_le h.le).le
  have haux : ∃ r : ℝ, (r = s - 3 ∨ r = s + 3) ∧
      V (r, y) ≤ V (t, y) - 2 * |d| + 16 * β := by
    by_cases hd : 0 ≤ d
    · refine ⟨s - 3, Or.inl rfl, ?_⟩
      rw [abs_of_nonneg hd]
      have htay := smoothSpeed_taylor h y t (s - 3)
      change V (s - 3, y) ≤ V (t, y) + d * (s - 3 - t) +
        β * (s - 3 - t) ^ 2 at htay
      have hs : (s - 3 - t) ^ 2 ≤ 16 := by
        nlinarith [ht.1, ht.2]
      have hm := mul_le_mul_of_nonneg_left
        (show s - 3 - t ≤ -2 by linarith [ht.1]) hd
      nlinarith only [htay, hm, mul_le_mul_of_nonneg_left hs hβ]
    · have hd' : d ≤ 0 := le_of_not_ge hd
      refine ⟨s + 3, Or.inr rfl, ?_⟩
      rw [abs_of_nonpos hd']
      have htay := smoothSpeed_taylor h y t (s + 3)
      change V (s + 3, y) ≤ V (t, y) + d * (s + 3 - t) +
        β * (s + 3 - t) ^ 2 at htay
      have hs : (s + 3 - t) ^ 2 ≤ 16 := by
        nlinarith [ht.1, ht.2]
      have hm := mul_le_mul_of_nonpos_left
        (show (2 : ℝ) ≤ s + 3 - t by linarith [ht.2]) hd'
      nlinarith only [htay, hm, mul_le_mul_of_nonneg_left hs hβ]
  obtain ⟨r, hr, hr'⟩ := haux
  have he : 1 + |d| + d ^ 2 ≤ Real.exp (2 * |d|) := by
    rw [two_mul, Real.exp_add]
    have hh : 1 + |d| ≤ Real.exp |d| := by
      linarith [Real.add_one_le_exp |d|]
    have hh' := mul_self_le_mul_self (by positivity : 0 ≤ 1 + |d|) hh
    nlinarith [sq_abs d, abs_nonneg d]
  have hp : 0 ≤ expPot V (t, y) := (Real.exp_pos _).le
  calc
    _ ≤ Real.exp (2 * |d|) * expPot V (t, y) :=
      mul_le_mul_of_nonneg_right he hp
    _ ≤ Real.exp (16 * β) * expPot V (r, y) := by
      unfold expPot
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      linarith
    _ ≤ smoothSpeed_major V β s y := by
      unfold smoothSpeed_major
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      rcases hr with rfl | rfl
      · exact le_add_of_nonneg_right (Real.exp_pos _).le
      · exact le_add_of_nonneg_left (Real.exp_pos _).le

private lemma smoothSpeed_major_int
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β)
    (s : ℝ) {g : Vec k → ℝ} (hg : smoothSpeed_poly g) :
    Integrable (fun y => |g y| * smoothSpeed_major V β s y) := by
  have hi := smoothSpeed_poly_raw hg
  have hi' (t : ℝ) : Integrable (fun y => |g y| * expPot V (t, y)) := by
    simpa only [Real.norm_eq_abs, abs_mul, expPot, abs_of_pos (Real.exp_pos _)]
      using (hi V α β h t).norm
  have hh := ((hi' (s - 3)).add (hi' (s + 3))).const_mul (Real.exp (16 * β))
  convert hh using 1
  funext y
  simp only [smoothSpeed_major, Pi.add_apply]
  ring

private lemma smoothSpeed_diff_int
    {F F' : ℝ → Vec k → ℝ} {s : ℝ} {B : Vec k → ℝ}
    (hc : ∀ t, Continuous (F t))
    (hi : Integrable (F s))
    (hc' : Continuous (F' s))
    (hb : ∀ y t, t ∈ Metric.ball s 1 → ‖F' t y‖ ≤ B y)
    (hB : Integrable B)
    (hd : ∀ y t, HasDerivAt (fun r => F r y) (F' t y) t) :
    Integrable (F' s) ∧
      HasDerivAt (fun t => ∫ y, F t y) (∫ y, F' s y) s := by
  exact hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := B)
    (Metric.ball_mem_nhds s (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun t => (hc t).aestronglyMeasurable)
    hi hc'.aestronglyMeasurable
    (Eventually.of_forall hb) hB
    (Eventually.of_forall fun y t _ => hd y t)

private lemma smoothSpeed_raw_deriv
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β)
    (s : ℝ) {g : Vec k → ℝ} (hg : smoothSpeed_poly g) :
    Integrable (fun y => g y * smoothSpeed_D V s y * expPot V (s, y)) ∧
      HasDerivAt (fun t => ∫ y, g y * expPot V (t, y))
        (-(∫ y, g y * smoothSpeed_D V s y * expPot V (s, y))) s := by
  let F := fun (t : ℝ) (y : Vec k) => g y * expPot V (t, y)
  let F' := fun (t : ℝ) (y : Vec k) =>
    -(g y * smoothSpeed_D V t y * expPot V (t, y))
  have hc (t : ℝ) : Continuous (fun y : Vec k => expPot V (t, y)) :=
    Real.continuous_exp.comp (h.smooth.continuous.comp
      (by fun_prop : Continuous (fun y : Vec k => (t, y)))).neg
  have hd (y : Vec k) (t : ℝ) : HasDerivAt (fun r => F r y) (F' t y) t := by
    have hu : ContDiff ℝ ∞ (fun r : ℝ => V (r, y)) :=
      h.smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun r : ℝ => (r, y)))
    have hv := (hu.differentiable (by simp) t).hasDerivAt
    convert (hv.neg.exp.const_mul (g y)) using 1 <;>
      simp only [F, F', expPot, smoothSpeed_D, Pi.neg_apply] <;> ring
  have hb (y : Vec k) (t : ℝ) (ht : t ∈ Metric.ball s 1) :
      ‖F' t y‖ ≤ |g y| * smoothSpeed_major V β s y := by
    have hp : 0 < expPot V (t, y) := Real.exp_pos _
    have hh : |smoothSpeed_D V t y| * expPot V (t, y) ≤
        smoothSpeed_major V β s y :=
      (mul_le_mul_of_nonneg_right
        (by nlinarith [sq_nonneg (smoothSpeed_D V t y)] :
          |smoothSpeed_D V t y| ≤ 1 + |smoothSpeed_D V t y| +
            smoothSpeed_D V t y ^ 2) hp.le).trans
        (smoothSpeed_major_bound h s y t ht)
    simp only [F', Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos hp, mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
  have hh := smoothSpeed_diff_int (F := F) (F' := F') (s := s)
    (B := fun y => |g y| * smoothSpeed_major V β s y)
    (fun t => hg.1.continuous.mul (hc t))
    (smoothSpeed_poly_raw hg V α β h s)
    (((hg.1.continuous.mul (smoothSpeed_D_cont h s)).mul (hc s)).neg)
    hb (smoothSpeed_major_int h s hg) hd
  constructor
  · have hneg : Integrable (fun y => -F' s y) := hh.1.neg
    simpa only [F', neg_neg] using hneg
  · simpa only [F, F', integral_neg] using hh.2

private lemma smoothSpeed_D_sq_int
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β) (s : ℝ) :
    smoothSpeed_I (lineFiber (expPot V) s) (fun y => smoothSpeed_D V s y ^ 2) := by
  have hm : Integrable (smoothSpeed_major V β s) := by
    simpa using smoothSpeed_major_int h s (smoothSpeed_poly_const (k := k) 1)
  have hc : Continuous (fun y : Vec k => expPot V (s, y)) :=
    Real.continuous_exp.comp (h.smooth.continuous.comp
      (by fun_prop : Continuous (fun y : Vec k => (s, y)))).neg
  have hi : Integrable (fun y => smoothSpeed_D V s y ^ 2 * expPot V (s, y)) := by
    refine hm.mono' (((smoothSpeed_D_cont h s).pow 2).mul hc).aestronglyMeasurable ?_
    filter_upwards with y
    have hp : 0 < expPot V (s, y) := Real.exp_pos _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hp.le)]
    exact (mul_le_mul_of_nonneg_right
      (by linarith [abs_nonneg (smoothSpeed_D V s y)] :
        smoothSpeed_D V s y ^ 2 ≤
          1 + |smoothSpeed_D V s y| + smoothSpeed_D V s y ^ 2) hp.le).trans
      (smoothSpeed_major_bound h s y s (Metric.mem_ball_self (by norm_num)))
  simpa only [smoothSpeed_I, lineFiber, mul_div_assoc] using
    hi.div_const (lineMass (expPot V) s)

private lemma smoothSpeed_E_div (V : ℝ × Vec k → ℝ) (s : ℝ) (g : Vec k → ℝ) :
    smoothSpeed_E (lineFiber (expPot V) s) g =
      (∫ y, g y * expPot V (s, y)) / lineMass (expPot V) s := by
  unfold smoothSpeed_E lineFiber
  simp only [← mul_div_assoc, integral_div]

private lemma smoothSpeed_expect_deriv
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β)
    (s : ℝ) {g : Vec k → ℝ} (hg : smoothSpeed_poly g) :
    smoothSpeed_I (lineFiber (expPot V) s) (fun y => g y * forcing V s y) ∧
    HasDerivAt (fun t => smoothSpeed_E (lineFiber (expPot V) t) g)
      (-smoothSpeed_E (lineFiber (expPot V) s) (fun y => g y * forcing V s y)) s := by
  let f := lineFiber (expPot V) s
  let d := smoothSpeed_D V s
  let m := smoothSpeed_E f d
  have he : (fun y => g y * forcing V s y) =
      fun y => g y * d y - m * g y := by
    funext y
    change g y * (d y - m) = _
    ring
  have hr := smoothSpeed_raw_deriv h s hg
  have hi : smoothSpeed_I f (fun y => g y * d y) := by
    simpa only [smoothSpeed_I, f, d, lineFiber, mul_div_assoc] using
      hr.1.div_const (lineMass (expPot V) s)
  have hgi : smoothSpeed_I f g := smoothSpeed_poly_int h s hg
  rw [he]
  refine ⟨smoothSpeed_isub hi (smoothSpeed_imul hgi m), ?_⟩
  have hmass : HasDerivAt (lineMass (expPot V))
      (-(∫ y, d y * expPot V (s, y))) s := by
    change HasDerivAt (fun t => ∫ y, expPot V (t, y))
      (-(∫ y, d y * expPot V (s, y))) s
    simpa only [d, one_mul] using
      (smoothSpeed_raw_deriv h s (smoothSpeed_poly_const (k := k) 1)).2
  have hp := (lineLog_smooth h).2.2 s
  have hd := hr.2.div hmass hp.ne'
  have hfun : (fun t => smoothSpeed_E (lineFiber (expPot V) t) g) =
      fun t => (∫ y, g y * expPot V (t, y)) / lineMass (expPot V) t :=
    funext fun t => smoothSpeed_E_div V t g
  rw [hfun, smoothSpeed_esub hi (smoothSpeed_imul hgi m),
    smoothSpeed_emul]
  convert hd using 1
  unfold m f d
  rw [smoothSpeed_E_div, smoothSpeed_E_div, smoothSpeed_E_div]
  field_simp
  <;> ring

private def smoothSpeed_X (m : Vec k) (i : Fin k) (y : Vec k) : ℝ :=
  y i - m i

private def smoothSpeed_row (H : Mat k) (m : Vec k) (i : Fin k) (y : Vec k) : ℝ :=
  ∑ j, H i j * smoothSpeed_X m j y

private def smoothSpeed_quad (H : Mat k) (m : Vec k) (y : Vec k) : ℝ :=
  ∑ i, ∑ j, H i j * (smoothSpeed_X m i y * smoothSpeed_X m j y)

private lemma smoothSpeed_X_poly (m : Vec k) (i : Fin k) :
    smoothSpeed_poly (smoothSpeed_X m i) :=
  smoothSpeed_poly_sub (smoothSpeed_poly_coord i) (smoothSpeed_poly_const (m i))

private lemma smoothSpeed_row_poly (H : Mat k) (m : Vec k) (i : Fin k) :
    smoothSpeed_poly (smoothSpeed_row H m i) := by
  unfold smoothSpeed_row
  exact smoothSpeed_poly_sum fun j =>
    smoothSpeed_poly_mul (smoothSpeed_poly_const _) (smoothSpeed_X_poly m j)

private lemma smoothSpeed_quad_poly (H : Mat k) (m : Vec k) :
    smoothSpeed_poly (smoothSpeed_quad H m) := by
  unfold smoothSpeed_quad
  exact smoothSpeed_poly_sum fun i => smoothSpeed_poly_sum fun j =>
    smoothSpeed_poly_mul (smoothSpeed_poly_const _)
      (smoothSpeed_poly_mul (smoothSpeed_X_poly m i) (smoothSpeed_X_poly m j))

private lemma smoothSpeed_X_zero
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β)
    (s : ℝ) (i : Fin k) :
    smoothSpeed_E (lineFiber (expPot V) s)
      (smoothSpeed_X (mean (lineFiber (expPot V) s)) i) = 0 := by
  let f := lineFiber (expPot V) s
  change smoothSpeed_E f (fun y => y i - mean f i) = 0
  rw [smoothSpeed_esub (smoothSpeed_poly_int h s (smoothSpeed_poly_coord i))
    (smoothSpeed_poly_int h s (smoothSpeed_poly_const (mean f i))),
    smoothSpeed_econst (smoothSpeed_mass h s)]
  exact sub_self _

private lemma smoothSpeed_row_zero
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β)
    (s : ℝ) (H : Mat k) (i : Fin k) :
    smoothSpeed_E (lineFiber (expPot V) s)
      (smoothSpeed_row H (mean (lineFiber (expPot V) s)) i) = 0 := by
  let f := lineFiber (expPot V) s
  let m := mean f
  unfold smoothSpeed_row
  rw [smoothSpeed_esum (g := fun j y => H i j * smoothSpeed_X m j y)
    (fun j => smoothSpeed_imul
      (smoothSpeed_poly_int h s (smoothSpeed_X_poly m j)) (H i j))]
  apply Finset.sum_eq_zero
  intro j _
  rw [smoothSpeed_emul, smoothSpeed_X_zero h s j, mul_zero]

private lemma smoothSpeed_cov_shift
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β)
    (s : ℝ) (m : Vec k) (i j : Fin k) :
    smoothSpeed_E (lineFiber (expPot V) s)
      (fun y => smoothSpeed_X m i y * smoothSpeed_X m j y) =
    cov (lineFiber (expPot V) s) i j +
      (mean (lineFiber (expPot V) s) i - m i) *
      (mean (lineFiber (expPot V) s) j - m j) := by
  let f := lineFiber (expPot V) s
  let X := smoothSpeed_X (mean f)
  let a := mean f i - m i
  let b := mean f j - m j
  have hi : smoothSpeed_I f (X i) :=
    smoothSpeed_poly_int h s (smoothSpeed_X_poly _ _)
  have hj : smoothSpeed_I f (X j) :=
    smoothSpeed_poly_int h s (smoothSpeed_X_poly _ _)
  have hij : smoothSpeed_I f (fun y => X i y * X j y) :=
    smoothSpeed_poly_int h s (smoothSpeed_poly_mul
      (smoothSpeed_X_poly _ _) (smoothSpeed_X_poly _ _))
  have hc : smoothSpeed_I f (fun _ => a * b) :=
    smoothSpeed_poly_int h s (smoothSpeed_poly_const _)
  have he : (fun y => smoothSpeed_X m i y * smoothSpeed_X m j y) =
      fun y => X i y * X j y + a * X j y + b * X i y + a * b := by
    funext y
    unfold X a b smoothSpeed_X
    ring
  rw [he,
    smoothSpeed_eadd (smoothSpeed_iadd (smoothSpeed_iadd hij
      (smoothSpeed_imul hj a)) (smoothSpeed_imul hi b)) hc,
    smoothSpeed_eadd (smoothSpeed_iadd hij (smoothSpeed_imul hj a))
      (smoothSpeed_imul hi b),
    smoothSpeed_eadd hij (smoothSpeed_imul hj a),
    smoothSpeed_emul, smoothSpeed_emul, smoothSpeed_econst (smoothSpeed_mass h s)]
  have hz₁ : smoothSpeed_E f (X i) = 0 := smoothSpeed_X_zero h s i
  have hz₂ : smoothSpeed_E f (X j) = 0 := smoothSpeed_X_zero h s j
  rw [hz₁, hz₂, mul_zero, mul_zero, add_zero, add_zero]
  rfl

private lemma smoothSpeed_quad_shift
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β)
    (s : ℝ) (H : Mat k) (m : Vec k) :
    smoothSpeed_E (lineFiber (expPot V) s) (smoothSpeed_quad H m) =
      (∑ i, ∑ j, H i j * cov (lineFiber (expPot V) s) i j) +
      ∑ i, ∑ j, H i j * ((mean (lineFiber (expPot V) s) i - m i) *
        (mean (lineFiber (expPot V) s) j - m j)) := by
  let f := lineFiber (expPot V) s
  let g := fun (i j : Fin k) (y : Vec k) =>
    H i j * (smoothSpeed_X m i y * smoothSpeed_X m j y)
  have hi (i j : Fin k) : smoothSpeed_I f (g i j) :=
    smoothSpeed_imul (smoothSpeed_poly_int h s
      (smoothSpeed_poly_mul (smoothSpeed_X_poly m i) (smoothSpeed_X_poly m j))) _
  change smoothSpeed_E f (fun y => ∑ i, ∑ j, g i j y) = _
  rw [smoothSpeed_esum (g := fun i y => ∑ j, g i j y)
    (fun i => smoothSpeed_isum (hi i)), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [smoothSpeed_esum (hi i), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  unfold g
  rw [smoothSpeed_emul, smoothSpeed_cov_shift h s m i j, mul_add]

private lemma smoothSpeed_cov_deriv
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β)
    (s : ℝ) (H : Mat k) :
    HasDerivAt (fun t => ∑ i, ∑ j, H i j * cov (lineFiber (expPot V) t) i j)
      (-smoothSpeed_E (lineFiber (expPot V) s)
        (fun y => smoothSpeed_quad H (mean (lineFiber (expPot V) s)) y *
          forcing V s y)) s := by
  let f := fun t => lineFiber (expPot V) t
  let m := mean (f s)
  let a := fun (i : Fin k) (t : ℝ) => mean (f t) i - m i
  have hd (i : Fin k) : DifferentiableAt ℝ (a i) s := by
    have hh := (smoothSpeed_expect_deriv h s (smoothSpeed_poly_coord i)).2
    exact hh.differentiableAt.sub_const (m i)
  have hz (i : Fin k) : a i s = 0 := sub_self _
  have hc : HasDerivAt
      (fun t => ∑ i, ∑ j, H i j * (a i t * a j t)) 0 s := by
    apply smoothSpeed_deriv_sum_zero
    intro i
    apply smoothSpeed_deriv_sum_zero
    intro j
    have hp := (((hd i).hasDerivAt.mul (hd j).hasDerivAt).const_mul (H i j))
    simp only [Pi.mul_apply, hz, mul_zero, zero_mul, add_zero] at hp
    exact hp
  have he : (fun t => ∑ i, ∑ j, H i j * cov (f t) i j) =
      fun t => smoothSpeed_E (f t) (smoothSpeed_quad H m) -
        ∑ i, ∑ j, H i j * (a i t * a j t) := by
    funext t
    rw [smoothSpeed_quad_shift h t H m]
    exact (add_sub_cancel_right _ _).symm
  change HasDerivAt (fun t => ∑ i, ∑ j, H i j * cov (f t) i j) _ s
  rw [he]
  have hd' := (smoothSpeed_expect_deriv h s (smoothSpeed_quad_poly H m)).2.sub hc
  rw [sub_zero] at hd'
  exact hd'

private lemma smoothSpeed_symm {H : Mat k} (hH : H.IsSymm) (i j : Fin k) :
    H j i = H i j := by
  exact congrArg (fun A : Mat k => A i j) hH

private lemma smoothSpeed_trace
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β)
    (s : ℝ) (H : Mat k) (hH : H.IsSymm) :
    smoothSpeed_E (lineFiber (expPot V) s)
      (fun y => ∑ i, smoothSpeed_row H (mean (lineFiber (expPot V) s)) i y ^ 2) =
    (H * cov (lineFiber (expPot V) s) * H).trace := by
  let f := lineFiber (expPot V) s
  let m := mean f
  let X := smoothSpeed_X m
  have hr (i : Fin k) : smoothSpeed_I f (fun y => smoothSpeed_row H m i y ^ 2) :=
    smoothSpeed_poly_int h s (smoothSpeed_poly_sq (smoothSpeed_row_poly H m i))
  rw [smoothSpeed_esum hr]
  unfold Matrix.trace
  apply Finset.sum_congr rfl
  intro i _
  let g := fun (j l : Fin k) (y : Vec k) =>
    (H i j * H i l) * (X j y * X l y)
  have hg (j l : Fin k) : smoothSpeed_I f (g j l) :=
    smoothSpeed_imul (smoothSpeed_poly_int h s
      (smoothSpeed_poly_mul (smoothSpeed_X_poly m j) (smoothSpeed_X_poly m l))) _
  have he : (fun y => smoothSpeed_row H m i y ^ 2) =
      fun y => ∑ j, ∑ l, g j l y := by
    funext y
    unfold smoothSpeed_row
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro l _
    unfold g X
    ring
  rw [he, smoothSpeed_esum (g := fun j y => ∑ l, g j l y)
    (fun j => smoothSpeed_isum (hg j))]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [smoothSpeed_esum (hg j)]
  apply Finset.sum_congr rfl
  intro l _
  unfold g
  rw [smoothSpeed_emul, smoothSpeed_symm hH i l]
  have hc : smoothSpeed_E f (fun y => X j y * X l y) = cov f j l := rfl
  rw [hc]
  ring

private lemma smoothSpeed_line_deriv {g : Vec k → ℝ}
    (hg : ContDiff ℝ ∞ g) (y v : Vec k) (t : ℝ) :
    HasDerivAt (fun r : ℝ => g (y + r • v))
      (fderiv ℝ g (y + t • v) v) t := by
  have hl : HasDerivAt (fun r : ℝ => y + r • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add y)
  exact ((hg.differentiable (by simp) (y + t • v)).hasFDerivAt
    ).comp_hasDerivAt t hl

private lemma smoothSpeed_partial {g : Vec k → ℝ}
    (hg : ContDiff ℝ ∞ g) (i : Fin k) (y : Vec k) :
    HasDerivAt (fun r : ℝ => g (y + r • Pi.single i 1)) (pder i g y) 0 := by
  simpa only [zero_smul, add_zero, pder] using
    smoothSpeed_line_deriv hg y (Pi.single i 1) 0

private lemma smoothSpeed_pder_smooth {q : Vec k → ℝ}
    (hq : ContDiff ℝ ∞ q) (i : Fin k) :
    ContDiff ℝ ∞ (pder i q) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ q) := hq.fderiv_right (by simp)
  exact hd.clm_apply contDiff_const

private lemma smoothSpeed_quad_partial (H : Mat k) (hH : H.IsSymm)
    (m : Vec k) (i : Fin k) (y : Vec k) :
    pder i (smoothSpeed_quad H m) y = 2 * smoothSpeed_row H m i y := by
  let e : Vec k := Pi.single i 1
  let X := smoothSpeed_X m
  have hx (j : Fin k) :
      HasDerivAt (fun t : ℝ => X j (y + t • e)) (e j) 0 := by
    simpa [X, smoothSpeed_X] using
      ((((hasDerivAt_id' (0 : ℝ)).mul_const (e j)).const_add (y j)).sub_const (m j))
  have hd : HasDerivAt (fun t : ℝ => smoothSpeed_quad H m (y + t • e))
      (∑ j, ∑ l, H j l * (e j * X l y + X j y * e l)) 0 := by
    unfold smoothSpeed_quad
    apply smoothSpeed_deriv_sum
    intro j
    apply smoothSpeed_deriv_sum
    intro l
    have hp := ((hx j).mul (hx l)).const_mul (H j l)
    simp only [Pi.mul_apply, zero_smul, add_zero] at hp
    exact hp
  have hp := (smoothSpeed_partial (smoothSpeed_quad_poly H m).1 i y).unique hd
  rw [hp]
  simp only [mul_add, Finset.sum_add_distrib]
  have h₁ : (∑ j, ∑ l, H j l * (e j * X l y)) =
      smoothSpeed_row H m i y := by
    rw [Finset.sum_comm]
    unfold smoothSpeed_row
    apply Finset.sum_congr rfl
    intro l _
    simp [e, X, Pi.single_apply, ite_mul, mul_ite]
  have h₂ : (∑ j, ∑ l, H j l * (X j y * e l)) =
      smoothSpeed_row H m i y := by
    unfold smoothSpeed_row
    apply Finset.sum_congr rfl
    intro j _
    simp only [e, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp [X, smoothSpeed_symm hH i j]
  rw [h₁, h₂]
  ring

private lemma smoothSpeed_support {q g : Vec k → ℝ}
    (hz : ∀ y, y ∉ tsupport q → g y = 0) :
    tsupport g ⊆ tsupport q := by
  apply closure_minimal _ (isClosed_tsupport q)
  intro y hy
  by_contra hn
  exact hy (hz y hn)

private lemma smoothSpeed_compact {q g : Vec k → ℝ}
    (hc : HasCompactSupport q) (hz : ∀ y, y ∉ tsupport q → g y = 0) :
    HasCompactSupport g := by
  exact (show IsCompact (tsupport q) from hc).of_isClosed_subset
    (isClosed_tsupport g) (smoothSpeed_support hz)

private lemma smoothSpeed_pder_off {q : Vec k → ℝ} (i : Fin k)
    (y : Vec k) (hy : y ∉ tsupport q) : pder i q y = 0 := by
  have he : q =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [(isClosed_tsupport q).isOpen_compl.mem_nhds hy] with z hz
    by_contra hn
    exact hz (subset_closure (show z ∈ Function.support q from hn))
  unfold pder
  rw [he.fderiv_eq]
  simp

private lemma smoothSpeed_pder_compact {q : Vec k → ℝ}
    (hc : HasCompactSupport q) (i : Fin k) :
    HasCompactSupport (pder i q) :=
  smoothSpeed_compact hc (smoothSpeed_pder_off i)

private lemma smoothSpeed_compact_int {f g : Vec k → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hc : HasCompactSupport g) :
    smoothSpeed_I f g := by
  apply (hg.mul hf).integrable_of_hasCompactSupport
  apply smoothSpeed_compact hc
  intro y hy
  have hz : g y = 0 := by
    by_contra hn
    exact hy (subset_closure (show y ∈ Function.support g from hn))
  simp [hz]

private lemma smoothSpeed_partial_integral {g : Vec k → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (i : Fin k) :
    (∫ y, pder i g y) = 0 := by
  let e : Vec k := Pi.single i 1
  let F := fun (t : ℝ) (y : Vec k) => g (y + t • e)
  let F' := fun (t : ℝ) (y : Vec k) => pder i g (y + t • e)
  let K := (fun p : Vec k × ℝ => p.1 - p.2 • e) ''
    (tsupport g ×ˢ Icc (-1 : ℝ) 1)
  have hK : IsCompact K :=
    ((show IsCompact (tsupport g) from hc).prod isCompact_Icc).image
      (by fun_prop)
  have hp := (smoothSpeed_pder_smooth hg i).continuous
  obtain ⟨M, hM⟩ := (show IsCompact (tsupport g) from hc
    ).exists_bound_of_continuousOn hp.continuousOn
  let B := K.indicator (fun _ : Vec k => max M 0)
  have hB : Integrable B := by
    have hconst : IntegrableOn (fun _ : Vec k => max M 0) K :=
      integrableOn_const hK.measure_lt_top.ne
    exact (integrable_indicator_iff hK.measurableSet).2 hconst
  have hb (y : Vec k) (t : ℝ) (ht : t ∈ Metric.ball (0 : ℝ) 1) :
      ‖F' t y‖ ≤ B y := by
    by_cases hx : y + t • e ∈ tsupport g
    · have ht' : t ∈ Icc (-1 : ℝ) 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
        exact ⟨ht.1.le, ht.2.le⟩
      have hy : y ∈ K := ⟨(y + t • e, t), ⟨hx, ht'⟩, by simp⟩
      unfold B F'
      rw [Set.indicator_of_mem hy]
      exact (hM _ hx).trans (le_max_left _ _)
    · have hz : F' t y = 0 := smoothSpeed_pder_off i _ hx
      rw [hz, norm_zero]
      unfold B
      by_cases hy : y ∈ K
      · rw [Set.indicator_of_mem hy]
        exact le_max_right _ _
      · simp [hy]
  have hF (t : ℝ) : Continuous (F t) :=
    hg.continuous.comp (by fun_prop : Continuous (fun y : Vec k => y + t • e))
  have hF' : Continuous (F' 0) :=
    hp.comp (by fun_prop : Continuous (fun y : Vec k => y + (0 : ℝ) • e))
  have hI : Integrable (F 0) := by
    simpa [F] using hg.continuous.integrable_of_hasCompactSupport hc
  have hd (y : Vec k) (t : ℝ) : HasDerivAt (fun r => F r y) (F' t y) t :=
    smoothSpeed_line_deriv hg y e t
  have hder := (smoothSpeed_diff_int hF hI hF' hb hB hd).2
  have he : (fun t => ∫ y, F t y) = fun _ : ℝ => ∫ y, g y := by
    funext t
    simp [F, integral_add_right_eq_self]
  rw [he] at hder
  simpa [F'] using hder.unique (hasDerivAt_const (0 : ℝ) (∫ y, g y))

private def smoothSpeed_vel (f q : Vec k → ℝ) (i : Fin k) (y : Vec k) : ℝ :=
  pder i q y - smoothSpeed_E f (pder i q)

private lemma smoothSpeed_vel_sq_int
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β)
    (s : ℝ) {q : Vec k → ℝ} (hq : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) (i : Fin k) :
    smoothSpeed_I (lineFiber (expPot V) s)
      (fun y => smoothSpeed_vel (lineFiber (expPot V) s) q i y ^ 2) := by
  let f := lineFiber (expPot V) s
  let a := smoothSpeed_E f (pder i q)
  let b := fun y => (pder i q y - a) ^ 2 - a ^ 2
  have hb : Continuous b :=
    (((smoothSpeed_pder_smooth hq i).continuous.sub continuous_const).pow 2
      ).sub continuous_const
  have hbc : HasCompactSupport b := by
    apply smoothSpeed_compact hc
    intro y hy
    simp [b, smoothSpeed_pder_off i y hy]
  have hi := smoothSpeed_iadd
    (smoothSpeed_compact_int (smoothSpeed_fiber_smooth h s).continuous hb hbc)
    (smoothSpeed_poly_int h s (smoothSpeed_poly_const (a ^ 2)))
  simpa only [b, sub_add_cancel, smoothSpeed_vel, a, f] using hi

private lemma smoothSpeed_gen_smooth
    {U q : Vec k → ℝ} (hU : ContDiff ℝ ∞ U) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (generator U q) := by
  have h₁ (i : Fin k) := smoothSpeed_pder_smooth hU i
  have h₂ (i : Fin k) := smoothSpeed_pder_smooth hq i
  have h₃ (i : Fin k) := smoothSpeed_pder_smooth (h₂ i) i
  unfold generator
  fun_prop

private lemma smoothSpeed_gen_compact
    {U q : Vec k → ℝ} (hc : HasCompactSupport q) :
    HasCompactSupport (generator U q) := by
  apply smoothSpeed_compact hc
  intro y hy
  have h₁ (i : Fin k) : pder i q y = 0 := smoothSpeed_pder_off i y hy
  have h₂ (i : Fin k) : pder i (pder i q) y = 0 := by
    apply smoothSpeed_pder_off
    exact fun hm => hy (smoothSpeed_support (smoothSpeed_pder_off i) hm)
  simp [generator, h₁, h₂]

private lemma smoothSpeed_error_int
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β)
    (s : ℝ) {q : Vec k → ℝ} (hq : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) :
    smoothSpeed_I (lineFiber (expPot V) s)
      (fun y => (generator (fun w => V (s, w)) q y - forcing V s y) ^ 2) := by
  let U := fun y : Vec k => V (s, y)
  let G := generator U q
  let f := lineFiber (expPot V) s
  let D := smoothSpeed_D V s
  let a := smoothSpeed_E f D
  have hu : ContDiff ℝ ∞ U :=
    h.smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun y : Vec k => (s, y)))
  have hg : Continuous G := (smoothSpeed_gen_smooth hu hq).continuous
  have hf : Continuous f := (smoothSpeed_fiber_smooth h s).continuous
  have hD : Continuous D := smoothSpeed_D_cont h s
  have hgc : HasCompactSupport (fun y => G y ^ 2) := by
    apply smoothSpeed_compact (smoothSpeed_gen_compact (U := U) hc)
    intro y hy
    have hz : G y = 0 := by
      by_contra hn
      exact hy (subset_closure (show y ∈ Function.support G from hn))
    simp [hz]
  have hi : smoothSpeed_I f (fun y => 3 * (G y ^ 2 + D y ^ 2 + a ^ 2)) :=
    smoothSpeed_imul (smoothSpeed_iadd
      (smoothSpeed_iadd (smoothSpeed_compact_int hf (hg.pow 2) hgc)
        (smoothSpeed_D_sq_int h s))
      (smoothSpeed_poly_int h s (smoothSpeed_poly_const (a ^ 2)))) 3
  change Integrable (fun y => (G y - (D y - a)) ^ 2 * f y)
  refine hi.mono' ((((hg.sub (hD.sub continuous_const)).pow 2).mul hf
    ).aestronglyMeasurable) ?_
  filter_upwards with y
  have hp : 0 ≤ f y := smoothSpeed_pos h s y
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hp)]
  apply mul_le_mul_of_nonneg_right _ hp
  nlinarith only [sq_nonneg (G y + D y), sq_nonneg (G y - a),
    sq_nonneg (D y + a)]

private lemma smoothSpeed_parts_one
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β)
    (s : ℝ) (H : Mat k) (hH : H.IsSymm)
    {q : Vec k → ℝ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q)
    (i : Fin k) :
    let f := lineFiber (expPot V) s
    let U := fun y : Vec k => V (s, y)
    let g := smoothSpeed_quad H (mean f)
    let r := smoothSpeed_row H (mean f) i
    let b := fun y => g y * (-pder i (pder i q) y + pder i U y * pder i q y)
    let w := fun y => r y * smoothSpeed_vel f q i y
    smoothSpeed_I f b ∧ smoothSpeed_I f w ∧
      smoothSpeed_E f b = 2 * smoothSpeed_E f w := by
  let f := lineFiber (expPot V) s
  let U := fun y : Vec k => V (s, y)
  let m := mean f
  let g := smoothSpeed_quad H m
  let r := smoothSpeed_row H m i
  let p := pder i q
  let b := fun y => g y * (-pder i p y + pder i U y * p y)
  let w := fun y => r y * smoothSpeed_vel f q i y
  let T := fun y => g y * p y * f y
  have hu : ContDiff ℝ ∞ U :=
    h.smooth.comp (by fun_prop : ContDiff ℝ ∞ (fun y : Vec k => (s, y)))
  have hf : ContDiff ℝ ∞ f := smoothSpeed_fiber_smooth h s
  have hg : ContDiff ℝ ∞ g := (smoothSpeed_quad_poly H m).1
  have hr : ContDiff ℝ ∞ r := (smoothSpeed_row_poly H m i).1
  have hp : ContDiff ℝ ∞ p := smoothSpeed_pder_smooth hq i
  have hpc : HasCompactSupport p := smoothSpeed_pder_compact hc i
  have hz (y : Vec k) (hy : y ∉ tsupport p) : p y = 0 := by
    by_contra hn
    exact hy (subset_closure (show y ∈ Function.support p from hn))
  have hb : Continuous b :=
    hg.continuous.mul ((smoothSpeed_pder_smooth hp i).continuous.neg.add
      ((smoothSpeed_pder_smooth hu i).continuous.mul hp.continuous))
  have hbc : HasCompactSupport b := by
    apply smoothSpeed_compact hpc
    intro y hy
    simp [b, hz y hy, smoothSpeed_pder_off i y hy]
  have hbi : smoothSpeed_I f b := smoothSpeed_compact_int hf.continuous hb hbc
  have hrpc : HasCompactSupport (fun y => r y * p y) := by
    apply smoothSpeed_compact hpc
    intro y hy
    simp [hz y hy]
  have hrpi : smoothSpeed_I f (fun y => r y * p y) :=
    smoothSpeed_compact_int hf.continuous (hr.continuous.mul hp.continuous) hrpc
  have hri : smoothSpeed_I f r := smoothSpeed_poly_int h s (smoothSpeed_row_poly H m i)
  let a := smoothSpeed_E f p
  have hw : w = fun y => r y * p y - a * r y := by
    funext y
    change r y * (p y - a) = _
    ring
  have hwi : smoothSpeed_I f w := by
    rw [hw]
    exact smoothSpeed_isub hrpi (smoothSpeed_imul hri a)
  have hwe : smoothSpeed_E f w = smoothSpeed_E f (fun y => r y * p y) := by
    rw [hw, smoothSpeed_esub hrpi (smoothSpeed_imul hri a), smoothSpeed_emul]
    have hrz : smoothSpeed_E f r = 0 := smoothSpeed_row_zero h s H i
    rw [hrz, mul_zero, sub_zero]
  have hT : ContDiff ℝ ∞ T := (hg.mul hp).mul hf
  have hTc : HasCompactSupport T := by
    apply smoothSpeed_compact hpc
    intro y hy
    simp [T, hz y hy]
  have hdf (y : Vec k) :
      pder i f y = -pder i U y * f y := by
    have hd := ((smoothSpeed_partial hu i y).neg.exp).div_const
      (lineMass (expPot V) s)
    have he := (smoothSpeed_partial hf i y).unique hd
    rw [he]
    simp only [Pi.neg_apply, zero_smul, add_zero, f, lineFiber, expPot, U]
    ring
  have hdt (y : Vec k) :
      pder i T y = 2 * (r y * p y * f y) - b y * f y := by
    have hd := ((smoothSpeed_partial hg i y).mul
      (smoothSpeed_partial hp i y)).mul (smoothSpeed_partial hf i y)
    have he := (smoothSpeed_partial hT i y).unique hd
    have hdg : pder i g y = 2 * r y := smoothSpeed_quad_partial H hH m i y
    rw [he]
    simp only [Pi.mul_apply, zero_smul, add_zero, hdg, hdf]
    unfold b
    ring
  have hzero := smoothSpeed_partial_integral hT hTc i
  have heq : pder i T = fun y => 2 * (r y * p y * f y) - b y * f y :=
    funext hdt
  rw [heq, integral_sub (hrpi.const_mul 2) hbi, integral_const_mul] at hzero
  change smoothSpeed_I f b ∧ smoothSpeed_I f w ∧ smoothSpeed_E f b = 2 * smoothSpeed_E f w
  refine ⟨hbi, hwi, ?_⟩
  rw [hwe]
  exact (sub_eq_zero.mp hzero).symm

private lemma smoothSpeed_parts
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β)
    (s : ℝ) (H : Mat k) (hH : H.IsSymm)
    {q : Vec k → ℝ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    let f := lineFiber (expPot V) s
    let U := fun y : Vec k => V (s, y)
    let g := smoothSpeed_quad H (mean f)
    let w := fun y => ∑ i, smoothSpeed_row H (mean f) i y * smoothSpeed_vel f q i y
    smoothSpeed_I f (fun y => g y * generator U q y) ∧
      smoothSpeed_E f (fun y => g y * generator U q y) = 2 * smoothSpeed_E f w := by
  let f := lineFiber (expPot V) s
  let U := fun y : Vec k => V (s, y)
  let g := smoothSpeed_quad H (mean f)
  let b := fun (i : Fin k) (y : Vec k) =>
    g y * (-pder i (pder i q) y + pder i U y * pder i q y)
  let w := fun (i : Fin k) (y : Vec k) =>
    smoothSpeed_row H (mean f) i y * smoothSpeed_vel f q i y
  have hi (i : Fin k) :
      smoothSpeed_I f (b i) ∧ smoothSpeed_I f (w i) ∧
        smoothSpeed_E f (b i) = 2 * smoothSpeed_E f (w i) :=
    smoothSpeed_parts_one h s H hH hq hc i
  have he : (fun y => g y * generator U q y) = fun y => ∑ i, b i y := by
    funext y
    unfold generator b
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  change smoothSpeed_I f (fun y => g y * generator U q y) ∧
    smoothSpeed_E f (fun y => g y * generator U q y) =
      2 * smoothSpeed_E f (fun y => ∑ i, w i y)
  rw [he]
  refine ⟨smoothSpeed_isum (fun i => (hi i).1), ?_⟩
  rw [smoothSpeed_esum (fun i => (hi i).1),
    smoothSpeed_esum (fun i => (hi i).2.1), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => (hi i).2.2

private lemma smoothSpeed_quadratic_bound {A B w : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : ∀ t : ℝ, 2 * t * w ≤ A + t ^ 2 * B) :
    |w| ≤ Real.sqrt A * Real.sqrt B := by
  have hs : w ^ 2 ≤ A * B := by
    by_cases hz : B = 0
    · subst B
      by_cases hw : w = 0
      · simp [hw]
      · have hh := h ((A + 1) / (2 * w))
        have he : 2 * ((A + 1) / (2 * w)) * w = A + 1 := by
          field_simp
        rw [he, mul_zero, add_zero] at hh
        linarith
    · have hp : 0 < B := lt_of_le_of_ne hb (Ne.symm hz)
      have hh := h (w / B)
      field_simp at hh
      nlinarith
  calc
    |w| = Real.sqrt (w ^ 2) := (Real.sqrt_sq_eq_abs w).symm
    _ ≤ Real.sqrt (A * B) := Real.sqrt_le_sqrt hs
    _ = Real.sqrt A * Real.sqrt B := Real.sqrt_mul ha B

private lemma smoothSpeed_cs {f u v w : Vec k → ℝ}
    (hf : ∀ y, 0 ≤ f y) (hu : smoothSpeed_I f u) (hv : smoothSpeed_I f v)
    (hup : ∀ y, 0 ≤ u y) (hvp : ∀ y, 0 ≤ v y)
    (hp : ∀ y (t : ℝ), 2 * t * w y ≤ u y + t ^ 2 * v y) :
    |smoothSpeed_E f w| ≤ Real.sqrt (smoothSpeed_E f u) *
      Real.sqrt (smoothSpeed_E f v) := by
  by_cases hw : smoothSpeed_I f w
  · apply smoothSpeed_quadratic_bound (smoothSpeed_enonneg hf hup)
      (smoothSpeed_enonneg hf hvp)
    intro t
    rw [← smoothSpeed_emul, ← smoothSpeed_emul,
      ← smoothSpeed_eadd hu (smoothSpeed_imul hv (t ^ 2))]
    exact integral_mono (smoothSpeed_imul hw (2 * t))
      (smoothSpeed_iadd hu (smoothSpeed_imul hv (t ^ 2)))
      (fun y => mul_le_mul_of_nonneg_right (hp y t) (hf y))
  · have hz : smoothSpeed_E f w = 0 := integral_undef hw
    rw [hz, abs_zero]
    positivity

private lemma smoothSpeed_scalar_cs {f g b : Vec k → ℝ}
    (hf : ∀ y, 0 ≤ f y)
    (hg : smoothSpeed_I f (fun y => g y ^ 2))
    (hb : smoothSpeed_I f (fun y => b y ^ 2)) :
    |smoothSpeed_E f (fun y => g y * b y)| ≤
      Real.sqrt (smoothSpeed_E f (fun y => g y ^ 2)) *
      Real.sqrt (smoothSpeed_E f (fun y => b y ^ 2)) := by
  apply smoothSpeed_cs hf hg hb (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  intro y t
  nlinarith only [sq_nonneg (g y - t * b y)]

private lemma smoothSpeed_vector_cs {f : Vec k → ℝ}
    {r v : Fin k → Vec k → ℝ} (hf : ∀ y, 0 ≤ f y)
    (hr : ∀ i, smoothSpeed_I f (fun y => r i y ^ 2))
    (hv : ∀ i, smoothSpeed_I f (fun y => v i y ^ 2)) :
    |smoothSpeed_E f (fun y => ∑ i, r i y * v i y)| ≤
      Real.sqrt (smoothSpeed_E f (fun y => ∑ i, r i y ^ 2)) *
      Real.sqrt (smoothSpeed_E f (fun y => ∑ i, v i y ^ 2)) := by
  apply smoothSpeed_cs hf (smoothSpeed_isum hr) (smoothSpeed_isum hv)
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
  intro y t
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  nlinarith only [sq_nonneg (r i y - t * v i y)]

private lemma smoothSpeed_estimate
    {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β)
    (s : ℝ) (H : Mat k) (hH : H.IsSymm)
    {q : Vec k → ℝ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q)
    {δ B : ℝ}
    (he : (∫ y, (generator (fun w => V (s, w)) q y - forcing V s y) ^ 2 *
      lineFiber (expPot V) s y) ≤ δ)
    (hv : (∫ y, (∑ i, (pder i q y - ∫ w, pder i q w * lineFiber (expPot V) s w) ^ 2) *
      lineFiber (expPot V) s y) ≤ B) :
    let f := lineFiber (expPot V) s
    let g := smoothSpeed_quad H (mean f)
    |smoothSpeed_E f (fun y => g y * forcing V s y)| ≤
      2 * Real.sqrt (H * cov f * H).trace * Real.sqrt B +
      Real.sqrt (smoothSpeed_E f (fun y => g y ^ 2)) * Real.sqrt δ := by
  let f := lineFiber (expPot V) s
  let g := smoothSpeed_quad H (mean f)
  let r := smoothSpeed_row H (mean f)
  let v := smoothSpeed_vel f q
  let G := generator (fun w => V (s, w)) q
  let F := forcing V s
  let b := fun y => G y - F y
  have hf : ∀ y, 0 ≤ f y := smoothSpeed_pos h s
  have hg : smoothSpeed_poly g := smoothSpeed_quad_poly H (mean f)
  have hparts : smoothSpeed_I f (fun y => g y * G y) ∧
      smoothSpeed_E f (fun y => g y * G y) =
        2 * smoothSpeed_E f (fun y => ∑ i, r i y * v i y) :=
    smoothSpeed_parts h s H hH hq hc
  have hr (i : Fin k) : smoothSpeed_I f (fun y => r i y ^ 2) :=
    smoothSpeed_poly_int h s (smoothSpeed_poly_sq (smoothSpeed_row_poly H (mean f) i))
  have hvi (i : Fin k) : smoothSpeed_I f (fun y => v i y ^ 2) :=
    smoothSpeed_vel_sq_int h s hq hc i
  have hvc := smoothSpeed_vector_cs (r := r) (v := v) hf hr hvi
  have htr : smoothSpeed_E f (fun y => ∑ i, r i y ^ 2) =
      (H * cov f * H).trace := smoothSpeed_trace h s H hH
  rw [htr] at hvc
  have hve : smoothSpeed_E f (fun y => ∑ i, v i y ^ 2) ≤ B := hv
  have hmain : |smoothSpeed_E f (fun y => g y * G y)| ≤
      2 * Real.sqrt (H * cov f * H).trace * Real.sqrt B := by
    rw [hparts.2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (hvc.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hve)
        (Real.sqrt_nonneg _))) (by norm_num)
  have hbi : smoothSpeed_I f (fun y => b y ^ 2) := smoothSpeed_error_int h s hq hc
  have hbe : smoothSpeed_E f (fun y => b y ^ 2) ≤ δ := he
  have herr : |smoothSpeed_E f (fun y => g y * b y)| ≤
      Real.sqrt (smoothSpeed_E f (fun y => g y ^ 2)) * Real.sqrt δ :=
    (smoothSpeed_scalar_cs (g := g) (b := b) hf
      (smoothSpeed_poly_int h s (smoothSpeed_poly_sq hg)) hbi).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hbe) (Real.sqrt_nonneg _))
  have hFi : smoothSpeed_I f (fun y => g y * F y) :=
    (smoothSpeed_expect_deriv h s hg).1
  have heq : smoothSpeed_E f (fun y => g y * F y) =
      smoothSpeed_E f (fun y => g y * G y) -
        smoothSpeed_E f (fun y => g y * b y) := by
    have hb : (fun y => g y * b y) = fun y => g y * G y - g y * F y := by
      funext y
      simp only [b, mul_sub]
    rw [hb, smoothSpeed_esub hparts.1 hFi]
    ring
  change |smoothSpeed_E f (fun y => g y * F y)| ≤ _
  rw [heq]
  refine le_trans ?_ (add_le_add hmain herr)
  simp only [← Real.norm_eq_abs]
  exact norm_sub_le _ _

private lemma smoothSpeed_limit {A B C R K T : ℝ}
    (hC : 0 ≤ C) (hR : 0 ≤ R)
    (h : ∀ δ : ℝ, 0 < δ →
      A ≤ 2 * Real.sqrt T * Real.sqrt (C * R * (K + δ)) + B * Real.sqrt δ) :
    A ≤ (2 * Real.sqrt C) * Real.sqrt (R * K) * Real.sqrt T := by
  let u := fun δ : ℝ =>
    2 * Real.sqrt T * Real.sqrt (C * R * (K + δ)) + B * Real.sqrt δ
  have hc : Continuous u := by
    unfold u
    fun_prop
  have ht : Tendsto u (𝓝[>] (0 : ℝ)) (𝓝 (u 0)) :=
    hc.continuousWithinAt
  have he : ∀ᶠ δ in 𝓝[>] (0 : ℝ), A ≤ u δ := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    exact h δ hδ
  have hh := ge_of_tendsto ht he
  unfold u at hh
  rw [add_zero, Real.sqrt_zero, mul_zero, add_zero,
    mul_assoc C R K, Real.sqrt_mul hC] at hh
  calc
    A ≤ 2 * Real.sqrt T * (Real.sqrt C * Real.sqrt (R * K)) := hh
    _ = (2 * Real.sqrt C) * Real.sqrt (R * K) * Real.sqrt T := by ring

/-- The centered speed of one test function of `y`, from the integrated Bochner identity and
the Poincaré inequality: the derivative of the mean of a centered function. -/
theorem centered_speed (hSZ : Inputs.SongZhang) : ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℕ) (V : ℝ × Vec k → ℝ) (α β : ℝ), SmoothPotential V α β →
    ∀ (s R : ℝ), 0 ≤ R → (∀ v, quad (cov (lineFiber (expPot V) s)) v ≤ R * sqNorm v) →
    ∀ (H : Mat k), H.IsSymm →
      HasDerivAt (fun t => ∑ i, ∑ j, H i j * cov (lineFiber (expPot V) t) i j)
        (deriv (fun t => ∑ i, ∑ j, H i j * cov (lineFiber (expPot V) t) i j) s) s ∧
      |deriv (fun t => ∑ i, ∑ j, H i j * cov (lineFiber (expPot V) t) i j) s| ≤
        C * Real.sqrt (R * curvature V s) *
          Real.sqrt (H * cov (lineFiber (expPot V) s) * H).trace := by
  obtain ⟨C, hC, hvel⟩ := approx_velocity hSZ
  refine ⟨2 * Real.sqrt C, by positivity, ?_⟩
  intro k V α β h s R hR hcov H hH
  have hd := smoothSpeed_cov_deriv h s H
  refine ⟨hd.differentiableAt.hasDerivAt, ?_⟩
  rw [hd.deriv, abs_neg]
  let f := lineFiber (expPot V) s
  let g := smoothSpeed_quad H (mean f)
  apply smoothSpeed_limit
    (B := Real.sqrt (smoothSpeed_E f (fun y => g y ^ 2))) hC.le hR
  intro δ hδ
  obtain ⟨q, hq, hc, he, hv⟩ := hvel k V α β h s R δ hR hδ hcov
  exact smoothSpeed_estimate h s H hH hq hc he hv

end CubeMarginal
