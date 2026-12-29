-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.SmoothMass
public import CubeMarginal.Core.SmoothGenerator
public import CubeMarginal.Core.PoincareCov

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace CubeMarginal

variable {k : ℕ}

/-- The derivative `V_s` of the potential, minus its mean on the section. -/
def forcing (V : ℝ × Vec k → ℝ) (s : ℝ) (y : Vec k) : ℝ :=
  deriv (fun t => V (t, y)) s - ∫ w, deriv (fun t => V (t, w)) s * lineFiber (expPot V) s w

private lemma smoothVelocity_section {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    SectionPotential (fun y => V (s, y)) α β := by
  refine ⟨h.alpha_pos, h.smooth.comp (contDiff_const.prodMk contDiff_id), ?_, ?_⟩
  · intro y v
    have e : (fun t : ℝ => V ((s, y) + t • ((0 : ℝ), v))) =
        (fun t : ℝ => V (s, y + t • v)) := by
      funext t
      congr 1
      ext <;> simp
    have hl := h.lower (s, y) (0, v)
    rw [e] at hl
    simpa using hl
  · intro y v
    have e : (fun t : ℝ => V ((s, y) + t • ((0 : ℝ), v))) =
        (fun t : ℝ => V (s, y + t • v)) := by
      funext t
      congr 1
      ext <;> simp
    have hu := h.upper (s, y) (0, v)
    rw [e] at hu
    simpa using hu

lemma smoothVelocity_mass_pos {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    0 < lineMass (expPot V) s :=
  (lineLog_smooth h).2.2 s

lemma smoothVelocity_exp_integrable {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    Integrable (fun y => expPot V (s, y)) := by
  by_contra hn
  have hz : lineMass (expPot V) s = 0 := integral_undef hn
  exact (smoothVelocity_mass_pos h s).ne' hz

lemma smoothVelocity_fiber_integrable {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    Integrable (lineFiber (expPot V) s) :=
  (smoothVelocity_exp_integrable h s).div_const _

lemma smoothVelocity_fiber_mass {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    (∫ y, lineFiber (expPot V) s y) = 1 := by
  simp only [lineFiber, integral_div]
  exact div_self (smoothVelocity_mass_pos h s).ne'

lemma smoothVelocity_fiber_pos {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) (y : Vec k) :
    0 < lineFiber (expPot V) s y :=
  div_pos (Real.exp_pos _) (smoothVelocity_mass_pos h s)

lemma smoothVelocity_fiber_continuous {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    Continuous (lineFiber (expPot V) s) := by
  have hu := (smoothVelocity_section h s).smooth.continuous
  exact hu.neg.rexp.div_const _

private lemma smoothVelocity_weight {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) (g : Vec k → ℝ) :
    (∫ y, g y * lineFiber (expPot V) s y) =
      (∫ y, g y * expPot V (s, y)) / lineMass (expPot V) s := by
  simp only [lineFiber, ← mul_div_assoc, integral_div]

private lemma smoothVelocity_unweight {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) (g : Vec k → ℝ)
    (hg : Integrable (fun y => g y * lineFiber (expPot V) s y)) :
    Integrable (fun y => g y * expPot V (s, y)) := by
  have hm := (smoothVelocity_mass_pos h s).ne'
  have he : (fun y => g y * expPot V (s, y)) =
      (fun y => (g y * lineFiber (expPot V) s y) * lineMass (expPot V) s) := by
    funext y
    rw [lineFiber, mul_assoc, div_mul_cancel₀ _ hm]
  rw [he]
  exact hg.mul_const _

private lemma smoothVelocity_line_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x v : E) (t : ℝ) :
    HasDerivAt (fun r : ℝ => f (x + r • v))
      (fderiv ℝ f (x + t • v) v) t := by
  have hd : HasDerivAt (fun r : ℝ => x + r • v) v t := by
    simpa using (((hasDerivAt_id' t).smul_const v).const_add x)
  exact ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t hd)

lemma smoothVelocity_pd_smooth {q : Vec k → ℝ} (hq : ContDiff ℝ ∞ q)
    (i : Fin k) : ContDiff ℝ ∞ (pder i q) := by
  unfold pder
  exact (hq.fderiv_right (by simp)).clm_apply contDiff_const

lemma smoothVelocity_pd_off {q : Vec k → ℝ} (i : Fin k) (y : Vec k)
    (hy : y ∉ tsupport q) : pder i q y = 0 := by
  have he : q =ᶠ[nhds y] (fun _ => (0 : ℝ)) := by
    filter_upwards [(isClosed_tsupport q).isOpen_compl.mem_nhds hy] with z hz
    by_contra hn
    exact hz (subset_closure (show z ∈ Function.support q from hn))
  unfold pder
  rw [he.fderiv_eq]
  simp

private lemma smoothVelocity_compact_of {q g : Vec k → ℝ}
    (hc : HasCompactSupport q) (hg : ∀ y, y ∉ tsupport q → g y = 0) :
    HasCompactSupport g := by
  have hs : Function.support g ⊆ tsupport q := by
    intro y hy
    by_contra hn
    exact hy (hg y hn)
  exact (show IsCompact (tsupport q) from hc).of_isClosed_subset
    (isClosed_tsupport g) (closure_minimal hs (isClosed_tsupport q))

lemma smoothVelocity_pd_compact {q : Vec k → ℝ}
    (hc : HasCompactSupport q) (i : Fin k) : HasCompactSupport (pder i q) :=
  smoothVelocity_compact_of hc (smoothVelocity_pd_off i)

private lemma smoothVelocity_pd_support {q : Vec k → ℝ} (i : Fin k) :
    tsupport (pder i q) ⊆ tsupport q := by
  apply closure_minimal _ (isClosed_tsupport q)
  intro y hy
  by_contra hn
  exact hy (smoothVelocity_pd_off i y hn)

lemma smoothVelocity_pd2_off {q : Vec k → ℝ} (i j : Fin k) (y : Vec k)
    (hy : y ∉ tsupport q) : pder i (pder j q) y = 0 :=
  smoothVelocity_pd_off i y (fun h => hy (smoothVelocity_pd_support j h))

private lemma smoothVelocity_integrable_compact {q g : Vec k → ℝ}
    (hc : HasCompactSupport q) (hg : Continuous g)
    (hz : ∀ y, y ∉ tsupport q → g y = 0) : Integrable g :=
  hg.integrable_of_hasCompactSupport (smoothVelocity_compact_of hc hz)

private lemma smoothVelocity_sum_integrable {ι : Type*} [Fintype ι]
    (f : ι → Vec k → ℝ) (hf : ∀ i, Integrable (f i)) :
    Integrable (fun y => ∑ i, f i y) := by
  apply integrable_finsetSum
  intro i _
  exact hf i

private lemma smoothVelocity_sum_integral {ι : Type*} [Fintype ι]
    (f : ι → Vec k → ℝ) (hf : ∀ i, Integrable (f i)) :
    (∫ y, ∑ i, f i y) = ∑ i, ∫ y, f i y := by
  apply integral_finsetSum
  intro i _
  exact hf i

private lemma smoothVelocity_grad_continuous {q : Vec k → ℝ}
    (hq : ContDiff ℝ ∞ q) : Continuous (Inputs.gradSq q) := by
  change Continuous (fun x => ∑ i, pder i q x ^ 2)
  exact continuous_finsetSum _ (fun i _ => (smoothVelocity_pd_smooth hq i).continuous.pow 2)

private lemma smoothVelocity_grad_nonneg (q : Vec k → ℝ) (y : Vec k) :
    0 ≤ Inputs.gradSq q y :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

private lemma smoothVelocity_test_bound {q : Vec k → ℝ}
    (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    ∃ B : ℝ, ∀ x, |q x| ≤ B ∧ Inputs.gradSq q x ≤ B := by
  have hg := smoothVelocity_grad_continuous hq
  have hk : IsCompact (tsupport q) := hc
  obtain ⟨B, hB⟩ := hk.exists_bound_of_continuousOn
    ((hq.continuous.abs.add hg).continuousOn)
  refine ⟨max B 0, ?_⟩
  intro x
  by_cases hx : x ∈ tsupport q
  · have hb := hB x hx
    change ‖|q x| + Inputs.gradSq q x‖ ≤ B at hb
    rw [Real.norm_eq_abs, abs_of_nonneg
      (add_nonneg (abs_nonneg _) (smoothVelocity_grad_nonneg q x))] at hb
    have h₁ := smoothVelocity_grad_nonneg q x
    have h₂ := abs_nonneg (q x)
    constructor <;> apply le_trans _ (le_max_left B 0) <;> linarith
  · have hq0 : q x = 0 := by
      by_contra hn
      exact hx (subset_closure (show x ∈ Function.support q from hn))
    have hg0 : Inputs.gradSq q x = 0 := by
      change (∑ i, pder i q x ^ 2) = 0
      simp [fun i => smoothVelocity_pd_off (q := q) i x hx]
    rw [hq0, hg0, abs_zero]
    exact ⟨le_max_right _ _, le_max_right _ _⟩

private lemma smoothVelocity_test_integrable {q f : Vec k → ℝ}
    (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q)
    (hf : Continuous f) : Integrable (fun y => q y * f y) := by
  apply smoothVelocity_integrable_compact hc (hq.continuous.mul hf)
  intro y hy
  have hz : q y = 0 := by
    by_contra hn
    exact hy (subset_closure (show y ∈ Function.support q from hn))
  simp [hz]

private lemma smoothVelocity_grad_integrable {q f : Vec k → ℝ}
    (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q)
    (hf : Continuous f) : Integrable (fun y => Inputs.gradSq q y * f y) := by
  apply smoothVelocity_integrable_compact hc ((smoothVelocity_grad_continuous hq).mul hf)
  intro y hy
  change (∑ i, pder i q y ^ 2) * f y = 0
  simp [fun i => smoothVelocity_pd_off (q := q) i y hy]

lemma smoothVelocity_center_integrable {q f : Vec k → ℝ}
    (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q)
    (hf : Continuous f) (hfi : Integrable f) (a : ℝ) :
    Integrable (fun y => (q y - a) ^ 2 * f y) := by
  have h₁ := smoothVelocity_test_integrable hq hc hf
  have h₂ : Integrable (fun y => q y ^ 2 * f y) := by
    apply smoothVelocity_integrable_compact hc ((hq.continuous.pow 2).mul hf)
    intro y hy
    have hz : q y = 0 := by
      by_contra hn
      exact hy (subset_closure (show y ∈ Function.support q from hn))
    simp [hz]
  have he : (fun y => (q y - a) ^ 2 * f y) =
      (fun y => q y ^ 2 * f y - 2 * a * (q y * f y) + a ^ 2 * f y) := by
    funext y
    ring
  rw [he]
  exact (h₂.sub (h₁.const_mul (2 * a))).add (hfi.const_mul (a ^ 2))

def smoothVelocity_a (V : ℝ × Vec k → ℝ) (s : ℝ) (y : Vec k) : ℝ :=
  fderiv ℝ V (s, y) ((1 : ℝ), (0 : Vec k))

def smoothVelocity_b (V : ℝ × Vec k → ℝ) (s : ℝ) (y : Vec k) : ℝ :=
  fderiv ℝ (fun z => fderiv ℝ V z ((1 : ℝ), (0 : Vec k)))
    (s, y) ((1 : ℝ), (0 : Vec k))

lemma smoothVelocity_deriv_a {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) (y : Vec k) :
    deriv (fun t => V (t, y)) s = smoothVelocity_a V s y := by
  have he : (fun t : ℝ => V (((0 : ℝ), y) + t • ((1 : ℝ), (0 : Vec k)))) =
      (fun t : ℝ => V (t, y)) := by
    funext t
    congr 1
    ext <;> simp
  have hd := (smoothVelocity_line_deriv h.smooth ((0 : ℝ), y)
    ((1 : ℝ), (0 : Vec k)) s).deriv
  rw [he] at hd
  have hz : ((0 : ℝ), y) + s • ((1 : ℝ), (0 : Vec k)) = (s, y) := by
    ext <;> simp
  rw [hz] at hd
  exact hd

lemma smoothVelocity_a_smooth {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    ContDiff ℝ ∞ (smoothVelocity_a V s) := by
  have hd : ContDiff ℝ ∞
      (fun z => fderiv ℝ V z ((1 : ℝ), (0 : Vec k))) :=
    (h.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  exact hd.comp (contDiff_const.prodMk contDiff_id)

private lemma smoothVelocity_b_smooth {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    ContDiff ℝ ∞ (smoothVelocity_b V s) := by
  have hd : ContDiff ℝ ∞
      (fun z => fderiv ℝ V z ((1 : ℝ), (0 : Vec k))) :=
    (h.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  have hdd : ContDiff ℝ ∞
      (fun z => fderiv ℝ (fun w => fderiv ℝ V w ((1 : ℝ), (0 : Vec k)))
        z ((1 : ℝ), (0 : Vec k))) :=
    (hd.fderiv_right (by simp)).clm_apply contDiff_const
  exact hdd.comp (contDiff_const.prodMk contDiff_id)

private lemma smoothVelocity_forcing_eq {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    forcing V s = fun y => smoothVelocity_a V s y -
      ∫ w, smoothVelocity_a V s w * lineFiber (expPot V) s w := by
  funext y
  simp only [forcing, smoothVelocity_deriv_a h]

private lemma smoothVelocity_forcing_smooth {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    ContDiff ℝ ∞ (forcing V s) := by
  rw [smoothVelocity_forcing_eq h s]
  exact (smoothVelocity_a_smooth h s).sub contDiff_const

private lemma smoothVelocity_line_second
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x v : E) (t : ℝ) :
    deriv (deriv (fun r : ℝ => f (x + r • v))) t =
      fderiv ℝ (fun z => fderiv ℝ f z v) (x + t • v) v := by
  have he : deriv (fun r : ℝ => f (x + r • v)) =
      fun r : ℝ => fderiv ℝ f (x + r • v) v :=
    funext (fun r => (smoothVelocity_line_deriv hf x v r).deriv)
  rw [he]
  have hd : ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) :=
    (hf.fderiv_right (by simp)).clm_apply contDiff_const
  exact (smoothVelocity_line_deriv hd x v t).deriv

private lemma smoothVelocity_hessian_bounds {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (z w : ℝ × Vec k) :
    α * (w.1 ^ 2 + sqNorm w.2) ≤
        fderiv ℝ (fun x => fderiv ℝ V x w) z w ∧
      fderiv ℝ (fun x => fderiv ℝ V x w) z w ≤
        β * (w.1 ^ 2 + sqNorm w.2) := by
  have he : iteratedDeriv 2 (fun t : ℝ => V (z + t • w)) 0 =
      fderiv ℝ (fun x => fderiv ℝ V x w) z w := by
    rw [show 2 = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one,
      smoothVelocity_line_second h.smooth]
    simp
  exact ⟨he ▸ h.lower z w, he ▸ h.upper z w⟩

private lemma smoothVelocity_b_bounds {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) (y : Vec k) :
    α ≤ smoothVelocity_b V s y ∧ smoothVelocity_b V s y ≤ β := by
  simpa [smoothVelocity_b, sqNorm] using
    smoothVelocity_hessian_bounds h (s, y) ((1 : ℝ), (0 : Vec k))

private lemma smoothVelocity_taylor {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (z w : ℝ × Vec k) :
    0 ≤ V (z + w) - V z - fderiv ℝ V z w ∧
      V (z + w) - V z - fderiv ℝ V z w ≤ β * (w.1 ^ 2 + sqNorm w.2) := by
  let g : ℝ → ℝ := fun t => V (z + t • w)
  let D : ℝ → ℝ := fun t => fderiv ℝ V (z + t • w) w
  have hg : ∀ t, HasDerivAt g (D t) t :=
    fun t => smoothVelocity_line_deriv h.smooth z w t
  have hd : ContDiff ℝ ∞ (fun x => fderiv ℝ V x w) :=
    (h.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  have hD : ∀ t, HasDerivAt D
      (fderiv ℝ (fun x => fderiv ℝ V x w) (z + t • w) w) t :=
    fun t => smoothVelocity_line_deriv hd z w t
  have hgc : Differentiable ℝ g := fun t => (hg t).differentiableAt
  have hDc : Differentiable ℝ D := fun t => (hD t).differentiableAt
  obtain ⟨c, hc, he⟩ := exists_deriv_eq_slope g (show (0 : ℝ) < 1 by norm_num)
    hgc.continuous.continuousOn hgc.differentiableOn
  obtain ⟨d, _, he'⟩ := exists_deriv_eq_slope D hc.1
    hDc.continuous.continuousOn hDc.differentiableOn
  rw [(hg c).deriv] at he
  rw [(hD d).deriv] at he'
  simp only [slope_def_field, sub_zero, div_one] at he he'
  have hdifference := (eq_div_iff hc.1.ne').mp he'
  have hb := smoothVelocity_hessian_bounds h (z + d • w) w
  have hn : 0 ≤ w.1 ^ 2 + sqNorm w.2 :=
    add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hlow := le_trans (mul_nonneg h.alpha_pos.le hn) hb.1
  have hhigh := mul_le_mul_of_nonneg_right hb.2 hc.1.le
  have hβ := le_trans h.alpha_pos.le h.le
  have hu := mul_le_of_le_one_right (mul_nonneg hβ hn) hc.2.le
  have hzero : D 0 = fderiv ℝ V z w := by simp [D]
  have hone : g 1 = V (z + w) := by simp [g]
  have hgzero : g 0 = V z := by simp [g]
  rw [hone, hgzero] at he
  rw [hzero] at hdifference
  constructor
  · linarith [mul_nonneg hlow hc.1.le]
  · linarith

private lemma smoothVelocity_section_convex {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) (x y : Vec k) (t : ℝ)
    (ht : 0 < t) (ht' : t < 1) :
    V (s, (1 - t) • x + t • y) ≤ (1 - t) * V (s, x) + t * V (s, y) := by
  let m := (1 - t) • x + t • y
  let z := (s, m)
  let u : ℝ × Vec k := (0, x - m)
  let v : ℝ × Vec k := (0, y - m)
  have hu : z + u = (s, x) := by
    ext <;> simp [z, u]
  have hv : z + v = (s, y) := by
    ext <;> simp [z, v]
  have h₁ := (smoothVelocity_taylor h z u).1
  have h₂ := (smoothVelocity_taylor h z v).1
  rw [hu] at h₁
  rw [hv] at h₂
  have he : (1 - t) • u + t • v = 0 := by
    ext i
    · simp [u, v]
    · simp [u, v, m]
      ring
  have he' := congrArg (fderiv ℝ V z) he
  rw [map_add, map_smul, map_smul, map_zero, smul_eq_mul, smul_eq_mul] at he'
  change V z ≤ _
  linarith [mul_nonneg (sub_nonneg.mpr ht'.le) h₁, mul_nonneg ht.le h₂]

private lemma smoothVelocity_fiber_density {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    FiberDensity (lineFiber (expPot V) s) := by
  refine ⟨fun y => (smoothVelocity_fiber_pos h s y).le,
    (smoothVelocity_fiber_continuous h s).measurable, ?_,
    smoothVelocity_fiber_mass h s⟩
  intro x y t ht ht'
  have hp := smoothVelocity_fiber_pos h s
  have hlog : ∀ w, Real.log (lineFiber (expPot V) s w) =
      -V (s, w) - Real.log (lineMass (expPot V) s) := by
    intro w
    rw [lineFiber, expPot,
      Real.log_div (Real.exp_pos _).ne' (smoothVelocity_mass_pos h s).ne',
      Real.log_exp]
  apply (Real.log_le_log_iff
    (mul_pos (Real.rpow_pos_of_pos (hp x) _) (Real.rpow_pos_of_pos (hp y) _))
    (hp _)).mp
  rw [Real.log_mul (Real.rpow_pos_of_pos (hp x) _).ne'
      (Real.rpow_pos_of_pos (hp y) _).ne',
    Real.log_rpow (hp x), Real.log_rpow (hp y), hlog, hlog, hlog]
  linarith [smoothVelocity_section_convex h s x y t ht ht']

private lemma smoothVelocity_taylor_s {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s t : ℝ) (y : Vec k) :
    V (t, y) ≤ V (s, y) + (t - s) * smoothVelocity_a V s y + β * (t - s) ^ 2 := by
  let w : ℝ × Vec k := (1, 0)
  have ht := (smoothVelocity_taylor h (s, y) ((t - s) • w)).2
  have he : (s, y) + (t - s) • w = (t, y) := by
    ext <;> simp [w] <;> ring
  rw [he, map_smul, smul_eq_mul] at ht
  simp only [w, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_one, smul_zero,
    sqNorm, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero, add_zero] at ht
  unfold smoothVelocity_a
  linarith

private lemma smoothVelocity_local_exp_bound {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s u : ℝ) (hu : |u - s| < 1) (y : Vec k) :
    Real.exp |smoothVelocity_a V u y| * expPot V (u, y) ≤
      Real.exp (9 * β) * (expPot V (s - 2, y) + expPot V (s + 2, y)) := by
  have hβ : 0 ≤ β := h.alpha_pos.le.trans h.le
  have haux : ∀ v : ℝ, -3 ≤ v - u → v - u ≤ 3 →
      |smoothVelocity_a V u y| ≤ -(v - u) * smoothVelocity_a V u y →
      Real.exp |smoothVelocity_a V u y| * expPot V (u, y) ≤
        Real.exp (9 * β) * expPot V (v, y) := by
    intro v hv hv' ha
    have hs : (v - u) ^ 2 ≤ 9 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hv') (sub_nonneg.mpr hv)]
    have hV := smoothVelocity_taylor_s h u v y
    unfold expPot
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left hs hβ]
  obtain ⟨hu₁, hu₂⟩ := abs_lt.mp hu
  rcases le_total 0 (smoothVelocity_a V u y) with ha | ha
  · have h₁ := haux (s - 2) (by linarith) (by linarith) (by
      rw [abs_of_nonneg ha]
      nlinarith [mul_nonneg (show 0 ≤ u - s + 1 by linarith) ha])
    exact h₁.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.exp_pos _).le) (Real.exp_pos _).le)
  · have h₂ := haux (s + 2) (by linarith) (by linarith) (by
      rw [abs_of_nonpos ha]
      nlinarith [mul_nonneg (show 0 ≤ s - u + 1 by linarith) (neg_nonneg.mpr ha)])
    exact h₂.trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Real.exp_pos _).le) (Real.exp_pos _).le)

def smoothVelocity_first (V : ℝ × Vec k → ℝ) (s : ℝ) (y : Vec k) : ℝ :=
  -smoothVelocity_a V s y * expPot V (s, y)

def smoothVelocity_second (V : ℝ × Vec k → ℝ) (s : ℝ) (y : Vec k) : ℝ :=
  (smoothVelocity_a V s y ^ 2 - smoothVelocity_b V s y) * expPot V (s, y)

private lemma smoothVelocity_first_derivative {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) (y : Vec k) :
    HasDerivAt (fun t => expPot V (t, y)) (smoothVelocity_first V s y) s := by
  have hc : ContDiff ℝ ∞ (fun t : ℝ => V (t, y)) :=
    h.smooth.comp (contDiff_id.prodMk contDiff_const)
  have hd := (hc.differentiable (by simp) s).hasDerivAt
  rw [smoothVelocity_deriv_a h] at hd
  simpa [smoothVelocity_first, expPot, mul_comm] using hd.neg.exp

private lemma smoothVelocity_second_derivative {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) (y : Vec k) :
    HasDerivAt (fun t => smoothVelocity_first V t y) (smoothVelocity_second V s y) s := by
  have hd : ContDiff ℝ ∞
      (fun z => fderiv ℝ V z ((1 : ℝ), (0 : Vec k))) :=
    (h.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  have ha : HasDerivAt (fun t => smoothVelocity_a V t y) (smoothVelocity_b V s y) s := by
    have he : ∀ t : ℝ, ((0 : ℝ), y) + t • ((1 : ℝ), (0 : Vec k)) = (t, y) :=
      fun t => by ext <;> simp
    have H := smoothVelocity_line_deriv hd ((0 : ℝ), y)
      ((1 : ℝ), (0 : Vec k)) s
    simp only [he] at H
    exact H
  have H := ha.neg.mul (smoothVelocity_first_derivative h s y)
  convert H using 1 <;> try rfl
  simp only [smoothVelocity_second, smoothVelocity_first, Pi.neg_apply]
  ring

private lemma smoothVelocity_square_exp (a : ℝ) : a ^ 2 ≤ 4 * Real.exp |a| := by
  have h₁ := Real.add_one_le_exp (|a| / 2)
  have h₂ : 0 ≤ |a| / 2 := by positivity
  have h₃ : (|a| / 2) ^ 2 ≤ Real.exp (|a| / 2) ^ 2 :=
    pow_le_pow_left₀ h₂ (by linarith) 2
  have he : Real.exp (|a| / 2) ^ 2 = Real.exp |a| := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he] at h₃
  nlinarith [sq_abs a]

private lemma smoothVelocity_domination {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    ∃ g : Vec k → ℝ, Integrable g ∧ ∀ y u, |u - s| < 1 →
      ‖smoothVelocity_first V u y‖ ≤ g y ∧
      ‖smoothVelocity_second V u y‖ ≤ g y := by
  let G : Vec k → ℝ := fun y =>
    Real.exp (9 * β) * (expPot V (s - 2, y) + expPot V (s + 2, y))
  have hG : Integrable G :=
    ((smoothVelocity_exp_integrable h (s - 2)).add
      (smoothVelocity_exp_integrable h (s + 2))).const_mul _
  have hβ : 0 ≤ β := h.alpha_pos.le.trans h.le
  refine ⟨fun y => (4 + β) * G y, hG.const_mul _, ?_⟩
  intro y u hu
  let a := smoothVelocity_a V u y
  let b := smoothVelocity_b V u y
  let r := expPot V (u, y)
  have hr : 0 ≤ r := (Real.exp_pos _).le
  have hE : Real.exp |a| * r ≤ G y := smoothVelocity_local_exp_bound h s u hu y
  have hE' := Real.add_one_le_exp |a|
  have h₁ : |a| * r ≤ G y :=
    (mul_le_mul_of_nonneg_right (by linarith : |a| ≤ Real.exp |a|) hr).trans hE
  have h₂ : r ≤ G y := by
    have he : 1 ≤ Real.exp |a| := by linarith [abs_nonneg a]
    exact (le_mul_of_one_le_left hr he).trans hE
  have h₃ : a ^ 2 * r ≤ 4 * G y := by
    calc
      _ ≤ 4 * Real.exp |a| * r :=
        mul_le_mul_of_nonneg_right (smoothVelocity_square_exp a) hr
      _ = 4 * (Real.exp |a| * r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hE (by norm_num)
  have hb : 0 ≤ b := h.alpha_pos.le.trans (smoothVelocity_b_bounds h u y).1
  have hb' : b ≤ β := (smoothVelocity_b_bounds h u y).2
  have h₄ : b * r ≤ β * G y := mul_le_mul hb' h₂ hr hβ
  have hG₀ := hr.trans h₂
  constructor
  · change ‖-a * r‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg hr]
    nlinarith [mul_nonneg hβ hG₀]
  · change ‖(a ^ 2 - b) * r‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hr]
    have hab : |a ^ 2 - b| ≤ a ^ 2 + b := by
      have hx := abs_sub (a ^ 2) b
      rw [abs_of_nonneg (sq_nonneg a), abs_of_nonneg hb] at hx
      exact hx
    calc
      _ ≤ (a ^ 2 + b) * r := mul_le_mul_of_nonneg_right hab hr
      _ ≤ _ := by linarith

lemma smoothVelocity_mass_differentiation {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    Integrable (smoothVelocity_first V s) ∧
    Integrable (smoothVelocity_second V s) ∧
    HasDerivAt (lineMass (expPot V)) (∫ y, smoothVelocity_first V s y) s ∧
    HasDerivAt (fun t => ∫ y, smoothVelocity_first V t y)
      (∫ y, smoothVelocity_second V s y) s := by
  obtain ⟨g, hg, hbound⟩ := smoothVelocity_domination h s
  have hc : ∀ t, Continuous (fun y => expPot V (t, y)) :=
    fun t => (smoothVelocity_section h t).smooth.continuous.neg.rexp
  have hc₁ : ∀ t, Continuous (smoothVelocity_first V t) :=
    fun t => (smoothVelocity_a_smooth h t).continuous.neg.mul (hc t)
  have hc₂ : ∀ t, Continuous (smoothVelocity_second V t) :=
    fun t => (((smoothVelocity_a_smooth h t).continuous.pow 2).sub
      (smoothVelocity_b_smooth h t).continuous).mul (hc t)
  have hs : Metric.ball s 1 ∈ nhds s := Metric.ball_mem_nhds _ zero_lt_one
  have h₁ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun t y => expPot V (t, y))
    (F' := smoothVelocity_first V) (bound := g) hs
    (Filter.Eventually.of_forall fun t => (hc t).aestronglyMeasurable)
    (smoothVelocity_exp_integrable h s) (hc₁ s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y u hu =>
      (hbound y u (by simpa [Metric.mem_ball, Real.dist_eq] using hu)).1)
    hg (Filter.Eventually.of_forall fun y u _ => smoothVelocity_first_derivative h u y)
  have h₂ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := smoothVelocity_first V)
    (F' := smoothVelocity_second V) (bound := g) hs
    (Filter.Eventually.of_forall fun t => (hc₁ t).aestronglyMeasurable)
    h₁.1 (hc₂ s).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y u hu =>
      (hbound y u (by simpa [Metric.mem_ball, Real.dist_eq] using hu)).2)
    hg (Filter.Eventually.of_forall fun y u _ => smoothVelocity_second_derivative h u y)
  exact ⟨h₁.1, h₂.1, h₁.2, h₂.2⟩

private lemma smoothVelocity_curvature_formula {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    curvature V s =
      (∫ y, smoothVelocity_a V s y * lineFiber (expPot V) s y) ^ 2 -
      ∫ y, (smoothVelocity_a V s y ^ 2 - smoothVelocity_b V s y) *
        lineFiber (expPot V) s y := by
  let M := lineMass (expPot V)
  let D : ℝ → ℝ := fun t => ∫ y, smoothVelocity_first V t y
  let E : ℝ → ℝ := fun t => ∫ y, smoothVelocity_second V t y
  have hm : ∀ t, M t ≠ 0 := fun t => (smoothVelocity_mass_pos h t).ne'
  have hM : ∀ t, HasDerivAt M (D t) t :=
    fun t => (smoothVelocity_mass_differentiation h t).2.2.1
  have hD : HasDerivAt D (E s) s :=
    (smoothVelocity_mass_differentiation h s).2.2.2
  have hlog : deriv (lineLog (expPot V)) = D / M := by
    funext t
    exact ((hM t).log (hm t)).deriv
  have ha : (∫ y, smoothVelocity_a V s y * lineFiber (expPot V) s y) =
      -(D s) / M s := by
    rw [smoothVelocity_weight h]
    simp only [D, M, smoothVelocity_first, neg_mul, integral_neg, neg_neg]
  have hb : (∫ y, (smoothVelocity_a V s y ^ 2 - smoothVelocity_b V s y) *
      lineFiber (expPot V) s y) = E s / M s := by
    rw [smoothVelocity_weight h]
    rfl
  rw [curvature, hlog, (hD.div (hM s) (hm s)).deriv, ha, hb]
  field_simp [hm s]
  <;> ring

private lemma smoothVelocity_moments {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    Integrable (fun y => forcing V s y ^ 2 * lineFiber (expPot V) s y) ∧
    (∫ y, forcing V s y * lineFiber (expPot V) s y) = 0 ∧
    Integrable (fun y => smoothVelocity_b V s y * lineFiber (expPot V) s y) ∧
    (∫ y, smoothVelocity_b V s y * lineFiber (expPot V) s y) =
      curvature V s + ∫ y, forcing V s y ^ 2 * lineFiber (expPot V) s y := by
  let ρ := lineFiber (expPot V) s
  let a := smoothVelocity_a V s
  let b := smoothVelocity_b V s
  let m := ∫ y, a y * ρ y
  have hρ : Integrable ρ := smoothVelocity_fiber_integrable h s
  have hρ₁ : (∫ y, ρ y) = 1 := smoothVelocity_fiber_mass h s
  have hρ₀ : ∀ y, 0 ≤ ρ y := fun y => (smoothVelocity_fiber_pos h s y).le
  have hd := smoothVelocity_mass_differentiation h s
  have ha : Integrable (fun y => a y * ρ y) := by
    simpa only [Pi.neg_apply, smoothVelocity_first, a, ρ, lineFiber,
      ← mul_div_assoc, neg_mul, neg_neg] using
      hd.1.neg.div_const (lineMass (expPot V) s)
  have hc : Integrable (fun y => (a y ^ 2 - b y) * ρ y) := by
    simpa only [smoothVelocity_second, a, b, ρ, lineFiber, ← mul_div_assoc] using
      hd.2.1.div_const (lineMass (expPot V) s)
  have hb : Integrable (fun y => b y * ρ y) := by
    apply (hρ.const_mul β).mono'
      (((smoothVelocity_b_smooth h s).continuous.mul
        (smoothVelocity_fiber_continuous h s)).aestronglyMeasurable)
    filter_upwards with y
    have hb₀ : 0 ≤ b y := h.alpha_pos.le.trans (smoothVelocity_b_bounds h s y).1
    change ‖b y * ρ y‖ ≤ β * ρ y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hb₀ (hρ₀ y))]
    exact mul_le_mul_of_nonneg_right (smoothVelocity_b_bounds h s y).2 (hρ₀ y)
  have hf : forcing V s = fun y => a y - m := smoothVelocity_forcing_eq h s
  have hf₀ : (∫ y, forcing V s y * ρ y) = 0 := by
    rw [hf]
    simp only [sub_mul]
    rw [integral_sub ha (hρ.const_mul m), integral_const_mul, hρ₁, mul_one]
    exact sub_self m
  have he : (fun y => forcing V s y ^ 2 * ρ y) =
      (fun y => ((a y ^ 2 - b y) * ρ y + b y * ρ y) -
        2 * m * (a y * ρ y) + m ^ 2 * ρ y) := by
    funext y
    rw [hf]
    ring
  have hi : Integrable (fun y => forcing V s y ^ 2 * ρ y) := by
    rw [he]
    exact ((hc.add hb).sub (ha.const_mul (2 * m))).add (hρ.const_mul (m ^ 2))
  refine ⟨hi, hf₀, hb, ?_⟩
  change (∫ y, b y * ρ y) =
    curvature V s + ∫ y, forcing V s y ^ 2 * ρ y
  have hcb : Integrable (fun y => (a y ^ 2 - b y) * ρ y + b y * ρ y) :=
    hc.add hb
  have ht : Integrable (fun y => (a y ^ 2 - b y) * ρ y + b y * ρ y -
      2 * m * (a y * ρ y)) :=
    hcb.sub (ha.const_mul (2 * m))
  rw [he, integral_add ht (hρ.const_mul (m ^ 2)),
    integral_sub hcb (ha.const_mul (2 * m)), integral_add hc hb,
    integral_const_mul, integral_const_mul, hρ₁]
  have hcurv : curvature V s = m ^ 2 - ∫ y, (a y ^ 2 - b y) * ρ y :=
    smoothVelocity_curvature_formula h s
  rw [hcurv]
  change (∫ y, b y * ρ y) =
    m ^ 2 - (∫ y, (a y ^ 2 - b y) * ρ y) +
      ((∫ y, (a y ^ 2 - b y) * ρ y) + (∫ y, b y * ρ y) - 2 * m * m + m ^ 2 * 1)
  ring

private lemma smoothVelocity_dense (hSZ : Inputs.SongZhang) {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Vec k → ℝ, ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧
      (∫ y, (generator (fun w => V (s, w)) q y - forcing V s y) ^ 2 *
        lineFiber (expPot V) s y) ≤ δ := by
  have hm := smoothVelocity_mass_pos h s
  have hf := smoothVelocity_moments h s
  have h₂ : Integrable (fun y => forcing V s y ^ 2 * Real.exp (-V (s, y))) :=
    smoothVelocity_unweight h s (fun y => forcing V s y ^ 2) hf.1
  have h₀ : (∫ y, forcing V s y * Real.exp (-V (s, y))) = 0 := by
    have hz := hf.2.1
    rw [smoothVelocity_weight h s] at hz
    exact (div_eq_zero_iff.mp hz).resolve_right hm.ne'
  obtain ⟨q, hq, hc, he⟩ := generator_dense hSZ (smoothVelocity_section h s)
    (smoothVelocity_forcing_smooth h s).continuous.measurable h₂ h₀
    (mul_pos hδ hm)
  refine ⟨q, hq, hc, ?_⟩
  rw [smoothVelocity_weight h s]
  exact (div_le_iff₀ hm).mpr he

private lemma smoothVelocity_pd_add {f g : Vec k → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin k) (y : Vec k) :
    pder i (fun x => f x + g x) y = pder i f y + pder i g y := by
  unfold pder
  change fderiv ℝ (f + g) y (Pi.single i 1) = _
  rw [((hf.differentiable (by simp) y).hasFDerivAt.add
    (hg.differentiable (by simp) y).hasFDerivAt).fderiv] <;> rfl

private lemma smoothVelocity_pd_sub {f g : Vec k → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin k) (y : Vec k) :
    pder i (fun x => f x - g x) y = pder i f y - pder i g y := by
  unfold pder
  change fderiv ℝ (f - g) y (Pi.single i 1) = _
  rw [((hf.differentiable (by simp) y).hasFDerivAt.sub
    (hg.differentiable (by simp) y).hasFDerivAt).fderiv] <;> rfl

private lemma smoothVelocity_pd_mul {f g : Vec k → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (i : Fin k) (y : Vec k) :
    pder i (fun x => f x * g x) y = pder i f y * g y + f y * pder i g y := by
  unfold pder
  change fderiv ℝ (f * g) y (Pi.single i 1) = _
  rw [((hf.differentiable (by simp) y).hasFDerivAt.mul
    (hg.differentiable (by simp) y).hasFDerivAt).fderiv]
  simp [mul_comm, add_comm]

private lemma smoothVelocity_pd_neg {f : Vec k → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin k) (y : Vec k) :
    pder i (fun x => -f x) y = -pder i f y := by
  unfold pder
  change fderiv ℝ (-f) y (Pi.single i 1) = _
  rw [((hf.differentiable (by simp) y).hasFDerivAt.neg).fderiv] <;> rfl

private lemma smoothVelocity_pd_sum {ι : Type*} (S : Finset ι)
    (f : ι → Vec k → ℝ) (hf : ∀ j, ContDiff ℝ ∞ (f j))
    (i : Fin k) (y : Vec k) :
    pder i (fun x => ∑ j ∈ S, f j x) y = ∑ j ∈ S, pder i (f j) y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [pder]
  | @insert j S hj ih =>
    have hs : ContDiff ℝ ∞ (fun x => ∑ l ∈ S, f l x) :=
      ContDiff.sum (fun l _ => hf l)
    simp only [Finset.sum_insert hj]
    rw [smoothVelocity_pd_add (hf j) hs, ih]

private lemma smoothVelocity_generator_smooth {U q : Vec k → ℝ}
    (hU : ContDiff ℝ ∞ U) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (generator U q) := by
  unfold generator
  have h₁ : ContDiff ℝ ∞ (fun y => ∑ i, pder i (pder i q) y) :=
    ContDiff.sum (fun i _ => smoothVelocity_pd_smooth (smoothVelocity_pd_smooth hq i) i)
  have h₂ : ContDiff ℝ ∞ (fun y => ∑ i, pder i U y * pder i q y) :=
    ContDiff.sum (fun i _ => (smoothVelocity_pd_smooth hU i).mul
      (smoothVelocity_pd_smooth hq i))
  exact h₁.neg.add h₂

private lemma smoothVelocity_generator_off {U q : Vec k → ℝ} (y : Vec k)
    (hy : y ∉ tsupport q) : generator U q y = 0 := by
  unfold generator
  simp [fun i => smoothVelocity_pd_off (q := q) i y hy,
    fun i j => smoothVelocity_pd2_off (q := q) i j y hy]

private lemma smoothVelocity_generator_compact {U q : Vec k → ℝ}
    (hc : HasCompactSupport q) : HasCompactSupport (generator U q) :=
  smoothVelocity_compact_of hc (smoothVelocity_generator_off (U := U))

private lemma smoothVelocity_hessian_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x v w : E) :
    fderiv ℝ (fun z => fderiv ℝ f z w) x v =
      fderiv ℝ (fderiv ℝ f) x v w := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hc : HasFDerivAt (fun _ : E => w) (0 : E →L[ℝ] E) x :=
    hasFDerivAt_const _ _
  rw [((hd.differentiable (by simp) x).hasFDerivAt.clm_apply hc).fderiv]
  simp

private lemma smoothVelocity_pd_comm {q : Vec k → ℝ} (hq : ContDiff ℝ ∞ q)
    (i j : Fin k) :
    pder i (pder j q) = pder j (pder i q) := by
  funext y
  unfold pder
  rw [smoothVelocity_hessian_apply hq, smoothVelocity_hessian_apply hq]
  exact hq.contDiffAt.isSymmSndFDerivAt (by simp) _ _

private lemma smoothVelocity_generator_comm {U q : Vec k → ℝ}
    (hU : ContDiff ℝ ∞ U) (hq : ContDiff ℝ ∞ q) (i : Fin k) (y : Vec k) :
    pder i (generator U q) y =
      generator U (pder i q) y + ∑ j, pder i (pder j U) y * pder j q y := by
  have h₁ : ∀ j, ContDiff ℝ ∞ (pder j (pder j q)) :=
    fun j => smoothVelocity_pd_smooth (smoothVelocity_pd_smooth hq j) j
  have h₂ : ∀ j, ContDiff ℝ ∞ (fun x => pder j U x * pder j q x) :=
    fun j => (smoothVelocity_pd_smooth hU j).mul (smoothVelocity_pd_smooth hq j)
  have h₃ : ContDiff ℝ ∞ (fun x => ∑ j, pder j (pder j q) x) :=
    ContDiff.sum (fun j _ => h₁ j)
  have h₄ : ContDiff ℝ ∞ (fun x => ∑ j, pder j U x * pder j q x) :=
    ContDiff.sum (fun j _ => h₂ j)
  unfold generator
  rw [smoothVelocity_pd_add h₃.neg h₄, smoothVelocity_pd_neg h₃,
    smoothVelocity_pd_sum _ (fun j => pder j (pder j q)) h₁,
    smoothVelocity_pd_sum _ (fun j x => pder j U x * pder j q x) h₂]
  have he₁ : ∀ j, pder i (pder j (pder j q)) y = pder j (pder j (pder i q)) y := by
    intro j
    rw [smoothVelocity_pd_comm (smoothVelocity_pd_smooth hq j) i j,
      smoothVelocity_pd_comm hq i j]
  have he₂ : ∀ j, pder i (fun x => pder j U x * pder j q x) y =
      pder i (pder j U) y * pder j q y + pder j U y * pder j (pder i q) y := by
    intro j
    rw [smoothVelocity_pd_mul (smoothVelocity_pd_smooth hU j)
      (smoothVelocity_pd_smooth hq j), smoothVelocity_pd_comm hq i j]
  simp only [he₁, he₂, Finset.sum_add_distrib]
  ring

lemma smoothVelocity_section_deriv {V : ℝ × Vec k → ℝ}
    (hV : ContDiff ℝ ∞ V) (s : ℝ) (i : Fin k) (y : Vec k) :
    pder i (fun w => V (s, w)) y =
      fderiv ℝ V (s, y) ((0 : ℝ), Pi.single i 1) := by
  let v : Vec k := Pi.single i 1
  have hu : ContDiff ℝ ∞ (fun w => V (s, w)) :=
    hV.comp (contDiff_const.prodMk contDiff_id)
  have he : (fun t : ℝ => V ((s, y) + t • ((0 : ℝ), v))) =
      (fun t : ℝ => V (s, y + t • v)) := by
    funext t
    congr 1
    ext <;> simp
  have h₁ := smoothVelocity_line_deriv hV (s, y) ((0 : ℝ), v) 0
  have h₂ := smoothVelocity_line_deriv hu y v 0
  rw [he] at h₁
  simpa [pder, v] using h₂.unique h₁

private lemma smoothVelocity_section_hessian {V : ℝ × Vec k → ℝ}
    (hV : ContDiff ℝ ∞ V) (s : ℝ) (i j : Fin k) (y : Vec k) :
    pder i (pder j (fun w => V (s, w))) y =
      fderiv ℝ (fderiv ℝ V) (s, y)
        ((0 : ℝ), Pi.single i 1) ((0 : ℝ), Pi.single j 1) := by
  have he : pder j (fun w => V (s, w)) =
      fun w => fderiv ℝ V (s, w) ((0 : ℝ), Pi.single j 1) :=
    funext (smoothVelocity_section_deriv hV s j)
  have hd : ContDiff ℝ ∞
      (fun z => fderiv ℝ V z ((0 : ℝ), Pi.single j 1)) :=
    (hV.fderiv_right (by simp)).clm_apply contDiff_const
  rw [he, smoothVelocity_section_deriv hd, smoothVelocity_hessian_apply hV]

private lemma smoothVelocity_forcing_deriv {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) (i : Fin k) (y : Vec k) :
    pder i (forcing V s) y =
      fderiv ℝ (fderiv ℝ V) (s, y)
        ((0 : ℝ), Pi.single i 1) ((1 : ℝ), (0 : Vec k)) := by
  have hd : ContDiff ℝ ∞
      (fun z => fderiv ℝ V z ((1 : ℝ), (0 : Vec k))) :=
    (h.smooth.fderiv_right (by simp)).clm_apply contDiff_const
  rw [smoothVelocity_forcing_eq h s,
    smoothVelocity_pd_sub (smoothVelocity_a_smooth h s) contDiff_const]
  have hc : ∀ c : ℝ, pder i (fun _ : Vec k => c) y = 0 := by
    intro c
    simp [pder]
  rw [hc, sub_zero]
  unfold smoothVelocity_a
  rw [smoothVelocity_section_deriv hd, smoothVelocity_hessian_apply h.smooth]

private lemma smoothVelocity_linear_expand (L : (ℝ × Vec k) →L[ℝ] ℝ) (v : Vec k) :
    L ((-1 : ℝ), v) =
      -L ((1 : ℝ), (0 : Vec k)) +
        ∑ i, L ((0 : ℝ), Pi.single i 1) * v i := by
  have he : ((-1 : ℝ), v) = -((1 : ℝ), (0 : Vec k)) +
      ∑ i, v i • ((0 : ℝ), (Pi.single i 1 : Vec k)) := by
    have hv : (∑ i, v i • (Pi.single i 1 : Vec k)) = v := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    let J : Vec k →ₗ[ℝ] ℝ × Vec k := LinearMap.inr ℝ ℝ (Vec k)
    have hs := congrArg J hv
    rw [map_sum] at hs
    simp only [map_smul] at hs
    change (∑ i, v i • ((0 : ℝ), (Pi.single i 1 : Vec k))) = (0, v) at hs
    rw [hs]
    ext <;> simp
  rw [he, map_add, map_neg, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma smoothVelocity_hessian_expand {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) (y v : Vec k) :
    0 ≤ smoothVelocity_b V s y +
      ∑ i, ((∑ j, pder i (pder j (fun w => V (s, w))) y * v j) -
        2 * pder i (forcing V s) y) * v i := by
  let H := fderiv ℝ (fderiv ℝ V) (s, y)
  let e : ℝ × Vec k := (1, 0)
  let d : Fin k → ℝ × Vec k := fun i => (0, Pi.single i 1)
  let w : ℝ × Vec k := (-1, v)
  have hsym : ∀ u u', H u u' = H u' u :=
    h.smooth.contDiffAt.isSymmSndFDerivAt (by simp)
  have hpos : 0 ≤ H w w := by
    have hn : 0 ≤ w.1 ^ 2 + sqNorm w.2 :=
      add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hh := (smoothVelocity_hessian_bounds h (s, y) w).1
    rw [smoothVelocity_hessian_apply h.smooth] at hh
    exact (mul_nonneg h.alpha_pos.le hn).trans hh
  have he : ∀ u, H u w = -H u e + ∑ i, H u (d i) * v i :=
    fun u => smoothVelocity_linear_expand (H u) v
  have hb : smoothVelocity_b V s y = H e e :=
    smoothVelocity_hessian_apply h.smooth (s, y) e e
  have hm : ∀ i, pder i (forcing V s) y = H (d i) e :=
    fun i => smoothVelocity_forcing_deriv h s i y
  have hu : ∀ i j, pder i (pder j (fun w => V (s, w))) y = H (d i) (d j) :=
    fun i j => smoothVelocity_section_hessian h.smooth s i j y
  rw [hb]
  simp only [hm, hu]
  have hexpand : H w w = H e e +
      ∑ i, ((∑ j, H (d i) (d j) * v j) - 2 * H (d i) e) * v i := by
    rw [he w, hsym w e, he e]
    have hs : ∀ i, H w (d i) * v i =
        ((∑ j, H (d i) (d j) * v j) - 2 * H (d i) e) * v i +
          H e (d i) * v i := by
      intro i
      rw [hsym w (d i), he (d i), hsym e (d i)]
      ring
    simp only [hs, Finset.sum_add_distrib]
    ring
  exact hexpand ▸ hpos

private lemma smoothVelocity_pointwise {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ)
    {q : Vec k → ℝ} (hq : ContDiff ℝ ∞ q) (y : Vec k) :
    (∑ i, pder i q y * generator (fun w => V (s, w)) (pder i q) y) ≤
      smoothVelocity_b V s y +
        ∑ i, pder i (fun x => generator (fun w => V (s, w)) q x -
          (forcing V s x + forcing V s x)) y * pder i q y := by
  let U := fun w => V (s, w)
  have hU : ContDiff ℝ ∞ U := (smoothVelocity_section h s).smooth
  have hG := smoothVelocity_generator_smooth hU hq
  have hf := smoothVelocity_forcing_smooth h s
  have he : ∀ i, pder i (fun x => generator U q x -
        (forcing V s x + forcing V s x)) y * pder i q y =
      pder i q y * generator U (pder i q) y +
        ((∑ j, pder i (pder j U) y * pder j q y) -
          2 * pder i (forcing V s) y) * pder i q y := by
    intro i
    rw [smoothVelocity_pd_sub hG (hf.add hf), smoothVelocity_pd_add hf hf,
      smoothVelocity_generator_comm hU hq]
    ring
  change (∑ i, pder i q y * generator U (pder i q) y) ≤
    smoothVelocity_b V s y +
      ∑ i, pder i (fun x => generator U q x -
        (forcing V s x + forcing V s x)) y * pder i q y
  simp only [he, Finset.sum_add_distrib]
  have hpos := smoothVelocity_hessian_expand h s y (fun i => pder i q y)
  change 0 ≤ smoothVelocity_b V s y +
    ∑ i, ((∑ j, pder i (pder j U) y * pder j q y) -
      2 * pder i (forcing V s) y) * pder i q y at hpos
  linarith

private lemma smoothVelocity_integral_pd {g : Vec k → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) (i : Fin k) :
    (∫ y, pder i g y) = 0 := by
  have hgi : Integrable g :=
    hg.continuous.integrable_of_hasCompactSupport hc
  have hdi : Integrable (fun y => fderiv ℝ g y (Pi.single i 1)) :=
    (smoothVelocity_pd_smooth hg i).continuous.integrable_of_hasCompactSupport
      (smoothVelocity_pd_compact hc i)
  have hone : ContDiff ℝ ∞ (fun _ : Vec k => (1 : ℝ)) := contDiff_const
  have hp : (∫ y : Vec k, (1 : ℝ) * fderiv ℝ g y (Pi.single i 1)) =
      -(∫ y : Vec k, fderiv ℝ (fun _ : Vec k => (1 : ℝ)) y
        (Pi.single i 1) * g y) := by
    refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (f := fun _ : Vec k => (1 : ℝ)) (g := g) (v := Pi.single i 1)
      ?_ ?_ ?_ (fun x _ => hone.differentiable (by simp) x)
      (fun x _ => hg.differentiable (by simp) x)
    · simp
    · simpa only [one_mul] using hdi
    · simpa only [one_mul] using hgi
  simpa [pder] using hp

private lemma smoothVelocity_fiber_smooth {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    ContDiff ℝ ∞ (lineFiber (expPot V) s) := by
  have hu := (smoothVelocity_section h s).smooth
  unfold lineFiber expPot
  exact hu.neg.exp.div_const _

private lemma smoothVelocity_fiber_deriv {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) (i : Fin k) (y : Vec k) :
    pder i (lineFiber (expPot V) s) y =
      -pder i (fun w => V (s, w)) y * lineFiber (expPot V) s y := by
  let U := fun w => V (s, w)
  let M := lineMass (expPot V) s
  have hu : ContDiff ℝ ∞ U := (smoothVelocity_section h s).smooth
  let E : Vec k → ℝ := fun x => Real.exp (-U x)
  let K : Vec k → ℝ := fun _ => M⁻¹
  have hE : ContDiff ℝ ∞ E := hu.neg.exp
  have hK : ContDiff ℝ ∞ K := contDiff_const
  have he : lineFiber (expPot V) s = fun x => E x * K x := by
    funext x
    exact div_eq_mul_inv _ _
  have hd := (hu.differentiable (by simp) y).hasFDerivAt.neg.exp
  have hde : pder i E y = -pder i U y * E y := by
    change fderiv ℝ (fun x => Real.exp ((-U) x)) y (Pi.single i 1) = _
    rw [hd.fderiv]
    simp [pder, E, mul_comm]
  have hdk : pder i K y = 0 := by
    simp [pder, K]
  rw [he, smoothVelocity_pd_mul hE hK, hde, hdk]
  change -pder i U y * E y * K y + E y * 0 = -pder i U y * (E y * K y)
  ring

private lemma smoothVelocity_ibp {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ)
    {a q : Vec k → ℝ} (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) :
    (∫ y, a y * generator (fun w => V (s, w)) q y * lineFiber (expPot V) s y) =
      ∫ y, (∑ i, pder i a y * pder i q y) * lineFiber (expPot V) s y := by
  let U := fun w => V (s, w)
  let ρ := lineFiber (expPot V) s
  let g : Fin k → Vec k → ℝ := fun i y => a y * pder i q y * ρ y
  have hρ : ContDiff ℝ ∞ ρ := smoothVelocity_fiber_smooth h s
  have hU : ContDiff ℝ ∞ U := (smoothVelocity_section h s).smooth
  have hG := smoothVelocity_generator_smooth hU hq
  have hg : ∀ i, ContDiff ℝ ∞ (g i) :=
    fun i => (ha.mul (smoothVelocity_pd_smooth hq i)).mul hρ
  have hgc : ∀ i, HasCompactSupport (g i) := by
    intro i
    apply smoothVelocity_compact_of hc
    intro y hy
    simp [g, smoothVelocity_pd_off (q := q) i y hy]
  have hgi : ∀ i, Integrable (pder i (g i)) :=
    fun i => (smoothVelocity_pd_smooth (hg i) i).continuous.integrable_of_hasCompactSupport
      (smoothVelocity_pd_compact (hgc i) i)
  have hz : (∫ y, ∑ i, pder i (g i) y) = 0 := by
    rw [smoothVelocity_sum_integral (fun i => pder i (g i)) hgi]
    simp [fun i => smoothVelocity_integral_pd (hg i) (hgc i) i]
  have he : ∀ i y, pder i (g i) y =
      pder i a y * pder i q y * ρ y +
      a y * pder i (pder i q) y * ρ y -
      a y * (pder i U y * pder i q y) * ρ y := by
    intro i y
    unfold g
    rw [smoothVelocity_pd_mul (ha.mul (smoothVelocity_pd_smooth hq i)) hρ,
      smoothVelocity_pd_mul ha (smoothVelocity_pd_smooth hq i)]
    have hr : pder i ρ y = -pder i U y * ρ y :=
      smoothVelocity_fiber_deriv h s i y
    rw [hr]
    ring
  have he' : (fun y => ∑ i, pder i (g i) y) =
      (fun y => (∑ i, pder i a y * pder i q y) * ρ y -
        a y * generator U q y * ρ y) := by
    funext y
    simp only [he, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, generator]
    ring
  have hleft : Integrable (fun y => a y * generator U q y * ρ y) := by
    apply smoothVelocity_integrable_compact hc
      ((ha.continuous.mul hG.continuous).mul hρ.continuous)
    intro y hy
    simp [smoothVelocity_generator_off (q := q) (U := U) y hy]
  have hright : Integrable (fun y => (∑ i, pder i a y * pder i q y) * ρ y) := by
    have hs : Continuous (fun y => ∑ i, pder i a y * pder i q y) :=
      continuous_finsetSum _ (fun i _ => (smoothVelocity_pd_smooth ha i).continuous.mul
        (smoothVelocity_pd_smooth hq i).continuous)
    apply smoothVelocity_integrable_compact hc (hs.mul hρ.continuous)
    intro y hy
    simp [fun i => smoothVelocity_pd_off (q := q) i y hy]
  rw [he', integral_sub hright hleft] at hz
  exact (sub_eq_zero.mp hz).symm

private lemma smoothVelocity_energy {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ)
    {q : Vec k → ℝ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    (∫ y, (∑ i, ∑ j, pder i (pder j q) y ^ 2) * lineFiber (expPot V) s y) =
      ∫ y, (∑ i, pder i q y * generator (fun w => V (s, w)) (pder i q) y) *
        lineFiber (expPot V) s y := by
  let U := fun w => V (s, w)
  let ρ := lineFiber (expPot V) s
  have hρ : Continuous ρ := smoothVelocity_fiber_continuous h s
  have hU : ContDiff ℝ ∞ U := (smoothVelocity_section h s).smooth
  have h₁ : ∀ i, Integrable (fun y => Inputs.gradSq (pder i q) y * ρ y) :=
    fun i => smoothVelocity_grad_integrable (smoothVelocity_pd_smooth hq i)
      (smoothVelocity_pd_compact hc i) hρ
  have h₂ : ∀ i, Integrable
      (fun y => pder i q y * generator U (pder i q) y * ρ y) := by
    intro i
    have hp := smoothVelocity_pd_smooth hq i
    have hg := smoothVelocity_generator_smooth hU hp
    apply smoothVelocity_integrable_compact hc
      ((hp.continuous.mul hg.continuous).mul hρ)
    intro y hy
    simp [smoothVelocity_pd_off (q := q) i y hy]
  have he : ∀ i, (∫ y, Inputs.gradSq (pder i q) y * ρ y) =
      ∫ y, pder i q y * generator U (pder i q) y * ρ y := by
    intro i
    have hp := smoothVelocity_pd_smooth hq i
    have hi := smoothVelocity_ibp h s hp hp (smoothVelocity_pd_compact hc i)
    simpa only [Inputs.gradSq, pder, pow_two, ρ, U] using hi.symm
  have he₁ : (fun y => (∑ i, ∑ j, pder i (pder j q) y ^ 2) * ρ y) =
      (fun y => ∑ i, Inputs.gradSq (pder i q) y * ρ y) := by
    funext y
    rw [Finset.sum_comm, ← Finset.sum_mul]
    rfl
  change (∫ y, (∑ i, ∑ j, pder i (pder j q) y ^ 2) * ρ y) =
    ∫ y, (∑ i, pder i q y * generator U (pder i q) y) * ρ y
  rw [he₁]
  simp only [Finset.sum_mul]
  rw [smoothVelocity_sum_integral _ h₁, smoothVelocity_sum_integral _ h₂]
  exact Finset.sum_congr rfl (fun i _ => he i)

private lemma smoothVelocity_integrated_pointwise {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ)
    {q : Vec k → ℝ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    (∫ y, (∑ i, pder i q y * generator (fun w => V (s, w)) (pder i q) y) *
      lineFiber (expPot V) s y) ≤
      (∫ y, smoothVelocity_b V s y * lineFiber (expPot V) s y) +
      ∫ y, (generator (fun w => V (s, w)) q y - (forcing V s y + forcing V s y)) *
        generator (fun w => V (s, w)) q y * lineFiber (expPot V) s y := by
  let U := fun w => V (s, w)
  let ρ := lineFiber (expPot V) s
  let a := fun y => generator U q y - (forcing V s y + forcing V s y)
  let T := fun y => ∑ i, pder i q y * generator U (pder i q) y
  let D := fun y => ∑ i, pder i a y * pder i q y
  have hU : ContDiff ℝ ∞ U := (smoothVelocity_section h s).smooth
  have hρ : Continuous ρ := smoothVelocity_fiber_continuous h s
  have hf := smoothVelocity_forcing_smooth h s
  have ha : ContDiff ℝ ∞ a :=
    (smoothVelocity_generator_smooth hU hq).sub (hf.add hf)
  have hT : Continuous T :=
    continuous_finsetSum _ (fun i _ => (smoothVelocity_pd_smooth hq i).continuous.mul
      (smoothVelocity_generator_smooth hU (smoothVelocity_pd_smooth hq i)).continuous)
  have hD : Continuous D :=
    continuous_finsetSum _ (fun i _ => (smoothVelocity_pd_smooth ha i).continuous.mul
      (smoothVelocity_pd_smooth hq i).continuous)
  have hTi : Integrable (fun y => T y * ρ y) := by
    apply smoothVelocity_integrable_compact hc (hT.mul hρ)
    intro y hy
    simp [T, fun i => smoothVelocity_pd_off (q := q) i y hy]
  have hDi : Integrable (fun y => D y * ρ y) := by
    apply smoothVelocity_integrable_compact hc (hD.mul hρ)
    intro y hy
    simp [D, fun i => smoothVelocity_pd_off (q := q) i y hy]
  have hbi : Integrable (fun y => smoothVelocity_b V s y * ρ y) :=
    (smoothVelocity_moments h s).2.2.1
  have hibp : (∫ y, a y * generator U q y * ρ y) = ∫ y, D y * ρ y :=
    smoothVelocity_ibp h s ha hq hc
  change (∫ y, T y * ρ y) ≤
    (∫ y, smoothVelocity_b V s y * ρ y) + ∫ y, a y * generator U q y * ρ y
  rw [hibp, ← integral_add hbi hDi]
  apply integral_mono hTi (hbi.add hDi)
  intro y
  change T y * ρ y ≤ smoothVelocity_b V s y * ρ y + D y * ρ y
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (smoothVelocity_pointwise h s hq y)
    (smoothVelocity_fiber_pos h s y).le

private lemma smoothVelocity_residual_identity {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ)
    {q : Vec k → ℝ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    (∫ y, smoothVelocity_b V s y * lineFiber (expPot V) s y) +
      (∫ y, (generator (fun w => V (s, w)) q y - (forcing V s y + forcing V s y)) *
        generator (fun w => V (s, w)) q y * lineFiber (expPot V) s y) =
      curvature V s +
        ∫ y, (generator (fun w => V (s, w)) q y - forcing V s y) ^ 2 *
          lineFiber (expPot V) s y := by
  let ρ := lineFiber (expPot V) s
  let G := generator (fun w => V (s, w)) q
  let f := forcing V s
  have hρ : Continuous ρ := smoothVelocity_fiber_continuous h s
  have hG : ContDiff ℝ ∞ G :=
    smoothVelocity_generator_smooth (smoothVelocity_section h s).smooth hq
  have hf : ContDiff ℝ ∞ f := smoothVelocity_forcing_smooth h s
  have hfi : Integrable (fun y => f y ^ 2 * ρ y) :=
    (smoothVelocity_moments h s).1
  have hgi : Integrable (fun y => (G y - (f y + f y)) * G y * ρ y) := by
    apply smoothVelocity_integrable_compact hc
      (((hG.continuous.sub (hf.continuous.add hf.continuous)).mul hG.continuous).mul hρ)
    intro y hy
    have hz : G y = 0 := smoothVelocity_generator_off y hy
    simp [hz]
  have he : (fun y => (G y - f y) ^ 2 * ρ y) =
      (fun y => f y ^ 2 * ρ y + (G y - (f y + f y)) * G y * ρ y) := by
    funext y
    ring
  rw [(smoothVelocity_moments h s).2.2.2]
  change curvature V s + (∫ y, f y ^ 2 * ρ y) +
    (∫ y, (G y - (f y + f y)) * G y * ρ y) =
      curvature V s + ∫ y, (G y - f y) ^ 2 * ρ y
  rw [he, integral_add hfi hgi, add_assoc]

/-- The integrated Bochner inequality on the sections, from the identity (4.7). -/
theorem bochner_section {V : ℝ × Vec k → ℝ} {α β : ℝ} (h : SmoothPotential V α β) (s : ℝ)
    {q : Vec k → ℝ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    (∫ y, (∑ i, ∑ j, pder i (pder j q) y ^ 2) * lineFiber (expPot V) s y) ≤
      curvature V s +
        ∫ y, (generator (fun w => V (s, w)) q y - forcing V s y) ^ 2 *
          lineFiber (expPot V) s y := by
  rw [smoothVelocity_energy h s hq hc]
  exact (smoothVelocity_integrated_pointwise h s hq hc).trans_eq
    (smoothVelocity_residual_identity h s hq hc)

private lemma smoothVelocity_sum_poincare {f q : Vec k → ℝ} {C R : ℝ}
    (hf : Continuous f) (hfi : Integrable f)
    (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q)
    (hp : ∀ b : Vec k → ℝ, ContDiff ℝ ∞ b →
      (∃ B : ℝ, ∀ x, |b x| ≤ B ∧ Inputs.gradSq b x ≤ B) →
        (∫ y, (b y - ∫ z, b z * f z) ^ 2 * f y) ≤
          C * R * ∫ y, Inputs.gradSq b y * f y) :
    (∫ y, (∑ i, (pder i q y - ∫ w, pder i q w * f w) ^ 2) * f y) ≤
      C * R * ∫ y, (∑ i, ∑ j, pder i (pder j q) y ^ 2) * f y := by
  let A : Fin k → Vec k → ℝ :=
    fun i y => (pder i q y - ∫ w, pder i q w * f w) ^ 2 * f y
  let B : Fin k → Vec k → ℝ := fun i y => Inputs.gradSq (pder i q) y * f y
  have hA : ∀ i, Integrable (A i) :=
    fun i => smoothVelocity_center_integrable (smoothVelocity_pd_smooth hq i)
      (smoothVelocity_pd_compact hc i) hf hfi _
  have hB : ∀ i, Integrable (B i) :=
    fun i => smoothVelocity_grad_integrable (smoothVelocity_pd_smooth hq i)
      (smoothVelocity_pd_compact hc i) hf
  have hcomp : ∀ i, (∫ y, A i y) ≤ C * R * ∫ y, B i y :=
    fun i => hp (pder i q) (smoothVelocity_pd_smooth hq i)
      (smoothVelocity_test_bound (smoothVelocity_pd_smooth hq i)
        (smoothVelocity_pd_compact hc i))
  have e₁ : (fun y => (∑ i, (pder i q y - ∫ w, pder i q w * f w) ^ 2) * f y) =
      (fun y => ∑ i, A i y) := by
    funext y
    rw [Finset.sum_mul]
  have e₂ : (fun y => (∑ i, ∑ j, pder i (pder j q) y ^ 2) * f y) =
      (fun y => ∑ i, B i y) := by
    funext y
    rw [Finset.sum_comm, Finset.sum_mul]
    rfl
  rw [e₁, e₂, smoothVelocity_sum_integral A hA, smoothVelocity_sum_integral B hB,
    Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => hcomp i)

/-- Approximate velocities with a small centered energy. -/
theorem approx_velocity (hSZ : Inputs.SongZhang) : ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℕ) (V : ℝ × Vec k → ℝ) (α β : ℝ), SmoothPotential V α β →
    ∀ (s R δ : ℝ), 0 ≤ R → 0 < δ →
      (∀ v, quad (cov (lineFiber (expPot V) s)) v ≤ R * sqNorm v) →
      ∃ q : Vec k → ℝ, ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧
        (∫ y, (generator (fun w => V (s, w)) q y - forcing V s y) ^ 2 *
          lineFiber (expPot V) s y) ≤ δ ∧
        (∫ y, (∑ i, (pder i q y - ∫ w, pder i q w * lineFiber (expPot V) s w) ^ 2) *
          lineFiber (expPot V) s y) ≤ C * R * (curvature V s + δ) := by
  obtain ⟨C, hC, hp⟩ := poincare_of_cov hSZ
  refine ⟨C, hC, ?_⟩
  intro k V α β h s R δ hR hδ hcov
  obtain ⟨q, hq, hc, he⟩ := smoothVelocity_dense hSZ h s hδ
  refine ⟨q, hq, hc, he, ?_⟩
  have hp' := hp k (lineFiber (expPot V) s) R
    (smoothVelocity_fiber_density h s) hR hcov
  have hsum := smoothVelocity_sum_poincare
    (smoothVelocity_fiber_continuous h s) (smoothVelocity_fiber_integrable h s)
    hq hc hp'
  exact hsum.trans (mul_le_mul_of_nonneg_left
    ((bochner_section h s hq hc).trans (add_le_add_right he _))
    (mul_nonneg hC.le hR))

end CubeMarginal
