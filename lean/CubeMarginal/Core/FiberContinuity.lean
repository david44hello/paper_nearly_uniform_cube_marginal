-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Core.FiberLaw

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
open scoped Topology

namespace CubeMarginal

variable {d k : ℕ} {p : Vec d × Vec k → ℝ} {r : ℝ}

private lemma fiberContinuity_box_open (d : ℕ) (r : ℝ) : IsOpen (box d r) := by
  rw [box, setOf_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_apply i).abs continuous_const

private lemma fiberContinuity_log (h : Regular p r) :
    ConcaveOn ℝ {z | 0 < p z} (fun z => Real.log (p z)) := by
  have hmix (z w : Vec d × Vec k) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
      (hab : a + b = 1) :
      p z ^ a * p w ^ b ≤ p (a • z + b • w) := by
    have ht := h.logConcave z w b hb (by linarith)
    rwa [show 1 - b = a by linarith] at ht
  refine concaveOn_iff_forall_pos.mpr ⟨convex_iff_forall_pos.mpr ?_, ?_⟩
  · intro z hz w hw a b ha hb hab
    change 0 < p z at hz
    change 0 < p w at hw
    exact (mul_pos (Real.rpow_pos_of_pos hz a) (Real.rpow_pos_of_pos hw b)).trans_le
      (hmix z w ha hb hab)
  · intro z hz w hw a b ha hb hab
    change 0 < p z at hz
    change 0 < p w at hw
    have hz' := Real.rpow_pos_of_pos hz a
    have hw' := Real.rpow_pos_of_pos hw b
    have hl := Real.log_le_log (mul_pos hz' hw') (hmix z w ha hb hab)
    rw [Real.log_mul hz'.ne' hw'.ne', Real.log_rpow hz, Real.log_rpow hw] at hl
    exact hl

private lemma fiberContinuity_interior (h : Regular p r) {z : Vec d × Vec k}
    (hz : z ∈ interior {w | 0 < p w}) : ContinuousAt p z := by
  have hc := (fiberContinuity_log h).continuousOn_interior.continuousAt
    (isOpen_interior.mem_nhds hz)
  apply hc.rexp.congr
  filter_upwards [isOpen_interior.mem_nhds hz] with w hw
  exact Real.exp_log (show 0 < p w from interior_subset hw)

private lemma fiberContinuity_off_frontier (h : Regular p r) {z : Vec d × Vec k}
    (hz : z ∉ frontier {w | 0 < p w}) : ContinuousAt p z := by
  by_cases hc : z ∈ closure {w | 0 < p w}
  · apply fiberContinuity_interior h
    by_contra hn
    exact hz ⟨hc, hn⟩
  · have he : z ∈ (closure {w | 0 < p w})ᶜ := hc
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds he] with w hw
    change 0 = p w
    refine le_antisymm (h.nonneg w) (le_of_not_gt fun hw' => ?_)
    exact hw (subset_closure (show w ∈ {v | 0 < p v} from hw'))

private lemma fiberContinuity_frequently (h : Regular p r) {x : Vec d}
    (hx : x ∈ box d r) : ∃ᵐ y ∂volume, 0 < p (x, y) := by
  have hi : (∫ y, p (x, y)) ≠ 0 := (h.positive x hx).ne'
  exact (frequently_ae_ne_zero_of_integral_ne_zero hi).mono fun y hy =>
    lt_of_le_of_ne (h.nonneg (x, y)) (Ne.symm hy)

-- Almost every base point in the box has an interior lift. Reflecting such
-- a point about x and taking a midpoint gives an interior lift over x itself.
private lemma fiberContinuity_lift (h : Regular p r) {x : Vec d} (hx : x ∈ box d r) :
    ∃ y, (x, y) ∈ interior {z | 0 < p z} := by
  let C := {z | 0 < p z}
  have hc : Convex ℝ C := (fiberContinuity_log h).1
  have ha : ∀ᵐ z ∂(volume.prod volume : Measure (Vec d × Vec k)), z ∉ frontier C :=
    compl_mem_ae_iff.mpr (hc.addHaar_frontier (volume.prod volume))
  let S : Set (Vec d) := {u | u ∈ box d r ∧ x + x - u ∈ box d r}
  have ho := fiberContinuity_box_open d r
  have hs : IsOpen S :=
    ho.inter (ho.preimage (show Continuous (fun u : Vec d => x + x - u) by fun_prop))
  have hxs : x ∈ S := ⟨hx, by simpa only [add_sub_cancel_right] using hx⟩
  have hfreq := frequently_ae_mem_iff.mpr (hs.measure_ne_zero volume ⟨x, hxs⟩)
  obtain ⟨u, hu, hu'⟩ := (hfreq.and_eventually (Measure.ae_ae_of_ae_prod ha)).exists
  obtain ⟨v, hv, hv'⟩ := ((fiberContinuity_frequently h hu.1).and_eventually hu').exists
  have hvI : (u, v) ∈ interior C :=
    (mem_interior_iff_notMem_frontier (show (u, v) ∈ C from hv)).mpr hv'
  obtain ⟨w, hw⟩ := (fiberContinuity_frequently h hu.2).exists
  have hwC : (x + x - u, w) ∈ C := hw
  have hm : ((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (x + x - u),
      (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w) ∈ interior C :=
    hc.combo_interior_self_mem_interior hvI hwC (a := 1 / 2) (b := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
  have he : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • (x + x - u) = x := by
    funext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  rw [he] at hm
  exact ⟨_, hm⟩

private lemma fiberContinuity_slice_frontier {C : Set (Vec d × Vec k)} (hc : Convex ℝ C)
    {x : Vec d} {v : Vec k} (hv : (x, v) ∈ interior C) :
    ∀ᵐ y ∂volume, (x, y) ∉ frontier C := by
  let T : Set (Vec k) := {y | (x, y) ∈ interior C}
  have ht : Convex ℝ T := by
    intro y hy z hz a b ha hb hab
    change (x, y) ∈ interior C at hy
    change (x, z) ∈ interior C at hz
    have hm : (a • x + b • x, a • y + b • z) ∈ interior C :=
      hc.interior hy hz ha hb hab
    rw [← add_smul, hab, one_smul] at hm
    exact hm
  have hf : ∀ᵐ y ∂volume, y ∉ frontier T :=
    compl_mem_ae_iff.mpr (ht.addHaar_frontier volume)
  filter_upwards [hf] with y hy
  intro hxy
  have hs : openSegment ℝ v y ⊆ T := by
    rintro _ ⟨a, b, ha, hb, hab, rfl⟩
    have hm : (a • x + b • x, a • v + b • y) ∈ interior C :=
      hc.combo_interior_closure_mem_interior hv hxy.1 ha hb.le hab
    rw [← add_smul, hab, one_smul] at hm
    exact hm
  apply hy
  refine ⟨closure_mono hs (segment_subset_closure_openSegment (right_mem_segment ℝ v y)), ?_⟩
  intro hi
  exact hxy.2 (show y ∈ T from interior_subset hi)

private lemma fiberContinuity_ae (h : Regular p r) {x : Vec d} (hx : x ∈ box d r) :
    ∀ᵐ y ∂volume, ContinuousAt (fun u => p (u, y)) x := by
  obtain ⟨v, hv⟩ := fiberContinuity_lift h hx
  filter_upwards [fiberContinuity_slice_frontier (fiberContinuity_log h).1 hv] with y hy
  have hp : ContinuousAt p (x, y) := fiberContinuity_off_frontier h hy
  have hu : ContinuousAt (fun u : Vec d => (u, y)) x := by fun_prop
  exact ContinuousAt.comp (f := fun u : Vec d => (u, y)) (g := p) (x := x) hp hu

private lemma fiberContinuity_zero (h : Regular p r) :
    (0 : Vec d × Vec k) ∈ interior {z | 0 < p z} := by
  have hx : (0 : Vec d) ∈ box d r := by
    intro i
    simpa only [Pi.zero_apply, abs_zero] using (zero_lt_one.trans h.one_lt)
  obtain ⟨v, hv⟩ := fiberContinuity_lift h hx
  have hn : -((0 : Vec d), v) ∈ {z | 0 < p z} := by
    change 0 < p (-((0 : Vec d), v))
    rw [h.even]
    exact interior_subset hv
  have hm := (fiberContinuity_log h).1.combo_interior_self_mem_interior hv hn
    (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rwa [← smul_add, add_neg_cancel, smul_zero] at hm

private lemma fiberContinuity_midpoint (h : Regular p r) (z w : Vec d × Vec k) :
    p z * p w ≤ p ((1 / 2 : ℝ) • (z + w)) ^ 2 := by
  have he := h.logConcave z w (1 / 2) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow,
    ← Real.sqrt_eq_rpow, ← smul_add] at he
  have hs := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) he 2
  rwa [mul_pow, Real.sq_sqrt (h.nonneg z), Real.sq_sqrt (h.nonneg w)] at hs

private lemma fiberContinuity_peak (h : Regular p r) (z : Vec d × Vec k) :
    p z ≤ p 0 := by
  have hm := fiberContinuity_midpoint h z (-z)
  rw [h.even, add_neg_cancel, smul_zero, ← sq] at hm
  exact le_of_sq_le_sq hm (h.nonneg _)

-- The midpoint of (u,y) and (x-u,0) lies in a fixed slice. The second
-- endpoint has density at least half of the maximum when u is close to x.
private lemma fiberContinuity_local_bound (h : Regular p r) (x : Vec d) :
    ∀ᶠ u in 𝓝 x, ∀ y : Vec k,
      p (u, y) ≤ 2 * p ((1 / 2 : ℝ) • x, (1 / 2 : ℝ) • y) := by
  have hz := fiberContinuity_zero h
  have hp : 0 < p 0 := interior_subset hz
  have hf : Continuous (fun u : Vec d => (x - u, (0 : Vec k))) := by fun_prop
  have he₀ : (x - x, (0 : Vec k)) = (0 : Vec d × Vec k) := by
    change (x - x, (0 : Vec k)) = (0, 0)
    rw [sub_self]
  have ht : Filter.Tendsto (fun u => p (x - u, 0)) (𝓝 x) (𝓝 (p 0)) :=
    (fiberContinuity_interior h hz).tendsto.comp (hf.tendsto' x 0 he₀)
  have hl : ∀ᶠ u in 𝓝 x, p 0 / 2 ≤ p (x - u, 0) :=
    ht.eventually_const_le (by linarith)
  filter_upwards [hl] with u hu
  intro y
  let z := ((1 / 2 : ℝ) • x, (1 / 2 : ℝ) • y)
  have he : (u, y) + (x - u, (0 : Vec k)) = (x, y) := by
    change (u + (x - u), y + 0) = (x, y)
    rw [add_comm u, sub_add_cancel, add_zero]
  have hm := fiberContinuity_midpoint h (u, y) (x - u, 0)
  rw [he] at hm
  change p (u, y) * p (x - u, 0) ≤ p z ^ 2 at hm
  have h₁ := mul_le_mul_of_nonneg_left hu (h.nonneg (u, y))
  have h₂ := mul_le_mul_of_nonneg_left (fiberContinuity_peak h z) (h.nonneg z)
  change p (u, y) ≤ 2 * p z
  apply (mul_le_mul_iff_left₀ hp).mp
  linarith only [h₁, hm, h₂]

-- The zeroth and second moments of the fiber over x/2 give an integrable
-- majorant after dilation by 1/2 in the fiber variable.
private lemma fiberContinuity_bound_integrable (h : Regular p r) {x : Vec d}
    (hx : x ∈ box d r) :
    Integrable (fun y : Vec k => (1 + sqNorm y) *
      (2 * p ((1 / 2 : ℝ) • x, (1 / 2 : ℝ) • y))) := by
  let t := (1 / 2 : ℝ) • x
  have ht : t ∈ box d r := by
    intro i
    change |(1 / 2 : ℝ) * x i| < r
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith [hx i, abs_nonneg (x i)]
  obtain ⟨_, _, _, _, hm, _, _⟩ := h.fiber_law ht
  have h₀ : Integrable (fiber p t) := by
    simpa only [pow_zero, one_mul] using hm 0
  have h₁ : Integrable (fun v => sqNorm v * fiber p t v) := by
    simpa only [pow_one] using hm 1
  have hi : Integrable (fun v => fiber p t v + 4 * (sqNorm v * fiber p t v)) :=
    h₀.add (h₁.const_mul 4)
  have hi' := (hi.comp_smul (by norm_num : (1 / 2 : ℝ) ≠ 0)).mul_const
    (2 * marginal p t)
  refine hi'.congr (ae_of_all _ fun y => ?_)
  have hs : sqNorm ((1 / 2 : ℝ) • y) = (1 / 2 : ℝ) ^ 2 * sqNorm y := by
    simp only [sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  have he (v : Vec k) : fiber p t v * marginal p t = p (t, v) :=
    div_mul_cancel₀ _ (h.positive t ht).ne'
  change (fiber p t ((1 / 2 : ℝ) • y) +
      4 * (sqNorm ((1 / 2 : ℝ) • y) * fiber p t ((1 / 2 : ℝ) • y))) *
      (2 * marginal p t) =
    (1 + sqNorm y) * (2 * p (t, (1 / 2 : ℝ) • y))
  rw [hs, ← he ((1 / 2 : ℝ) • y)]
  ring

private lemma fiberContinuity_raw (h : Regular p r) (g : Vec k → ℝ)
    (hg : Measurable g) (hb : ∀ y, |g y| ≤ 1 + sqNorm y)
    {x : Vec d} (hx : x ∈ box d r) :
    ContinuousAt (fun u => ∫ y, g y * p (u, y)) x ∧
      Integrable (fun y => g y * p (x, y)) := by
  let B : Vec k → ℝ := fun y => (1 + sqNorm y) *
    (2 * p ((1 / 2 : ℝ) • x, (1 / 2 : ℝ) • y))
  have hi : Integrable B := fiberContinuity_bound_integrable h hx
  have hm (u : Vec d) : AEStronglyMeasurable (fun y => g y * p (u, y)) volume := by
    have hu : Measurable (fun y : Vec k => (u, y)) := by fun_prop
    exact (hg.mul (h.measurable.comp hu)).aestronglyMeasurable
  have hd : ∀ᶠ u in 𝓝 x, ∀ᵐ y ∂volume, ‖g y * p (u, y)‖ ≤ B y := by
    filter_upwards [fiberContinuity_local_bound h x] with u hu
    refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg (u, y))]
    exact mul_le_mul (hb y) (hu y) (h.nonneg _) ((abs_nonneg _).trans (hb y))
  refine ⟨continuousAt_of_dominated (F := fun u y => g y * p (u, y))
    (Filter.Eventually.of_forall hm) hd hi ?_, hi.mono' (hm x) hd.self_of_nhds⟩
  filter_upwards [fiberContinuity_ae h hx] with y hy
  exact hy.const_mul (g y)

private lemma fiberContinuity_marginal (h : Regular p r) :
    ContinuousOn (marginal p) (box d r) := by
  have hb (y : Vec k) : |(1 : ℝ)| ≤ 1 + sqNorm y := by
    rw [abs_one]
    have hs : 0 ≤ sqNorm y := Finset.sum_nonneg fun _ _ => sq_nonneg _
    exact le_add_of_nonneg_right hs
  apply continuousOn_of_forall_continuousAt
  intro x hx
  change ContinuousAt (fun u => ∫ y, p (u, y)) x
  simpa only [one_mul] using
    (fiberContinuity_raw h (fun _ => 1) measurable_const hb hx).1

private lemma fiberContinuity_moment (h : Regular p r) (g : Vec k → ℝ)
    (hg : Measurable g) (hb : ∀ y, |g y| ≤ 1 + sqNorm y) :
    ContinuousOn (fun x => ∫ y, g y * fiber p x y) (box d r) ∧
      ∀ x ∈ box d r, Integrable (fun y => g y * fiber p x y) := by
  have hc : ContinuousOn (fun x => ∫ y, g y * p (x, y)) (box d r) :=
    continuousOn_of_forall_continuousAt fun _ hx =>
      (fiberContinuity_raw h g hg hb hx).1
  constructor
  · simp_rw [fiber, ← mul_div_assoc, integral_div]
    exact hc.div (fiberContinuity_marginal h) fun x hx => (h.positive x hx).ne'
  · intro x hx
    simp_rw [fiber, ← mul_div_assoc]
    exact (fiberContinuity_raw h g hg hb hx).2.div_const _

private lemma fiberContinuity_sq_le (y : Vec k) (i : Fin k) :
    y i ^ 2 ≤ sqNorm y :=
  Finset.single_le_sum (f := fun j => y j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private lemma fiberContinuity_first (h : Regular p r) (i : Fin k) :
    ContinuousOn (fun x => mean (fiber p x) i) (box d r) ∧
      ∀ x ∈ box d r, Integrable (fun y => y i * fiber p x y) := by
  refine fiberContinuity_moment h (fun y => y i) (by fun_prop) ?_
  intro y
  change |y i| ≤ 1 + sqNorm y
  linarith [fiberContinuity_sq_le y i, sq_nonneg (|y i| - 1), sq_abs (y i),
    abs_nonneg (y i)]

private lemma fiberContinuity_second (h : Regular p r) (i j : Fin k) :
    ContinuousOn (fun x => ∫ y, y i * y j * fiber p x y) (box d r) ∧
      ∀ x ∈ box d r, Integrable (fun y => y i * y j * fiber p x y) := by
  refine fiberContinuity_moment h (fun y => y i * y j) (by fun_prop) ?_
  intro y
  change |y i * y j| ≤ 1 + sqNorm y
  rw [abs_mul]
  have ht := two_mul_le_add_sq |y i| |y j|
  rw [sq_abs, sq_abs] at ht
  linarith [fiberContinuity_sq_le y i, fiberContinuity_sq_le y j]

private lemma fiberContinuity_center (f : Vec k → ℝ) (hf : (∫ y, f y) = 1)
    (i j : Fin k) (hi : Integrable (fun y => y i * f y))
    (hj : Integrable (fun y => y j * f y)) (hij : Integrable (fun y => y i * y j * f y)) :
    cov f i j = (∫ y, y i * y j * f y) - mean f i * mean f j := by
  have hi₀ : Integrable f := integrable_of_integral_eq_one hf
  have he : (fun y => (y i - mean f i) * (y j - mean f j) * f y) =
      fun y => y i * y j * f y - (y i * f y) * mean f j -
        (y j * f y) * mean f i + f y * (mean f i * mean f j) := by
    funext y
    ring
  rw [cov, Matrix.of_apply, he,
    integral_add ((hij.sub' (hi.mul_const _)).sub' (hj.mul_const _)) (hi₀.mul_const _),
    integral_sub (hij.sub' (hi.mul_const _)) (hj.mul_const _),
    integral_sub hij (hi.mul_const _), integral_mul_const, integral_mul_const,
    integral_mul_const, hf]
  unfold mean
  ring

theorem Regular.mean_continuous (h : Regular p r) :
    ContinuousOn (fun x => mean (fiber p x)) (box d r) := by
  exact continuousOn_pi.mpr fun i => (fiberContinuity_first h i).1

theorem Regular.cov_continuous (h : Regular p r) :
    ContinuousOn (fun x => cov (fiber p x)) (box d r) := by
  change ContinuousOn (fun x (i j : Fin k) => cov (fiber p x) i j) (box d r)
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  obtain ⟨hi, hi'⟩ := fiberContinuity_first h i
  obtain ⟨hj, hj'⟩ := fiberContinuity_first h j
  obtain ⟨hij, hij'⟩ := fiberContinuity_second h i j
  refine (hij.sub (hi.mul hj)).congr ?_
  intro x hx
  exact fiberContinuity_center (fiber p x) (h.fiber_law hx).2.2.2.1 i j
    (hi' x hx) (hj' x hx) (hij' x hx)

end CubeMarginal
