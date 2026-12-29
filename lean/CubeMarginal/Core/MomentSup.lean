-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CubeMarginal

open scoped ENNReal

/-! We use a midpoint inequality on the cube. If `f x ≤ g ((x + y) / 2)`
for every pair of points in the cube, then `E[f²] ≤ E[g]²` for nonnegative
continuous functions. The one-dimensional inequality tensorizes with constant
one. Applying it to a power of the supremum gives the required moment bound. -/

-- The supplied build log contains no Lean diagnostics. Compilation remains unverified.

private lemma momentSup_cube_eq (d : ℕ) :
    cube d = Icc (fun _ : Fin d => (-1 : ℝ)) (fun _ => (1 : ℝ)) := by
  ext x
  simp only [cube, mem_Icc, mem_setOf_eq, Pi.le_def, abs_le]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩,
    fun ⟨h₁, h₂⟩ i => ⟨h₁ i, h₂ i⟩⟩

private lemma momentSup_compact (d : ℕ) : IsCompact (cube d) := by
  rw [momentSup_cube_eq]
  exact isCompact_Icc

private lemma momentSup_ae (d : ℕ) : ∀ᵐ x ∂cubeProb d, x ∈ cube d := by
  unfold cubeProb
  exact Measure.ae_smul_measure
    (ae_restrict_mem (momentSup_compact d).measurableSet) _

private lemma momentSup_int {d : ℕ} {f : Vec d → ℝ} (hf : Continuous f) :
    Integrable f (cubeProb d) :=
  (hf.continuousOn.integrableOn_compact (μ := volume)
    (momentSup_compact d)).smul_measure (by simp)

private lemma momentSup_intervalProb :
    IsProbabilityMeasure
      ((2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1)) := by
  refine ⟨?_⟩
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    Real.volume_Icc, show (1 : ℝ) - -1 = 2 by norm_num, ENNReal.ofReal_ofNat]
  exact ENNReal.inv_mul_cancel (by norm_num) (by finiteness)

private lemma momentSup_pi (d : ℕ) :
    Measure.pi (fun _ : Fin d =>
      (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1)) = cubeProb d := by
  letI := momentSup_intervalProb
  rw [cubeProb, ENNReal.inv_pow, momentSup_cube_eq, ← pi_univ_Icc,
    volume_pi, Measure.restrict_pi_pi]
  apply Measure.pi_eq
  intro s _
  simp only [Measure.smul_apply, smul_eq_mul, Measure.pi_pi,
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

private lemma momentSup_prob (d : ℕ) : IsProbabilityMeasure (cubeProb d) := by
  letI := momentSup_intervalProb
  rw [← momentSup_pi d]
  infer_instance

private lemma momentSup_zero_avg (f : Vec 0 → ℝ) :
    (∫ x, f x ∂cubeProb 0) = f 0 := by
  letI := momentSup_prob 0
  refine integral_eq_const (ae_of_all _ fun x => ?_)
  have hx : x = 0 := funext fun i => Fin.elim0 i
  exact congrArg f hx

private lemma momentSup_interval (f : ℝ → ℝ) :
    (∫ t, f t ∂((2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1))) =
      (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, f t := by
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    smul_eq_mul, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma momentSup_split {d : ℕ} {f : Vec (d + 1) → ℝ}
    (hf : Continuous f) :
    (∫ x, f x ∂cubeProb (d + 1)) =
      (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, ∫ y, f (Fin.cons t y) ∂cubeProb d := by
  let μ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • volume.restrict (Icc (-1 : ℝ) 1)
  letI : IsProbabilityMeasure μ := momentSup_intervalProb
  have hpi (n : ℕ) : cubeProb n = Measure.pi (fun _ : Fin n => μ) :=
    (momentSup_pi n).symm
  have hp := (measurePreserving_piFinSuccAbove
    (fun _ : Fin (d + 1) => μ) 0).symm
  have hi := momentSup_int hf
  rw [hpi (d + 1)] at hi
  have hh := (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hi
  have he :
      (∫ x, f x ∂cubeProb (d + 1)) =
        ∫ t, ∫ y, f (Fin.cons t y) ∂cubeProb d ∂μ := by
    rw [hpi (d + 1), hpi d, ← hp.integral_comp']
    refine (integral_prod _ hh).trans ?_
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  exact he.trans (momentSup_interval
    (fun t => ∫ y, f (Fin.cons t y) ∂cubeProb d))

private lemma momentSup_cons_cont (d : ℕ) :
    Continuous (fun p : ℝ × Vec d => (Fin.cons p.1 p.2 : Vec (d + 1))) := by
  apply continuous_pi
  intro i
  cases i using Fin.cases <;> simp <;> fun_prop

private lemma momentSup_avg {d : ℕ} {f : Vec (d + 1) → ℝ}
    (hf : Continuous f) :
    Continuous (fun t : ℝ => ∫ y, f (Fin.cons t y) ∂cubeProb d) := by
  simp_rw [cubeProb, integral_smul_measure, smul_eq_mul]
  exact continuous_const.mul (continuous_parametric_integral_of_continuous
    (f := fun (t : ℝ) (y : Vec d) => f (Fin.cons t y))
    (hf.comp (momentSup_cons_cont d)) (momentSup_compact d))

/-- Of the two half-interval images of `x`, one is also reachable
as a midpoint from `t`. -/
private lemma momentSup_pair {f g : ℝ → ℝ}
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      f x ≤ g (x / 2 + y / 2))
    {x t : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (-1 : ℝ) 1) :
    f x + f t ≤ g (x / 2 + (-1) / 2) + g (x / 2 + 1 / 2) := by
  rcases le_total x t with hxt | htx
  · have hy : x + 1 - t ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith only [hx.1, ht.2], by linarith only [hxt]⟩
    have hh := h t ht (x + 1 - t) hy
    rw [show t / 2 + (x + 1 - t) / 2 = x / 2 + 1 / 2 by ring] at hh
    exact add_le_add (h x hx (-1) ⟨le_rfl, by norm_num⟩) hh
  · have hy : x - 1 - t ∈ Icc (-1 : ℝ) 1 :=
      ⟨by linarith only [htx], by linarith only [hx.2, ht.1]⟩
    have hh := h t ht (x - 1 - t) hy
    rw [show t / 2 + (x - 1 - t) / 2 = x / 2 + (-1) / 2 by ring] at hh
    rw [add_comm (f x) (f t)]
    exact add_le_add hh (h x hx 1 ⟨by norm_num, le_rfl⟩)

/-- The two affine substitutions cover the left and right halves
of the interval, respectively. -/
private lemma momentSup_halves {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ x in (-1 : ℝ)..1, g (x / 2 + (-1) / 2)) +
      (∫ x in (-1 : ℝ)..1, g (x / 2 + 1 / 2)) =
      2 * ∫ x in (-1 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_comp_div_add g
      (by norm_num : (2 : ℝ) ≠ 0) ((-1 : ℝ) / 2),
    intervalIntegral.integral_comp_div_add g
      (by norm_num : (2 : ℝ) ≠ 0) (1 / 2)]
  norm_num [smul_eq_mul]
  have hs := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hg.intervalIntegrable (-1) 0) (hg.intervalIntegrable 0 1)
  linarith only [hs]

private lemma momentSup_line_bound {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      f x ≤ g (x / 2 + y / 2))
    {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (∫ x in (-1 : ℝ)..1, f x) + 2 * f t ≤
      2 * ∫ x in (-1 : ℝ)..1, g x := by
  have hi : IntervalIntegrable f volume (-1) 1 := hf.intervalIntegrable _ _
  have hc : IntervalIntegrable (fun _ : ℝ => f t) volume (-1) 1 :=
    intervalIntegrable_const
  have hl : IntervalIntegrable
      (fun x : ℝ => g (x / 2 + (-1) / 2)) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hr : IntervalIntegrable
      (fun x : ℝ => g (x / 2 + 1 / 2)) volume (-1) 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hm := intervalIntegral.integral_mono_on
    (by norm_num : (-1 : ℝ) ≤ 1) (hi.add hc) (hl.add hr)
    (fun x hx => momentSup_pair h hx ht)
  rw [intervalIntegral.integral_add hi hc, intervalIntegral.integral_const,
    intervalIntegral.integral_add hl hr, momentSup_halves hg,
    show (1 : ℝ) - -1 = 2 by norm_num, smul_eq_mul] at hm
  exact hm

/-- The midpoint inequality for the uniform probability on an interval. -/
private lemma momentSup_line {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hn : ∀ x, 0 ≤ f x)
    (h : ∀ x ∈ Icc (-1 : ℝ) 1, ∀ y ∈ Icc (-1 : ℝ) 1,
      f x ≤ g (x / 2 + y / 2)) :
    (2 : ℝ)⁻¹ * (∫ x in (-1 : ℝ)..1, f x ^ 2) ≤
      ((2 : ℝ)⁻¹ * ∫ x in (-1 : ℝ)..1, g x) ^ 2 := by
  let a := ∫ x in (-1 : ℝ)..1, f x
  let b := ∫ x in (-1 : ℝ)..1, g x
  have hsq : IntervalIntegrable (fun t => f t ^ 2) volume (-1) 1 :=
    (hf.pow 2).intervalIntegrable _ _
  have hmul : IntervalIntegrable
      (fun t => (b - a / 2) * f t) volume (-1) 1 :=
    (continuous_const.mul hf).intervalIntegrable _ _
  have hi :
      (∫ t in (-1 : ℝ)..1, f t ^ 2) ≤
        ∫ t in (-1 : ℝ)..1, (b - a / 2) * f t := by
    refine intervalIntegral.integral_mono_on (by norm_num) hsq hmul ?_
    intro t ht
    change f t ^ 2 ≤ (b - a / 2) * f t
    rw [sq]
    refine mul_le_mul_of_nonneg_right ?_ (hn t)
    have hp : a + 2 * f t ≤ 2 * b := momentSup_line_bound hf hg h ht
    linarith only [hp]
  rw [intervalIntegral.integral_const_mul] at hi
  change (∫ t in (-1 : ℝ)..1, f t ^ 2) ≤ (b - a / 2) * a at hi
  change (2 : ℝ)⁻¹ * (∫ t in (-1 : ℝ)..1, f t ^ 2) ≤
    ((2 : ℝ)⁻¹ * b) ^ 2
  linear_combination hi / 2 + sq_nonneg (a - b) / 4

private lemma momentSup_cons {d : ℕ} {t : ℝ} {x : Vec d}
    (ht : t ∈ Icc (-1 : ℝ) 1) (hx : x ∈ cube d) :
    (Fin.cons t x : Vec (d + 1)) ∈ cube (d + 1) := by
  intro i
  cases i using Fin.cases with
  | zero =>
    simpa only [Fin.cons_zero] using (abs_le.mpr ht : |t| ≤ 1)
  | succ j =>
    simpa only [Fin.cons_succ] using hx j

private lemma momentSup_cons_mid {d : ℕ} (t s : ℝ) (x y : Vec d) :
    (1 / 2 : ℝ) • (Fin.cons t x : Vec (d + 1)) +
      (1 / 2 : ℝ) • (Fin.cons s y : Vec (d + 1)) =
    Fin.cons (t / 2 + s / 2)
      ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
  funext i
  cases i using Fin.cases with
  | zero =>
    simp only [Pi.add_apply, Pi.smul_apply, Fin.cons_zero, smul_eq_mul]
    ring
  | succ j =>
    simp only [Pi.add_apply, Pi.smul_apply, Fin.cons_succ]

/-- Tensorization of the midpoint inequality. The two functions on the
first coordinate are the root mean square of `f` and the mean of `g`
over the remaining coordinates. -/
private lemma momentSup_tensor (d : ℕ) :
    ∀ f g : Vec d → ℝ, Continuous f → Continuous g →
      (∀ x, 0 ≤ f x) → (∀ x, 0 ≤ g x) →
      (∀ x ∈ cube d, ∀ y ∈ cube d,
        f x ≤ g ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) →
      (∫ x, f x ^ 2 ∂cubeProb d) ≤ (∫ x, g x ∂cubeProb d) ^ 2 := by
  induction d with
  | zero =>
    intro f g _ _ hf₀ _ h
    have hx : (0 : Vec 0) ∈ cube 0 := fun i => Fin.elim0 i
    have hfg : f 0 ≤ g 0 := by
      simpa using h 0 hx 0 hx
    rw [momentSup_zero_avg (fun x => f x ^ 2), momentSup_zero_avg g]
    exact pow_le_pow_left₀ (hf₀ 0) hfg 2
  | succ d ih =>
    intro f g hf hg hf₀ hg₀ h
    have hf₂ : Continuous (fun x => f x ^ 2) := hf.pow 2
    let F : ℝ → ℝ := fun t =>
      Real.sqrt (∫ x, f (Fin.cons t x) ^ 2 ∂cubeProb d)
    let G : ℝ → ℝ := fun t =>
      ∫ x, g (Fin.cons t x) ∂cubeProb d
    have hF : Continuous F := (momentSup_avg (d := d) hf₂).sqrt
    have hG : Continuous G := momentSup_avg (d := d) hg
    have hj (t : ℝ) :
        Continuous (fun x : Vec d => (Fin.cons t x : Vec (d + 1))) := by
      have hp : Continuous (fun x : Vec d => (t, x)) :=
        continuous_const.prodMk continuous_id
      exact (momentSup_cons_cont d).comp hp
    have hstep : ∀ t ∈ Icc (-1 : ℝ) 1, ∀ s ∈ Icc (-1 : ℝ) 1,
        F t ≤ G (t / 2 + s / 2) := by
      intro t ht s hs
      change Real.sqrt (∫ x, f (Fin.cons t x) ^ 2 ∂cubeProb d) ≤
        ∫ y, g (Fin.cons (t / 2 + s / 2) y) ∂cubeProb d
      refine Real.sqrt_le_iff.mpr ⟨integral_nonneg (fun _ => hg₀ _), ?_⟩
      refine ih (fun x => f (Fin.cons t x))
        (fun y => g (Fin.cons (t / 2 + s / 2) y))
        (hf.comp (hj t)) (hg.comp (hj (t / 2 + s / 2)))
        (fun _ => hf₀ _) (fun _ => hg₀ _) ?_
      intro x hx y hy
      have hh := h _ (momentSup_cons ht hx) _ (momentSup_cons hs hy)
      rw [momentSup_cons_mid] at hh
      exact hh
    have hF₂ (t : ℝ) :
        F t ^ 2 = ∫ x, f (Fin.cons t x) ^ 2 ∂cubeProb d := by
      unfold F
      exact Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    have hh := momentSup_line hF hG (fun _ => Real.sqrt_nonneg _) hstep
    simp_rw [hF₂] at hh
    rw [momentSup_split (d := d) hf₂, momentSup_split (d := d) hg]
    exact hh

private lemma momentSup_box (d : ℕ) {r : ℝ} (hr : 0 < r) :
    box d r = Metric.ball (0 : Vec d) r := by
  ext x
  change (∀ i, |x i| < r) ↔ x ∈ Metric.ball (0 : Vec d) r
  simp only [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr,
    Real.norm_eq_abs]

private lemma momentSup_sub {d : ℕ} {r : ℝ} (hr : 1 < r) :
    cube d ⊆ box d r :=
  fun _ hx i => (hx i).trans_lt hr

private lemma momentSup_bdd {d : ℕ} {ι : Type} {w : ι → Vec d → ℝ}
    {r B : ℝ}
    (hb : ∀ i, ∀ x ∈ box d r, 0 < w i x ∧ w i x ≤ B)
    {x : Vec d} (hx : x ∈ box d r) :
    BddAbove (range fun i => w i x) := by
  refine ⟨B, ?_⟩
  rintro _ ⟨i, rfl⟩
  exact (hb i x hx).2

/-- All the branches have a common Lipschitz constant on the closed cube.
This also gives a continuous extension of their supremum. -/
private lemma momentSup_extend {d : ℕ} {ι : Type} [Nonempty ι]
    {w : ι → Vec d → ℝ} {r B : ℝ} (hr : 1 < r)
    (hc : ∀ i, ConcaveOn ℝ (box d r) (w i))
    (hb : ∀ i, ∀ x ∈ box d r, 0 < w i x ∧ w i x ≤ B) :
    ∃ u : Vec d → ℝ, Continuous u ∧
      ∀ x ∈ cube d, u x = ⨆ i, w i x := by
  let ε := (r - 1) / 2
  let L := (2 * B / ε).toNNReal
  have hε : 0 < ε := by
    unfold ε
    linarith
  have hε' : 1 < r - ε := by
    unfold ε
    linarith
  have hr₀ : 0 < r := zero_lt_one.trans hr
  have hs : cube d ⊆ Metric.ball (0 : Vec d) (r - ε) := by
    rw [← momentSup_box d (zero_lt_one.trans hε')]
    exact momentSup_sub hε'
  have hl (i : ι) :
      LipschitzOnWith L (w i) (Metric.ball (0 : Vec d) (r - ε)) := by
    have hi : ConcaveOn ℝ (Metric.ball (0 : Vec d) r) (w i) := by
      rw [← momentSup_box d hr₀]
      exact hc i
    refine hi.lipschitzOnWith_of_abs_le (M := B) hε ?_
    intro x hx
    have hx' : x ∈ box d r := by
      rw [momentSup_box d hr₀]
      exact Metric.mem_ball.mpr hx
    rw [abs_of_pos (hb i x hx').1]
    exact (hb i x hx').2
  have hL : LipschitzOnWith L (fun x => ⨆ i, w i x) (cube d) := by
    refine LipschitzOnWith.of_le_add_mul L ?_
    intro x hx y hy
    apply ciSup_le
    intro i
    have hi := (hl i).le_add_mul (hs hx) (hs hy)
    have hy' := le_ciSup (momentSup_bdd hb (momentSup_sub hr hy)) i
    exact hi.trans (add_le_add hy' le_rfl)
  obtain ⟨u, hu, he⟩ := hL.extend_real
  exact ⟨u, hu.continuous, fun x hx => (he hx).symm⟩

private lemma momentSup_mid_mem {d : ℕ} {x y : Vec d}
    (hx : x ∈ cube d) (hy : y ∈ cube d) :
    (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ cube d := by
  intro i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h₁ := abs_le.mp (hx i)
  have h₂ := abs_le.mp (hy i)
  exact abs_le.mpr
    ⟨by linarith only [h₁.1, h₂.1], by linarith only [h₁.2, h₂.2]⟩

private lemma momentSup_dilate {d : ℕ} {ι : Type} [Nonempty ι]
    {w : ι → Vec d → ℝ} {u : Vec d → ℝ} {r B : ℝ} (hr : 1 < r)
    (hc : ∀ i, ConcaveOn ℝ (box d r) (w i))
    (hb : ∀ i, ∀ x ∈ box d r, 0 < w i x ∧ w i x ≤ B)
    (he : ∀ x ∈ cube d, u x = ⨆ i, w i x)
    (x : Vec d) (hx : x ∈ cube d) (y : Vec d) (hy : y ∈ cube d) :
    u x ≤ 2 * u ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
  have hm := momentSup_mid_mem hx hy
  rw [he x hx, he _ hm]
  apply ciSup_le
  intro i
  have hi := (hc i).2 (momentSup_sub hr hx) (momentSup_sub hr hy)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hi
  have hu := le_ciSup (momentSup_bdd hb (momentSup_sub hr hm)) i
  linarith only [hi, hu, (hb i y (momentSup_sub hr hy)).1]

/-- A quadratic estimate for the contribution from an exceptional set.
Taking its measurable hull allows an arbitrary set in the hypothesis. -/
private lemma momentSup_young {d : ℕ} {f : Vec d → ℝ} {s : Set (Vec d)}
    {L : ℝ} (hf : Continuous f) (hL : 0 ≤ L)
    (hs : ∀ x ∈ cube d, x ∉ s → f x ≤ L)
    (a : ℝ) (ha : 0 ≤ a) :
    2 * a * (∫ x, f x ∂cubeProb d) ≤
      (∫ x, f x ^ 2 ∂cubeProb d) + 2 * a * L +
        (cubeProb d).real s * a ^ 2 := by
  letI := momentSup_prob d
  let t := toMeasurable (cubeProb d) s
  have ht : MeasurableSet t := measurableSet_toMeasurable _ _
  have he : (cubeProb d).real t = (cubeProb d).real s := by
    simp only [t, measureReal_def, measure_toMeasurable]
  have hi₂ : Integrable (fun x => f x ^ 2) (cubeProb d) :=
    momentSup_int (hf.pow 2)
  have hiL : Integrable (fun _ : Vec d => 2 * a * L) (cubeProb d) :=
    integrable_const _
  have hi₁₂ : Integrable (fun x => f x ^ 2 + 2 * a * L) (cubeProb d) :=
    hi₂.add hiL
  have hit : Integrable (t.indicator (fun _ : Vec d => a ^ 2)) (cubeProb d) :=
    (integrable_const _).indicator ht
  have hp :
      (∫ x, 2 * a * f x ∂cubeProb d) ≤
        ∫ x, f x ^ 2 + 2 * a * L + t.indicator (fun _ => a ^ 2) x
          ∂cubeProb d := by
    refine integral_mono_ae ((momentSup_int hf).const_mul (2 * a))
      (hi₁₂.add hit) ?_
    filter_upwards [momentSup_ae d] with x hx
    change 2 * a * f x ≤
      f x ^ 2 + 2 * a * L + t.indicator (fun _ => a ^ 2) x
    by_cases hxt : x ∈ t
    · rw [indicator_of_mem hxt]
      linarith only [sq_nonneg (f x - a), mul_nonneg ha hL]
    · rw [indicator_of_notMem hxt]
      have hxs : x ∉ s := fun hxs =>
        hxt (subset_toMeasurable (cubeProb d) s hxs)
      have hh := mul_le_mul_of_nonneg_left (hs x hx hxs)
        (show 0 ≤ 2 * a by positivity)
      linarith only [hh, sq_nonneg (f x)]
  rw [integral_const_mul, integral_add hi₁₂ hit, integral_add hi₂ hiL,
    integral_const, probReal_univ, one_smul, integral_indicator_const _ ht,
    smul_eq_mul, he] at hp
  exact hp

private lemma momentSup_absorb {d : ℕ} {f : Vec d → ℝ} {s : Set (Vec d)}
    {L D : ℝ} (hf : Continuous f) (hL : 0 ≤ L) (hD : 0 < D)
    (h₂ : (∫ x, f x ^ 2 ∂cubeProb d) ≤
      (D * (∫ x, f x ∂cubeProb d)) ^ 2)
    (hb : (cubeProb d).real s ≤ 1 / (4 * D ^ 2))
    (hs : ∀ x ∈ cube d, x ∉ s → f x ≤ L) :
    (∫ x, f x ∂cubeProb d) ≤ 2 * L := by
  let M := ∫ x, f x ∂cubeProb d
  change M ≤ 2 * L
  rcases le_or_gt M 0 with hm | hm
  · exact hm.trans (by positivity)
  have ha : 0 < 2 * D ^ 2 * M := by positivity
  have hy := momentSup_young hf hL hs (2 * D ^ 2 * M) ha.le
  have hb' := (le_div_iff₀ (show 0 < 4 * D ^ 2 by positivity)).mp hb
  have he := mul_le_mul_of_nonneg_right hb' (sq_nonneg (D * M))
  change 2 * (2 * D ^ 2 * M) * M ≤
    (∫ x, f x ^ 2 ∂cubeProb d) + 2 * (2 * D ^ 2 * M) * L +
      (cubeProb d).real s * (2 * D ^ 2 * M) ^ 2 at hy
  change (∫ x, f x ^ 2 ∂cubeProb d) ≤ (D * M) ^ 2 at h₂
  refine le_of_mul_le_mul_left ?_ ha
  linear_combination hy + h₂ + he

/-- Dimension-free moments of a supremum of positive concave functions on the cube which
is bounded outside a small set. The functions are positive and concave on a larger cube. -/
theorem sup_concave_moment (q : ℕ) : ∃ b C : ℝ, 0 < b ∧ 0 < C ∧
    ∀ (d : ℕ) (ι : Type) (w : ι → Vec d → ℝ) (r B K : ℝ), Nonempty ι → 1 < r → 0 < K →
      (∀ i, ConcaveOn ℝ (box d r) (w i)) → (∀ i, ∀ x ∈ box d r, 0 < w i x ∧ w i x ≤ B) →
      (cubeProb d).real {x | K < ⨆ i, w i x} ≤ b →
        (∫ x, (⨆ i, w i x) ^ (2 * q) ∂cubeProb d) ≤ C * K ^ (2 * q) := by
  let n := 2 * q
  let D : ℝ := 2 ^ n
  have hD : 0 < D := by
    unfold D
    positivity
  refine ⟨1 / (4 * D ^ 2), 2, by positivity, by norm_num, ?_⟩
  intro d ι w r B K hι hr hK hc hb hsmall
  letI : Nonempty ι := hι
  obtain ⟨u, hu, he⟩ := momentSup_extend hr hc hb
  have hu₀ (x : Vec d) (hx : x ∈ cube d) : 0 ≤ u x := by
    rw [he x hx]
    have hx' := momentSup_sub hr hx
    let i := Classical.arbitrary ι
    exact (hb i x hx').1.le.trans (le_ciSup (momentSup_bdd hb hx') i)
  let f : Vec d → ℝ := fun x => u x ^ n
  have hf : Continuous f := hu.pow n
  have hf₀ (x : Vec d) : 0 ≤ f x := by
    change 0 ≤ u x ^ (2 * q)
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg _) _
  have hg : Continuous (fun x => D * f x) := continuous_const.mul hf
  have hcomp : ∀ x ∈ cube d, ∀ y ∈ cube d,
      f x ≤ D * f ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := by
    intro x hx y hy
    change u x ^ n ≤ (2 : ℝ) ^ n *
      u ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) ^ n
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hu₀ x hx)
      (momentSup_dilate hr hc hb he x hx y hy) n
  have h₂ := momentSup_tensor d f (fun x => D * f x) hf hg hf₀
    (fun x => mul_nonneg hD.le (hf₀ x)) hcomp
  rw [integral_const_mul] at h₂
  have heq :
      (∫ x, (⨆ i, w i x) ^ (2 * q) ∂cubeProb d) =
        ∫ x, f x ∂cubeProb d := by
    apply integral_congr_ae
    filter_upwards [momentSup_ae d] with x hx
    exact congrArg (fun t : ℝ => t ^ n) (he x hx).symm
  rw [heq]
  refine momentSup_absorb hf (pow_nonneg hK.le n) hD h₂ hsmall ?_
  intro x hx hxs
  change ¬ (K < ⨆ i, w i x) at hxs
  change u x ^ n ≤ K ^ n
  refine pow_le_pow_left₀ (hu₀ x hx) ?_ n
  rw [he x hx]
  exact le_of_not_gt hxs

end CubeMarginal
