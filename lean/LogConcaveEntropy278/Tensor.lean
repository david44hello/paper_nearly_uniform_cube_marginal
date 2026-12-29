-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Basic

@[expose] public section
noncomputable section
open MeasureTheory

namespace LogConcaveEntropy278

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} [SFinite μ] [SFinite ν]
  {f : X → ℝ} {g : Y → ℝ}

/-- Splitting the weighted logarithm also works where either factor vanishes. -/
private lemma mul_log_factor (a b : ℝ) :
    a * b * Real.log (a * b) = a * Real.log a * b + a * (b * Real.log b) := by
  simpa only [Real.negMulLog_eq_neg, mul_neg, ← neg_add, neg_inj, mul_comm b (a * Real.log a)]
    using Real.negMulLog_mul a b

/-- Independent densities with finite entropy give a product law with finite entropy. -/
theorem Law.prod (hf : Law μ f) (hg : Law ν g) :
    Law (μ.prod ν) (fun z => f z.1 * g z.2) where
  nonneg z := mul_nonneg (hf.nonneg z.1) (hg.nonneg z.2)
  integrable := hf.integrable.mul_prod hg.integrable
  mass := by rw [integral_prod_mul, hf.mass, hg.mass, one_mul]
  logInt := by
    simp_rw [mul_log_factor]
    exact (hf.logInt.mul_prod hg.integrable).add (hf.integrable.mul_prod hg.logInt)

/-- Differential entropy is additive for independent densities. -/
theorem entropy_prod (hf : Law μ f) (hg : Law ν g) :
    entropy (μ.prod ν) (fun z => f z.1 * g z.2) = entropy μ f + entropy ν g := by
  unfold entropy
  simp_rw [mul_log_factor]
  rw [integral_add (hf.logInt.mul_prod hg.integrable) (hf.integrable.mul_prod hg.logInt),
    integral_prod_mul (fun x => f x * Real.log (f x)) g,
    integral_prod_mul f (fun y => g y * Real.log (g y)), hg.mass, hf.mass, mul_one, one_mul,
    neg_add]

variable {p : X × Y → ℝ}

/-- Integrating a function of the first coordinate against a joint density
reduces to integrating it against the first marginal, also in absolute value. -/
private lemma integral_mul_fst_of_marginal
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀ z, 0 ≤ p z)
    (hm : ∀ᵐ x ∂μ, (∫ y, p (x, y) ∂ν) = f x)
    {w : X → ℝ} (hw : AEMeasurable w μ) (hi : Integrable (fun x => f x * w x) μ) :
    Integrable (fun z => p z * w z.1) (μ.prod ν) ∧
      (∫ z, p z * w z.1 ∂μ.prod ν) = ∫ x, f x * w x ∂μ := by
  have hint : Integrable (fun z => p z * w z.1) (μ.prod ν) := by
    have hmeas : AEStronglyMeasurable (fun z => p z * w z.1) (μ.prod ν) :=
      hp.aestronglyMeasurable.mul hw.aestronglyMeasurable.comp_fst
    refine (integrable_prod_iff hmeas).2 ⟨?_, hi.norm.congr ?_⟩
    · filter_upwards [hp.prod_right_ae] with x hx
      exact hx.mul_const (w x)
    · filter_upwards [hm] with x hx
      change ‖f x * w x‖ = ∫ y, ‖p (x, y) * w x‖ ∂ν
      have hfx : 0 ≤ f x := hx ▸ integral_nonneg fun y => hp0 (x, y)
      simp_rw [norm_mul, Real.norm_of_nonneg hfx, Real.norm_of_nonneg (hp0 _)]
      rw [integral_mul_const, hx]
  refine ⟨hint, ?_⟩
  rw [integral_prod _ hint]
  apply integral_congr_ae
  filter_upwards [hm] with x hx
  exact (integral_mul_const (w x) (fun y => p (x, y))).trans (congrArg (· * w x) hx)

/-- The joint density gives no mass to the zero set of either marginal. -/
private lemma fst_marginal_ne_zero_ae
    (hp : Integrable p (μ.prod ν)) (hp0 : ∀ z, 0 ≤ p z)
    (hm : ∀ᵐ x ∂μ, (∫ y, p (x, y) ∂ν) = f x) :
    ∀ᵐ z ∂μ.prod ν, p z ≠ 0 → f z.1 ≠ 0 := by
  have hf : Integrable f μ := hp.integral_prod_left.congr hm
  let w : ℝ → ℝ := fun t => if t = 0 then 1 else 0
  have hw : Measurable w :=
    Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
  have hz : (fun x => f x * w (f x)) = 0 := by
    funext x
    by_cases hx : f x = 0 <;> simp [w, hx]
  have h0 : Integrable (fun x => f x * w (f x)) μ := hz.symm ▸ integrable_zero _ _ _
  obtain ⟨hi, he⟩ := integral_mul_fst_of_marginal hp hp0 hm
    (hw.comp_aemeasurable hf.aemeasurable) h0
  have hn : 0 ≤ fun z => p z * w (f z.1) := by
    intro z
    exact mul_nonneg (hp0 z) (by unfold w; split <;> norm_num)
  have heq : (fun z => p z * w (f z.1)) =ᵐ[μ.prod ν] 0 := by
    apply (integral_eq_zero_iff_of_nonneg hn hi).mp
    refine he.trans ?_
    change (∫ x, f x * w (f x) ∂μ) = 0
    rw [hz]
    simp
  filter_upwards [heq] with z h
  intro hne hzero
  exact hne (by simpa [w, hzero] using h)

section Conditional

variable {k : X → Y → ℝ}

/-- Build the joint law from a marginal and a normalized conditional density.
Only the joint density needs to be measurable. The integrability assumption
on the conditional logarithm includes the weight of the marginal. -/
theorem Law.conditional (hf : Law μ f)
    (hk0 : ∀ x, f x ≠ 0 → ∀ y, 0 ≤ k x y)
    (hk : ∀ᵐ x ∂μ, f x ≠ 0 → (∫ y, k x y ∂ν) = 1)
    (hmeas : AEStronglyMeasurable (fun z : X × Y => f z.1 * k z.1 z.2) (μ.prod ν))
    (hint : Integrable (fun z : X × Y =>
      f z.1 * (k z.1 z.2 * Real.log (k z.1 z.2))) (μ.prod ν)) :
    Law (μ.prod ν) (fun z => f z.1 * k z.1 z.2) := by
  let q : X × Y → ℝ := fun z => f z.1 * k z.1 z.2
  have hq0 : ∀ z, 0 ≤ q z := by
    rintro ⟨x, y⟩
    by_cases h : f x = 0
    · simp [q, h]
    exact mul_nonneg (hf.nonneg x) (hk0 x h y)
  have hm : ∀ᵐ x ∂μ, (∫ y, q (x, y) ∂ν) = f x := by
    filter_upwards [hk] with x hx
    by_cases h : f x = 0
    · simp [q, h]
    simp only [q, integral_const_mul, hx h, mul_one]
  have hq : Integrable q (μ.prod ν) := by
    refine (integrable_prod_iff (f := q) hmeas).2 ⟨?_, hf.integrable.congr ?_⟩
    · filter_upwards [hm] with x hx
      by_cases h : f x = 0
      · simp [q, h]
      exact Integrable.of_integral_ne_zero (hx.symm ▸ h)
    · filter_upwards [hm] with x hx
      simpa only [Real.norm_of_nonneg (hq0 _)] using hx.symm
  refine ⟨hq0, hq, ?_, ?_⟩
  · exact (integral_prod q hq).trans ((integral_congr_ae hm).trans hf.mass)
  · have hfst := (integral_mul_fst_of_marginal hq hq0 hm hf.integrable.aemeasurable.log
      hf.logInt).1
    refine (hfst.add hint).congr (Filter.Eventually.of_forall fun z => ?_)
    change q z * Real.log (f z.1) + f z.1 * (k z.1 z.2 * Real.log (k z.1 z.2)) =
      q z * Real.log (q z)
    unfold q
    rw [mul_log_factor, mul_right_comm (f z.1) (k z.1 z.2)]

/-- A normalized factor of a joint law is itself a law on almost every
fiber of nonzero marginal weight. In particular its log integral is finite. -/
theorem Law.conditional_ae
    (hp : Law (μ.prod ν) (fun z => f z.1 * k z.1 z.2))
    (hk : ∀ᵐ x ∂μ, f x ≠ 0 → (∫ y, k x y ∂ν) = 1) :
    ∀ᵐ x ∂μ, f x ≠ 0 → Law ν (k x) := by
  filter_upwards [hk, hp.logInt.prod_right_ae] with x hx hint hne
  have hm := hx hne
  have hi : Integrable (k x) ν := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  have hpos : 0 < f x := by
    have hn : 0 ≤ ∫ y, f x * k x y ∂ν := integral_nonneg fun y => hp.nonneg (x, y)
    rw [integral_const_mul, hm, mul_one] at hn
    exact hn.lt_of_ne hne.symm
  refine ⟨fun y => nonneg_of_mul_nonneg_right (hp.nonneg (x, y)) hpos, hi, hm, ?_⟩
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hne) _).mp
  refine (hint.sub (hi.const_mul (f x * Real.log (f x)))).congr ?_
  filter_upwards with y
  simp only [Pi.sub_apply, mul_log_factor, add_sub_cancel_left]

/-- Subtract the joint log integral on each fiber from its marginal term.
Only fibers with nonzero marginal weight require normalization. -/
private lemma conditional_entropy_eq_ae
    (hk : ∀ᵐ x ∂μ, f x ≠ 0 → (∫ y, k x y ∂ν) = 1)
    (hjoint : Integrable (fun z : X × Y =>
      f z.1 * k z.1 z.2 * Real.log (f z.1 * k z.1 z.2)) (μ.prod ν)) :
    (fun x => f x * entropy ν (k x)) =ᵐ[μ] fun x =>
      f x * Real.log (f x) - ∫ y, f x * k x y * Real.log (f x * k x y) ∂ν := by
  filter_upwards [hk, hjoint.prod_right_ae] with x hx hint
  by_cases h0 : f x = 0
  · simp [h0]
  have hm := hx h0
  have hi : Integrable (k x) ν := Integrable.of_integral_ne_zero (hm.trans_ne one_ne_zero)
  calc
    f x * entropy ν (k x) = ∫ y, -(f x * (k x y * Real.log (k x y))) ∂ν := by
      rw [entropy, integral_neg, integral_const_mul, mul_neg]
    _ = ∫ y, f x * Real.log (f x) * k x y -
          f x * k x y * Real.log (f x * k x y) ∂ν := by
      simp_rw [mul_log_factor, sub_add_cancel_left]
    _ = _ := by
      rw [integral_sub (hi.const_mul _) hint, integral_const_mul, hm, mul_one]

/-- Finite marginal and joint log integrals ensure integrability of the
conditional entropy weighted by the marginal density. -/
theorem integrable_conditional_entropy
    (hf : Integrable (fun x => f x * Real.log (f x)) μ)
    (hk : ∀ᵐ x ∂μ, f x ≠ 0 → (∫ y, k x y ∂ν) = 1)
    (hjoint : Integrable (fun z : X × Y =>
      f z.1 * k z.1 z.2 * Real.log (f z.1 * k z.1 z.2)) (μ.prod ν)) :
    Integrable (fun x => f x * entropy ν (k x)) μ :=
  (hf.sub hjoint.integral_prod_left).congr (conditional_entropy_eq_ae hk hjoint).symm

/-- Differential entropy of a joint density is the marginal entropy plus
the expected conditional entropy. No normalization is needed on zero fibers. -/
theorem entropy_chain_rule
    (hf : Integrable (fun x => f x * Real.log (f x)) μ)
    (hk : ∀ᵐ x ∂μ, f x ≠ 0 → (∫ y, k x y ∂ν) = 1)
    (hjoint : Integrable (fun z : X × Y =>
      f z.1 * k z.1 z.2 * Real.log (f z.1 * k z.1 z.2)) (μ.prod ν)) :
    entropy (μ.prod ν) (fun z => f z.1 * k z.1 z.2) =
      entropy μ f + ∫ x, f x * entropy ν (k x) ∂μ := by
  rw [integral_congr_ae (conditional_entropy_eq_ae hk hjoint),
    integral_sub hf hjoint.integral_prod_left]
  unfold entropy
  rw [integral_prod _ hjoint]
  ring

end Conditional

/-- Chain rule with the conditional density obtained from the joint density
and its first marginal. On zero fibers the quotient has zero weight. -/
theorem entropy_chain_rule_of_marginal (hp : Law (μ.prod ν) p)
    (hf : Integrable (fun x => f x * Real.log (f x)) μ)
    (hm : ∀ᵐ x ∂μ, (∫ y, p (x, y) ∂ν) = f x) :
    entropy (μ.prod ν) p =
      entropy μ f + ∫ x, f x * entropy ν (fun y => p (x, y) / f x) ∂μ := by
  let k : X → Y → ℝ := fun x y => p (x, y) / f x
  have hk : ∀ᵐ x ∂μ, f x ≠ 0 → (∫ y, k x y ∂ν) = 1 := by
    filter_upwards [hm] with x hx hne
    unfold k
    rw [integral_div, hx, div_self hne]
  have hlog : (fun z => p z * Real.log (p z)) =ᵐ[μ.prod ν] fun z =>
      f z.1 * k z.1 z.2 * Real.log (f z.1 * k z.1 z.2) := by
    filter_upwards [fst_marginal_ne_zero_ae hp.integrable hp.nonneg hm] with z hz
    by_cases h : p z = 0
    · simp [k, h]
    simp only [k, Prod.mk.eta, mul_div_cancel₀ _ (hz h)]
  exact (congrArg Neg.neg (integral_congr_ae hlog)).trans
    (entropy_chain_rule hf hk (hp.logInt.congr hlog))

section Subadditivity

/-- The strict tangent inequality for `t ↦ t * log t` at the product of
the two marginal densities. Its equality criterion also covers zero densities. -/
private lemma entropy_tangent {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hab : a ≠ 0 → b ≠ 0) (hac : a ≠ 0 → c ≠ 0) :
    0 ≤ a * Real.log a - (a * Real.log b + a * Real.log c) + (b * c - a) ∧
    (a * Real.log a - (a * Real.log b + a * Real.log c) + (b * c - a) = 0 ↔
      a = b * c) := by
  by_cases he : a = b * c
  · subst a
    have h : b * c * Real.log (b * c) = b * c * Real.log b + b * c * Real.log c := by
      rw [mul_log_factor]
      ring
    simp [h]
  have hlt : 0 < a * Real.log a - (a * Real.log b + a * Real.log c) + (b * c - a) := by
    by_cases h : a = 0
    · subst a
      simpa using (mul_nonneg hb hc).lt_of_ne he
    have ha' := ha.lt_of_ne (Ne.symm h)
    have hbc := mul_pos (hb.lt_of_ne (hab h).symm) (hc.lt_of_ne (hac h).symm)
    have hne : b * c / a ≠ 1 := mt (div_eq_one_iff_eq h).mp (Ne.symm he)
    have ht := mul_lt_mul_of_pos_left
      (Real.log_lt_sub_one_of_pos (div_pos hbc ha') hne) ha'
    rw [Real.log_div hbc.ne' h, Real.log_mul (hab h) (hac h), mul_sub a (_ / a),
      mul_div_cancel₀ _ h] at ht
    linarith only [ht]
  exact ⟨hlt.le, iff_of_false hlt.ne' he⟩

variable (hp : Law (μ.prod ν) p)
  (hf : Integrable (fun x => f x * Real.log (f x)) μ)
  (hg : Integrable (fun y => g y * Real.log (g y)) ν)
  (hmf : ∀ᵐ x ∂μ, (∫ y, p (x, y) ∂ν) = f x)
  (hmg : ∀ᵐ y ∂ν, (∫ x, p (x, y) ∂μ) = g y)

include hp hf hg hmf hmg

private lemma entropy_subadditive_and_eq :
    entropy (μ.prod ν) p ≤ entropy μ f + entropy ν g ∧
      (entropy (μ.prod ν) p = entropy μ f + entropy ν g ↔
        p =ᵐ[μ.prod ν] fun z => f z.1 * g z.2) := by
  have hfx : Integrable f μ := hp.integrable.integral_prod_left.congr hmf
  have hgy : Integrable g ν := hp.integrable.integral_prod_right.congr hmg
  have hprod := hfx.mul_prod hgy
  have hmass : (∫ z, f z.1 * g z.2 ∂μ.prod ν) = 1 := by
    rw [integral_prod_mul, ← integral_congr_ae hmf, ← integral_congr_ae hmg,
      ← integral_prod p hp.integrable, ← integral_prod_symm p hp.integrable, hp.mass, one_mul]
  obtain ⟨hfi, hfe⟩ := integral_mul_fst_of_marginal hp.integrable hp.nonneg hmf
    hfx.aemeasurable.log hf
  obtain ⟨hgi', hge'⟩ := integral_mul_fst_of_marginal hp.integrable.swap
    (fun z => hp.nonneg z.swap) hmg hgy.aemeasurable.log hg
  have hgi : Integrable (fun z => p z * Real.log (g z.2)) (μ.prod ν) := hgi'.swap
  have hge : (∫ z, p z * Real.log (g z.2) ∂μ.prod ν) = ∫ y, g y * Real.log (g y) ∂ν :=
    (integral_prod_swap (fun z : Y × X => p z.swap * Real.log (g z.1))).trans hge'
  have hsum : Integrable (fun z => p z * Real.log (f z.1) + p z * Real.log (g z.2))
      (μ.prod ν) := hfi.add hgi
  let d := fun z : X × Y => p z * Real.log (p z) -
    (p z * Real.log (f z.1) + p z * Real.log (g z.2)) + (f z.1 * g z.2 - p z)
  have hi : Integrable d (μ.prod ν) :=
    (hp.logInt.sub' hsum).add (hprod.sub' hp.integrable)
  have he : (∫ z, d z ∂μ.prod ν) = entropy μ f + entropy ν g - entropy (μ.prod ν) p := by
    unfold d entropy
    rw [integral_add (hp.logInt.sub' hsum) (hprod.sub' hp.integrable),
      integral_sub hp.logInt hsum, integral_add hfi hgi, hfe, hge,
      integral_sub hprod hp.integrable, hmass, hp.mass]
    ring
  have hfn := fst_marginal_ne_zero_ae hp.integrable hp.nonneg hmf
  have hgn := fst_marginal_ne_zero_ae hp.integrable.swap (fun z => hp.nonneg z.swap) hmg
  have ht : ∀ᵐ z ∂μ.prod ν, 0 ≤ d z ∧ (d z = 0 ↔ p z = f z.1 * g z.2) := by
    filter_upwards [hfn, Measure.measurePreserving_swap.quasiMeasurePreserving.ae hgn,
      Measure.quasiMeasurePreserving_fst.ae hmf, Measure.quasiMeasurePreserving_snd.ae hmg]
      with z hz hz' hx hy
    have hfx0 : 0 ≤ f z.1 := hx ▸ integral_nonneg fun y => hp.nonneg (z.1, y)
    have hgy0 : 0 ≤ g z.2 := hy ▸ integral_nonneg fun x => hp.nonneg (x, z.2)
    exact entropy_tangent (hp.nonneg z) hfx0 hgy0 hz hz'
  have hn : 0 ≤ᵐ[μ.prod ν] d := ht.mono fun _ hz => hz.1
  constructor
  · rw [← sub_nonneg, ← he]
    exact integral_nonneg_of_ae hn
  · rw [eq_comm, ← sub_eq_zero, ← he, integral_eq_zero_iff_of_nonneg_ae hn hi]
    exact Filter.eventually_congr (ht.mono fun _ hz => hz.2)

/-- Subadditivity of differential entropy for a joint law and its two
marginals, which may vanish on sets of positive reference measure. -/
theorem entropy_subadditive :
    entropy (μ.prod ν) p ≤ entropy μ f + entropy ν g :=
  (entropy_subadditive_and_eq hp hf hg hmf hmg).1

/-- Equality in subadditivity holds exactly for independent densities. -/
theorem entropy_subadditive_eq_iff :
    entropy (μ.prod ν) p = entropy μ f + entropy ν g ↔
      p =ᵐ[μ.prod ν] fun z => f z.1 * g z.2 :=
  (entropy_subadditive_and_eq hp hf hg hmf hmg).2

/-- Conditioning on the first coordinate cannot increase the average
differential entropy of the second coordinate. -/
theorem conditional_entropy_le :
    (∫ x, f x * entropy ν (fun y => p (x, y) / f x) ∂μ) ≤ entropy ν g := by
  have h := entropy_subadditive hp hf hg hmf hmg
  rw [entropy_chain_rule_of_marginal hp hf hmf] at h
  exact le_of_add_le_add_left h

end Subadditivity

end LogConcaveEntropy278
