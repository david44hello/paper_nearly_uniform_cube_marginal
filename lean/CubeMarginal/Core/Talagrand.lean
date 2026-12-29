-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.OptimalPlan
public import CubeLocal.Brunn.PDEFoundation.FunctionalInequalities.PrekopaLeindler.Induction

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CubeMarginal

section

open scoped ENNReal

variable {k : ℕ}

private lemma talagrand_mass {w : Vec k → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hm : (∫ x, w x) = 1) :
    (∫⁻ x, ENNReal.ofReal (w x)) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_of_integral_eq_one hm)
    (ae_of_all _ hw), hm, ENNReal.ofReal_one]

private lemma talagrand_prob {w : Vec k → ℝ} (hw : ∀ x, 0 ≤ w x)
    (hm : (∫ x, w x) = 1) :
    IsProbabilityMeasure (densityLaw w) := by
  constructor
  rw [densityLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  exact talagrand_mass hw hm

private lemma talagrand_integrable {μ : Measure (Vec k)} {w g : Vec k → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) :
    Integrable g (μ.withDensity fun x => ENNReal.ofReal (w x)) ↔
      Integrable (fun x => g x * w x) μ := by
  rw [integrable_withDensity_iff hw.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hw0 _)]

private lemma talagrand_integral {μ : Measure (Vec k)} {w : Vec k → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (g : Vec k → ℝ) :
    (∫ x, g x ∂μ.withDensity (fun x => ENNReal.ofReal (w x))) =
      ∫ x, g x * w x ∂μ := by
  rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change (ENNReal.ofReal (w x)).toReal • g x = g x * w x
  rw [ENNReal.toReal_ofReal (hw0 x), smul_eq_mul, mul_comm (w x) (g x)]

private lemma talagrand_density_mul {w ρ : Vec k → ℝ}
    (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x) (hρ : Measurable ρ) :
    densityLaw (fun x => ρ x * w x) =
      (densityLaw w).withDensity (fun x => ENNReal.ofReal (ρ x)) := by
  unfold densityLaw
  rw [← withDensity_mul volume hw.ennreal_ofReal hρ.ennreal_ofReal]
  congr 1
  funext x
  change ENNReal.ofReal (ρ x * w x) = ENNReal.ofReal (w x) * ENNReal.ofReal (ρ x)
  rw [mul_comm (ρ x) (w x), ENNReal.ofReal_mul (hw0 x)]

private lemma talagrand_half (p q r : ℝ≥0∞) :
    p ^ (1 / 2 : ℝ) * q ^ (1 - 1 / 2 : ℝ) ≤ r ↔ p * q ≤ r ^ 2 := by
  rw [show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2),
    ← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.rpow_two]

private lemma talagrand_weighted_product {s t u c a b : ℝ}
    (hu : 2 * u ≤ s + t - c) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a * b ≤ Real.exp c) :
    (ENNReal.ofReal (Real.exp (-s)) * ENNReal.ofReal a) *
      (ENNReal.ofReal (Real.exp (-t)) * ENNReal.ofReal b) ≤
      ENNReal.ofReal (Real.exp (-u)) ^ 2 := by
  rw [← ENNReal.ofReal_mul' ha, ← ENNReal.ofReal_mul' hb,
    ← ENNReal.ofReal_mul (mul_nonneg (Real.exp_pos (-s)).le ha),
    ← ENNReal.ofReal_pow (Real.exp_pos (-u)).le]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_mul_mul_comm]
  calc
    _ ≤ (Real.exp (-s) * Real.exp (-t)) * Real.exp c :=
      mul_le_mul_of_nonneg_left hab (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add, ← Real.exp_add, pow_two, ← Real.exp_add, Real.exp_le_exp]
      linarith only [hu]

-- Prékopa–Leindler expressed relative to the probability with density exp (-V).
private lemma talagrand_pl {V : Vec k → ℝ} {α : ℝ} (hV : Continuous V)
    (hc : ∀ x y, V ((1 / 2 : ℝ) • (x + y)) ≤ (V x + V y) / 2 - α * sqNorm (x - y) / 8)
    (hm : (∫ y, Real.exp (-V y)) = 1)
    (f g : Vec k → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y)
    (hfg : ∀ x y, f x * g y ≤ Real.exp (α / 4 * sqNorm (x - y))) :
    (∫⁻ x, ENNReal.ofReal (f x) ∂densityLaw (fun y => Real.exp (-V y))) *
      (∫⁻ y, ENNReal.ofReal (g y) ∂densityLaw (fun y => Real.exp (-V y))) ≤ 1 := by
  let W : Vec k → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-V x))
  have hW : Measurable W := hV.measurable.fun_neg.exp.ennreal_ofReal
  have hmass : (∫⁻ x, W x) = 1 :=
    talagrand_mass (w := fun x => Real.exp (-V x))
      (fun _ => (Real.exp_pos _).le) hm
  have h := PDE.PrekopaLeindlerProof.ennreal_vec k (l := 1 / 2)
    (by norm_num) (by norm_num)
    (hW.mul hf.ennreal_ofReal) (hW.mul hg.ennreal_ofReal) hW (by
      intro x y
      rw [talagrand_half, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num, ← smul_add]
      simp only [Pi.mul_apply, W]
      refine talagrand_weighted_product ?_ (hf0 x) (hg0 y) (hfg x y)
      linarith only [hc x y])
  rw [talagrand_half, hmass, one_pow] at h
  unfold densityLaw
  rw [lintegral_withDensity_eq_lintegral_mul volume hW hf.ennreal_ofReal,
    lintegral_withDensity_eq_lintegral_mul volume hW hg.ennreal_ofReal]
  exact h

private lemma talagrand_sq_measurable (k : ℕ) :
    Measurable (@sqNorm k) := by
  unfold sqNorm
  fun_prop

private lemma talagrand_exp_measurable (k : ℕ) (t : ℝ) :
    Measurable (fun x : Vec k => Real.exp (t * sqNorm x)) := by
  unfold sqNorm
  fun_prop

private lemma talagrand_sq_distance (x y : Vec k) :
    sqNorm x - 2 * sqNorm y ≤ 2 * sqNorm (x - y) := by
  simp only [sqNorm, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  nlinarith only [sq_nonneg (x i - 2 * y i)]

private lemma talagrand_neg_exp (ν : Measure (Vec k)) [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x => Real.exp (-t * sqNorm x)) ν := by
  refine (integrable_const (μ := ν) (1 : ℝ)).mono'
    (talagrand_exp_measurable k (-t)).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
  have hs : 0 ≤ sqNorm x := by
    unfold sqNorm
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hs

-- A measurable exponential which vanishes outside the given full-measure set.
private lemma talagrand_version {μ : Measure (Vec k)} {a : Vec k → ℝ}
    {A : Set (Vec k)} (ha : Integrable a μ) (hA : μ Aᶜ = 0) :
    ∃ f : Vec k → ℝ, Measurable f ∧ (∀ x, 0 ≤ f x) ∧
      (∀ᵐ x ∂μ, f x = Real.exp (a x)) ∧
      ∀ x, f x = 0 ∨ (x ∈ A ∧ f x = Real.exp (a x)) := by
  have hA' : ∀ᵐ x ∂μ, x ∈ A := ae_iff.mpr hA
  have hgood : ∀ᵐ x ∂μ, x ∈ A ∧ a x = ha.aemeasurable.mk a x :=
    hA'.and ha.aemeasurable.ae_eq_mk
  obtain ⟨S, hS, hSm, hs⟩ := hgood.exists_measurable_mem
  refine ⟨S.indicator (fun x => Real.exp (ha.aemeasurable.mk a x)),
    ha.aemeasurable.measurable_mk.exp.indicator hSm,
    Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le), ?_, ?_⟩
  · filter_upwards [hS] with x hx
    rw [Set.indicator_of_mem hx, (hs x hx).2]
  · intro x
    by_cases hx : x ∈ S
    · refine Or.inr ⟨(hs x hx).1, ?_⟩
      rw [Set.indicator_of_mem hx, (hs x hx).2]
    · exact Or.inl (Set.indicator_of_notMem hx _)

-- The exponential of a centered integrable function has integral at least one,
-- including the case where the exponential has infinite integral.
private lemma talagrand_jensen {ν : Measure (Vec k)} [IsProbabilityMeasure ν]
    {b g : Vec k → ℝ} (hb : Integrable b ν) (hb0 : (∫ y, b y ∂ν) = 0)
    (hg : Measurable g) (hg0 : ∀ y, 0 ≤ g y)
    (he : ∀ᵐ y ∂ν, g y = Real.exp (b y)) :
    1 ≤ ∫⁻ y, ENNReal.ofReal (g y) ∂ν := by
  by_cases htop : (∫⁻ y, ENNReal.ofReal (g y) ∂ν) = ∞
  · rw [htop]
    exact le_top
  have hi : Integrable g ν :=
    (lintegral_ofReal_ne_top_iff_integrable (μ := ν)
      hg.aestronglyMeasurable (ae_of_all _ hg0)).mp htop
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hg0),
    ENNReal.one_le_ofReal]
  have hle : ∀ᵐ y ∂ν, b y + 1 ≤ g y := by
    filter_upwards [he] with y hy
    rw [hy]
    exact Real.add_one_le_exp _
  calc
    (1 : ℝ) = ∫ y, b y + 1 ∂ν := by
      rw [integral_add hb (integrable_const _), hb0, integral_const,
        probReal_univ, one_smul, zero_add]
    _ ≤ _ := integral_mono_ae (hb.add (integrable_const (1 : ℝ))) hi hle

-- A pointwise form of the exponential variational bound, with the
-- chi-squared divergence in place of the relative entropy.
private lemma talagrand_scalar (t r : ℝ) (hr : 0 ≤ r) :
    t * r ≤ (r - 1) ^ 2 + Real.exp t - 1 := by
  have he : Real.exp (t / 2) ^ 2 = Real.exp t := by
    rw [pow_two, ← Real.exp_add, add_halves]
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t / 2)) hr
  nlinarith only [h, he, sq_nonneg (Real.exp (t / 2) - r)]

private lemma talagrand_gibbs {μ ν : Measure (Vec k)} [IsProbabilityMeasure ν]
    {ρ a f : Vec k → ℝ}
    (hμ : μ = ν.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x) (h2 : MemLp ρ 2 ν)
    (ha : Integrable a μ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (he : ∀ᵐ x ∂μ, f x = Real.exp (a x))
    (hbound : (∫⁻ x, ENNReal.ofReal (f x) ∂ν) ≤ 1) :
    (∫ x, a x ∂μ) ≤ ∫ x, (ρ x - 1) ^ 2 ∂ν := by
  subst μ
  have hi : Integrable f ν :=
    (lintegral_ofReal_ne_top_iff_integrable (μ := ν)
      hf.aestronglyMeasurable (ae_of_all _ hf0)).mp
      (lt_of_le_of_lt hbound ENNReal.one_lt_top).ne
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hf0),
    ENNReal.ofReal_le_one] at hbound
  have hχ : Integrable (fun x => (ρ x - 1) ^ 2) ν :=
    (h2.sub (memLp_const (1 : ℝ))).integrable_sq
  have haρ : Integrable (fun x => a x * ρ x) ν :=
    (talagrand_integrable hρ h0).mp ha
  have hsum : Integrable (fun x => (ρ x - 1) ^ 2 + f x) ν := hχ.add hi
  rw [ae_withDensity_iff hρ.ennreal_ofReal] at he
  have hpoint : ∀ᵐ x ∂ν, a x * ρ x ≤ (ρ x - 1) ^ 2 + f x - 1 := by
    filter_upwards [he] with x hx
    rcases (h0 x).eq_or_lt with hz | hp
    · rw [← hz]
      linarith only [hf0 x]
    · rw [hx (ENNReal.ofReal_pos.mpr hp).ne']
      exact talagrand_scalar _ _ (h0 x)
  rw [talagrand_integral hρ h0]
  calc
    (∫ x, a x * ρ x ∂ν) ≤ ∫ x, (ρ x - 1) ^ 2 + f x - 1 ∂ν :=
      integral_mono_ae haρ (hsum.sub (integrable_const (1 : ℝ))) hpoint
    _ ≤ ∫ x, (ρ x - 1) ^ 2 ∂ν := by
      rw [integral_sub hsum (integrable_const _), integral_add hχ hi,
        integral_const, probReal_univ, one_smul]
      linarith only [hbound]

private lemma talagrand_sq_sub (x y : Vec k) :
    sqNorm (x - y) = sqNorm x + sqNorm y - 2 * (∑ i, x i * y i) := by
  simp only [sqNorm, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma talagrand_marginals {μ ν : Measure (Vec k)}
    {π : Measure (Vec k × Vec k)} {a b : Vec k → ℝ}
    (hp : Coupling π μ ν) (ha : Integrable a μ) (hb : Integrable b ν) :
    (∫ z, a z.1 + b z.2 ∂π) = (∫ x, a x ∂μ) + (∫ y, b y ∂ν) := by
  rw [← hp.fst] at ha
  rw [← hp.snd] at hb
  have hfst : Integrable (fun z : Vec k × Vec k => a z.1) π :=
    ha.comp_measurable measurable_fst
  have hsnd : Integrable (fun z : Vec k × Vec k => b z.2) π :=
    hb.comp_measurable measurable_snd
  rw [integral_add hfst hsnd, ← hp.fst, ← hp.snd,
    integral_map measurable_fst.aemeasurable ha.aestronglyMeasurable,
    integral_map measurable_snd.aemeasurable hb.aestronglyMeasurable]

private lemma talagrand_potentials {μ ν : Measure (Vec k)}
    {π : Measure (Vec k × Vec k)} {φ ψ : Vec k → ℝ} {α : ℝ}
    (hα : 0 < α) (hμ : Integrable sqNorm μ) (hν : Integrable sqNorm ν)
    (hp : OptimalPlan π μ ν φ ψ) :
    ∃ a b : Vec k → ℝ, Integrable a μ ∧ Integrable b ν ∧
      (∃ A B : Set (Vec k), μ Aᶜ = 0 ∧ ν Bᶜ = 0 ∧
        ∀ x ∈ A, ∀ y ∈ B, a x + b y ≤ α / 4 * sqNorm (x - y)) ∧
      α / 4 * (∫ z, sqNorm (z.1 - z.2) ∂π) =
        (∫ x, a x ∂μ) + (∫ y, b y ∂ν) := by
  let a : Vec k → ℝ := fun x => α / 4 * (sqNorm x - 2 * φ x)
  let b : Vec k → ℝ := fun y => α / 4 * (sqNorm y - 2 * ψ y)
  have ha : Integrable a μ :=
    (hμ.sub (hp.left.const_mul 2)).const_mul (α / 4)
  have hb : Integrable b ν :=
    (hν.sub (hp.right.const_mul 2)).const_mul (α / 4)
  refine ⟨a, b, ha, hb, ?_, ?_⟩
  · obtain ⟨A, B, hA, hB, hAB⟩ := hp.le
    refine ⟨A, B, hA, hB, fun x hx y hy => ?_⟩
    simp only [a, b, talagrand_sq_sub]
    linarith only [mul_le_mul_of_nonneg_left (hAB x hx y hy) hα.le]
  · rw [← integral_const_mul, ← talagrand_marginals hp.coupling ha hb]
    apply integral_congr_ae
    filter_upwards [hp.eq] with z hz
    simp only [a, b, talagrand_sq_sub, hz]
    ring

variable {ν : Measure (Vec k)} [IsProbabilityMeasure ν] {α : ℝ}
variable (hPL : ∀ f g : Vec k → ℝ, Measurable f → Measurable g →
    (∀ x, 0 ≤ f x) → (∀ y, 0 ≤ g y) →
    (∀ x y, f x * g y ≤ Real.exp (α / 4 * sqNorm (x - y))) →
    (∫⁻ x, ENNReal.ofReal (f x) ∂ν) * (∫⁻ y, ENNReal.ofReal (g y) ∂ν) ≤ 1)

include hPL

-- Apply the same functional inequality to opposite quadratic exponentials
-- to obtain the fourth moment needed for the change of measure.
private lemma talagrand_moments (hα : 0 < α) :
    MemLp (@sqNorm k) 2 ν := by
  have ht : 0 < α / 8 := by positivity
  have hf := talagrand_exp_measurable k (α / 8)
  have hg := talagrand_exp_measurable k (-(α / 4))
  have hprod := hPL _ _ hf hg
    (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le) (by
      intro x y
      rw [← Real.exp_add, Real.exp_le_exp]
      linarith only [mul_le_mul_of_nonneg_left (talagrand_sq_distance x y) hα.le])
  have hn := talagrand_neg_exp ν (t := α / 4) (by positivity)
  have hne :
      (∫⁻ x, ENNReal.ofReal (Real.exp (-(α / 4) * sqNorm x)) ∂ν) ≠ 0 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hn
      (ae_of_all _ fun _ => (Real.exp_pos _).le)]
    exact (ENNReal.ofReal_pos.mpr (integral_exp_pos hn)).ne'
  have hi : Integrable (fun x => Real.exp (α / 8 * sqNorm x)) ν := by
    refine (lintegral_ofReal_ne_top_iff_integrable (μ := ν)
      hf.aestronglyMeasurable (ae_of_all _ fun _ => (Real.exp_pos _).le)).mp ?_
    intro htop
    rw [htop, ENNReal.top_mul hne] at hprod
    exact ENNReal.one_lt_top.not_ge hprod
  refine (memLp_two_iff_integrable_sq
    (μ := ν) (talagrand_sq_measurable k).aestronglyMeasurable).mpr ?_
  exact ProbabilityTheory.integrable_pow_of_integrable_exp_mul
    (X := @sqNorm k) ht.ne' hi (talagrand_neg_exp ν ht.le) 2

private lemma talagrand_dual {μ : Measure (Vec k)} [IsProbabilityMeasure μ]
    {ρ a b : Vec k → ℝ}
    (hμ : μ = ν.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hρ : Measurable ρ) (h0 : ∀ x, 0 ≤ ρ x) (h2 : MemLp ρ 2 ν)
    (ha : Integrable a μ) (hb : Integrable b ν)
    (hab : ∃ A B : Set (Vec k), μ Aᶜ = 0 ∧ ν Bᶜ = 0 ∧
      ∀ x ∈ A, ∀ y ∈ B, a x + b y ≤ α / 4 * sqNorm (x - y)) :
    (∫ x, a x ∂μ) + (∫ y, b y ∂ν) ≤ ∫ x, (ρ x - 1) ^ 2 ∂ν := by
  obtain ⟨A, B, hA, hB, hAB⟩ := hab
  let c := ∫ y, b y ∂ν
  have ha' : Integrable (fun x => a x + c) μ := ha.add (integrable_const c)
  have hb' : Integrable (fun y => b y - c) ν := hb.sub (integrable_const c)
  have hb0 : (∫ y, b y - c ∂ν) = 0 := by
    rw [integral_sub hb (integrable_const _), integral_const, probReal_univ, one_smul]
    exact sub_self _
  obtain ⟨f, hf, hf0, hfe, hfA⟩ := talagrand_version ha' hA
  obtain ⟨g, hg, hg0, hge, hgB⟩ := talagrand_version hb' hB
  have hfg : ∀ x y, f x * g y ≤ Real.exp (α / 4 * sqNorm (x - y)) := by
    intro x y
    rcases hfA x with hx | ⟨hx, hfx⟩
    · rw [hx, zero_mul]
      exact (Real.exp_pos _).le
    rcases hgB y with hy | ⟨hy, hgy⟩
    · rw [hy, mul_zero]
      exact (Real.exp_pos _).le
    rw [hfx, hgy, ← Real.exp_add, Real.exp_le_exp]
    linarith only [hAB x hx y hy]
  have hprod := hPL f g hf hg hf0 hg0 hfg
  have hj := talagrand_jensen hb' hb0 hg hg0 hge
  have hbound : (∫⁻ x, ENNReal.ofReal (f x) ∂ν) ≤ 1 := by
    refine le_trans ?_ hprod
    exact le_mul_of_one_le_right bot_le hj
  have h := talagrand_gibbs hμ hρ h0 h2 ha' hf hf0 hfe hbound
  rw [integral_add ha (integrable_const _), integral_const, probReal_univ, one_smul] at h
  exact h

end

/-- A transport inequality for uniformly convex potentials: a law with density `ρ` relative
to `e^{-V}` is close to it when `ρ - 1` is small in `L²`. -/
theorem transport_le_chiSq {k : ℕ} {V ρ : Vec k → ℝ} {α : ℝ} (hα : 0 < α) (hV : Continuous V)
    (hc : ∀ x y, V ((1 / 2 : ℝ) • (x + y)) ≤ (V x + V y) / 2 - α * sqNorm (x - y) / 8)
    (hm : (∫ y, Real.exp (-V y)) = 1) (hρ : Measurable ρ) (h0 : ∀ y, 0 ≤ ρ y)
    (h1 : (∫ y, ρ y * Real.exp (-V y)) = 1)
    (h2 : Integrable fun y => ρ y ^ 2 * Real.exp (-V y)) :
    ∃ π : Measure (Vec k × Vec k),
      Coupling π (densityLaw fun y => ρ y * Real.exp (-V y)) (densityLaw fun y => Real.exp (-V y)) ∧
      Integrable (fun z => sqNorm (z.1 - z.2)) π ∧
      (∫ z, sqNorm (z.1 - z.2) ∂π) ≤ 4 / α * ∫ y, (ρ y - 1) ^ 2 * Real.exp (-V y) := by
  let w : Vec k → ℝ := fun y => Real.exp (-V y)
  let ν := densityLaw w
  let μ := densityLaw (fun y => ρ y * w y)
  have hw : Measurable w := hV.measurable.fun_neg.exp
  have hw0 : ∀ y, 0 ≤ w y := fun _ => (Real.exp_pos _).le
  letI : IsProbabilityMeasure ν := talagrand_prob hw0 hm
  letI : IsProbabilityMeasure μ :=
    talagrand_prob (w := fun y => ρ y * w y)
      (fun y => mul_nonneg (h0 y) (hw0 y)) h1
  have hμ : μ = ν.withDensity (fun y => ENNReal.ofReal (ρ y)) :=
    talagrand_density_mul hw hw0 hρ
  have hρ2 : MemLp ρ 2 ν := by
    refine (memLp_two_iff_integrable_sq (μ := ν) hρ.aestronglyMeasurable).mpr ?_
    exact (talagrand_integrable (μ := volume) (g := fun y => ρ y ^ 2) hw hw0).mpr h2
  have hPL := talagrand_pl hV hc hm
  have hs : MemLp (@sqNorm k) 2 ν :=
    talagrand_moments (ν := ν) (α := α) hPL hα
  have hiν : Integrable sqNorm ν := hs.integrable one_le_two
  have hiμ : Integrable sqNorm μ := by
    rw [hμ]
    exact (talagrand_integrable (μ := ν) (g := @sqNorm k) hρ h0).mpr
      (hs.integrable_mul hρ2)
  obtain ⟨π, φ, ψ, hp⟩ := exists_optimalPlan hiμ hiν
  refine ⟨π, hp.coupling, hp.cost, ?_⟩
  obtain ⟨a, b, ha, hb, hab, hcost⟩ := talagrand_potentials hα hiμ hiν hp
  have hd := talagrand_dual (ν := ν) (α := α) hPL hμ hρ h0 hρ2 ha hb hab
  have hχ : (∫ y, (ρ y - 1) ^ 2 ∂ν) =
      ∫ y, (ρ y - 1) ^ 2 * Real.exp (-V y) :=
    talagrand_integral (μ := volume) hw hw0 (fun y => (ρ y - 1) ^ 2)
  have h := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 4 / α)
  rw [← hcost, ← mul_assoc, div_mul_div_cancel₀ hα.ne',
    show (4 : ℝ) / 4 = 1 by norm_num, one_mul, hχ] at h
  exact h

end CubeMarginal
