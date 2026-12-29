-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Chord
public import CubeMarginal.Core.ChordSmoothDefs
public import CubeMarginal.Core.SmoothSpeed
public import CubeMarginal.Core.SmoothStep
public import CubeMarginal.Core.Midpoint
public import CubeMarginal.Core.SmoothPath

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal

namespace CubeMarginal

variable {k : ℕ}

theorem smoothCoupling_nonneg (x : Vec k) : 0 ≤ sqNorm x := by
  unfold sqNorm
  exact Finset.sum_nonneg fun i _ => sq_nonneg (x i)

private lemma smoothCoupling_fiber_nonneg {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) (x : Vec k) :
    0 ≤ lineFiber (expPot V) s x :=
  div_nonneg (Real.exp_pos _).le ((lineLog_smooth h).2.2 s).le

private lemma smoothCoupling_fiber_measurable {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    Measurable (lineFiber (expPot V) s) := by
  have hc : Continuous (fun y : Vec k => V (s, y)) :=
    h.smooth.continuous.comp (continuous_const.prodMk continuous_id)
  exact (hc.neg.rexp.div_const (lineMass (expPot V) s)).measurable

private lemma smoothCoupling_fiber_mass {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    (∫ x, lineFiber (expPot V) s x) = 1 := by
  unfold lineFiber
  rw [integral_div]
  exact div_self ((lineLog_smooth h).2.2 s).ne'

private lemma smoothCoupling_probability {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    IsProbabilityMeasure (densityLaw (lineFiber (expPot V) s)) := by
  have hm := smoothCoupling_fiber_mass h s
  have hi := integrable_of_integral_eq_one hm
  refine ⟨?_⟩
  rw [densityLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (smoothCoupling_fiber_nonneg h s)),
    hm, ENNReal.ofReal_one]

-- Linear tilts preserve both Hessian bounds.
private lemma smoothCoupling_affine (c u v : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => c * (u + t * v)) 0 = 0 := by
  rw [iteratedDeriv_const_mul_field c (fun t : ℝ => u + t * v),
    iteratedDeriv_const_add (f := fun t : ℝ => t * v)
      (by norm_num : 0 < (2 : ℕ)) u,
    iteratedDeriv_mul_const_field (fun t : ℝ => t) v,
    iteratedDeriv_fun_id_zero]
  norm_num

private lemma smoothCoupling_tilt_deriv {V : ℝ × Vec k → ℝ}
    (h : ContDiff ℝ ∞ V) (i : Fin k) (c : ℝ) (z w : ℝ × Vec k) :
    iteratedDeriv 2
      (fun t : ℝ => V (z + t • w) - c * (z + t • w).2 i) 0 =
      iteratedDeriv 2 (fun t : ℝ => V (z + t • w)) 0 := by
  let F : ℝ → ℝ := fun t => V (z + t • w)
  let G : ℝ → ℝ := fun t => c * (z.2 i + t * w.2 i)
  have hf : ContDiff ℝ ∞ F :=
    h.comp (contDiff_const.add (contDiff_id.smul_const w))
  have hg : ContDiff ℝ ∞ G := by
    unfold G
    fun_prop
  have hn : ((2 : ℕ) : WithTop ENat) ≤ ((⊤ : ENat) : WithTop ENat) :=
    ENat.natCast_le_of_coe_top_le_withTop le_rfl 2
  change iteratedDeriv 2 (F - G) 0 = iteratedDeriv 2 F 0
  rw [iteratedDeriv_sub (n := 2) (hf.of_le hn).contDiffAt (hg.of_le hn).contDiffAt,
    show iteratedDeriv 2 G 0 = 0 from smoothCoupling_affine c (z.2 i) (w.2 i),
    sub_zero]

private lemma smoothCoupling_tilt {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (i : Fin k) (c : ℝ) :
    SmoothPotential (fun z => V z - c * z.2 i) α β := by
  have hg : ContDiff ℝ ∞ (fun z : ℝ × Vec k => c * z.2 i) := by
    fun_prop
  refine ⟨h.alpha_pos, h.le, h.smooth.sub hg, ?_, ?_⟩
  · intro z w
    rw [smoothCoupling_tilt_deriv h.smooth i c z w]
    exact h.lower z w
  · intro z w
    rw [smoothCoupling_tilt_deriv h.smooth i c z w]
    exact h.upper z w

private lemma smoothCoupling_exp_moment {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) (i : Fin k) (c : ℝ) :
    Integrable (fun y : Vec k => Real.exp (c * y i))
      (densityLaw (lineFiber (expPot V) s)) := by
  have hp := (lineLog_smooth (smoothCoupling_tilt h i c)).2.2 s
  have hi : Integrable (fun y : Vec k => Real.exp (-(V (s, y) - c * y i))) := by
    by_contra hn
    exact hp.ne' (integral_undef hn)
  rw [densityLaw, integrable_withDensity_iff
    (smoothCoupling_fiber_measurable h s).ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (smoothCoupling_fiber_nonneg h s _)]
  refine (hi.div_const (lineMass (expPot V) s)).congr (ae_of_all _ fun y => ?_)
  change Real.exp (-(V (s, y) - c * y i)) / lineMass (expPot V) s =
    Real.exp (c * y i) * (Real.exp (-V (s, y)) / lineMass (expPot V) s)
  rw [neg_sub, sub_eq_add_neg, Real.exp_add, mul_div_assoc]

private lemma smoothCoupling_moment {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) :
    Integrable sqNorm (densityLaw (lineFiber (expPot V) s)) := by
  unfold sqNorm
  refine integrable_finsetSum Finset.univ
    (f := fun i (y : Vec k) => y i ^ 2) fun i _ => ?_
  exact ProbabilityTheory.integrable_pow_of_integrable_exp_mul
    (X := fun y : Vec k => y i) (t := 1) one_ne_zero
    (smoothCoupling_exp_moment h s i 1)
    (smoothCoupling_exp_moment h s i (-1)) 2

-- The Euclidean L² norm of a vector-valued random variable.
private lemma smoothCoupling_norm_sq (x : Vec k) :
    ‖WithLp.toLp 2 x‖ ^ 2 = sqNorm x := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

private lemma smoothCoupling_mem {Ω : Type} [MeasurableSpace Ω]
    {ρ : Measure Ω} {X : Ω → Vec k} (hX : Measurable X) :
    MemLp (fun w => WithLp.toLp 2 (X w)) 2 ρ ↔
      Integrable (fun w => sqNorm (X w)) ρ := by
  have hm : Measurable (fun w => WithLp.toLp 2 (X w)) :=
    (WithLp.measurable_toLp 2 (Vec k)).comp hX
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  simp only [smoothCoupling_norm_sq]

private lemma smoothCoupling_sub {Ω : Type} [MeasurableSpace Ω]
    {ρ : Measure Ω} {X Y : Ω → Vec k} (hX : Measurable X) (hY : Measurable Y)
    (iX : Integrable (fun w => sqNorm (X w)) ρ)
    (iY : Integrable (fun w => sqNorm (Y w)) ρ) :
    Integrable (fun w => sqNorm (X w - Y w)) ρ := by
  have hx := (smoothCoupling_mem (ρ := ρ) hX).mpr iX
  have hy := (smoothCoupling_mem (ρ := ρ) hY).mpr iY
  exact (smoothCoupling_mem (ρ := ρ) (hX.sub hY)).mp (hx.sub hy)

private lemma smoothCoupling_norm_eq {Ω : Type} [MeasurableSpace Ω]
    {ρ : Measure Ω} (X : Ω → Vec k)
    (hX : MemLp (fun w => WithLp.toLp 2 (X w)) 2 ρ) :
    Real.sqrt (∫ w, sqNorm (X w) ∂ρ) = ‖hX.toLp _‖ := by
  have he : ‖hX.toLp _‖ ^ 2 = ∫ w, sqNorm (X w) ∂ρ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hX.coeFn_toLp] with w hw
    rw [real_inner_self_eq_norm_sq, hw, smoothCoupling_norm_sq]
  rw [← he, Real.sqrt_sq (norm_nonneg _)]

private lemma smoothCoupling_minkowski {Ω : Type} [MeasurableSpace Ω]
    {ρ : Measure Ω} {X Y Z : Ω → Vec k}
    (hX : Measurable X) (hY : Measurable Y) (hZ : Measurable Z)
    (i₁ : Integrable (fun w => sqNorm (X w - Y w)) ρ)
    (i₂ : Integrable (fun w => sqNorm (Y w - Z w)) ρ) :
    Real.sqrt (∫ w, sqNorm (X w - Z w) ∂ρ) ≤
      Real.sqrt (∫ w, sqNorm (X w - Y w) ∂ρ) +
      Real.sqrt (∫ w, sqNorm (Y w - Z w) ∂ρ) := by
  have hf := (smoothCoupling_mem (ρ := ρ) (hX.sub hY)).mpr i₁
  have hg := (smoothCoupling_mem (ρ := ρ) (hY.sub hZ)).mpr i₂
  have he : ∀ w, X w - Z w = (X w - Y w) + (Y w - Z w) := by
    intro w
    abel
  have hfg : MemLp
      (fun w => WithLp.toLp 2 ((X w - Y w) + (Y w - Z w))) 2 ρ :=
    hf.add hg
  simp_rw [he]
  rw [smoothCoupling_norm_eq (fun w => (X w - Y w) + (Y w - Z w)) hfg,
    smoothCoupling_norm_eq (fun w => X w - Y w) hf,
    smoothCoupling_norm_eq (fun w => Y w - Z w) hg]
  exact norm_add_le (hf.toLp _) (hg.toLp _)

-- Pullback of an integrable function along a map with specified law.
private lemma smoothCoupling_pull {Ω E : Type} [MeasurableSpace Ω] [MeasurableSpace E]
    {ρ : Measure Ω} {μ : Measure E} {T : Ω → E} {f : E → ℝ}
    (hm : Measurable T) (he : ρ.map T = μ) (hi : Integrable f μ) :
    Integrable (fun w => f (T w)) ρ ∧
      (∫ x, f x ∂μ) = ∫ w, f (T w) ∂ρ := by
  rw [← he] at hi ⊢
  exact ⟨hi.comp_measurable hm, integral_map hm.aemeasurable hi.aestronglyMeasurable⟩

private lemma smoothCoupling_shift {μ : Measure (Vec k)} [IsProbabilityMeasure μ]
    (hi : Integrable sqNorm μ) (d : Vec k) :
    Integrable (fun x => sqNorm (x - d) - sqNorm x) μ := by
  have hs : Integrable (fun x => sqNorm (x - d)) μ :=
    smoothCoupling_sub (ρ := μ) (X := fun x => x) (Y := fun _ => d)
      measurable_id measurable_const hi (integrable_const (sqNorm d))
  exact hs.sub hi

private lemma smoothCoupling_expand (x y p q : Vec k) :
    sqNorm ((x - p) - (y - q)) =
      sqNorm (x - y) +
        ((sqNorm (x - (p - q)) - sqNorm x) +
          (sqNorm (p - q) - (sqNorm (y - (p - q)) - sqNorm y))) := by
  simp only [sqNorm, Pi.sub_apply, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

-- The correction to the cost depends only on the two marginals.
private lemma smoothCoupling_cost {μ ν : Measure (Vec k)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π : Measure (Vec k × Vec k)}
    (hμ : Integrable sqNorm μ) (hν : Integrable sqNorm ν)
    (hπ : Coupling π μ ν) (p q : Vec k) :
    Integrable (fun z => sqNorm ((z.1 - p) - (z.2 - q))) π ∧
    (∫ z, sqNorm ((z.1 - p) - (z.2 - q)) ∂π) =
      (∫ z, sqNorm (z.1 - z.2) ∂π) +
        ((∫ x, (sqNorm (x - (p - q)) - sqNorm x) ∂μ) +
          ∫ y, (sqNorm (p - q) - (sqNorm (y - (p - q)) - sqNorm y)) ∂ν) := by
  let d := p - q
  let A : Vec k → ℝ := fun x => sqNorm (x - d) - sqNorm x
  let B : Vec k → ℝ := fun y => sqNorm d - (sqNorm (y - d) - sqNorm y)
  have hA : Integrable A μ := smoothCoupling_shift hμ d
  have hB : Integrable B ν :=
    (integrable_const (sqNorm d)).sub (smoothCoupling_shift hν d)
  obtain ⟨ia, ea⟩ := smoothCoupling_pull measurable_fst hπ.fst hA
  obtain ⟨ib, eb⟩ := smoothCoupling_pull measurable_snd hπ.snd hB
  have iab : Integrable (fun z : Vec k × Vec k => A z.1 + B z.2) π :=
    ia.add ib
  have ic : Integrable (fun z : Vec k × Vec k => sqNorm (z.1 - z.2)) π :=
    smoothCoupling_sub measurable_fst measurable_snd
      (smoothCoupling_pull measurable_fst hπ.fst hμ).1
      (smoothCoupling_pull measurable_snd hπ.snd hν).1
  have he : (fun z : Vec k × Vec k => sqNorm ((z.1 - p) - (z.2 - q))) =
      fun z => sqNorm (z.1 - z.2) + (A z.1 + B z.2) :=
    funext fun z => smoothCoupling_expand z.1 z.2 p q
  rw [he]
  refine ⟨ic.add iab, ?_⟩
  rw [integral_add ic iab, integral_add ia ib, ← ea, ← eb]

private lemma smoothCoupling_optimal {μ ν : Measure (Vec k)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {π τ : Measure (Vec k × Vec k)} {φ ψ : Vec k → ℝ}
    (hμ : Integrable sqNorm μ) (hν : Integrable sqNorm ν)
    (hπ : OptimalPlan π μ ν φ ψ) (hτ : Coupling τ μ ν) (p q : Vec k) :
    (∫ z, sqNorm ((z.1 - p) - (z.2 - q)) ∂π) ≤
      ∫ z, sqNorm ((z.1 - p) - (z.2 - q)) ∂τ := by
  rw [(smoothCoupling_cost hμ hν hπ.coupling p q).2,
    (smoothCoupling_cost hμ hν hτ p q).2]
  exact add_le_add (OptimalPlan.optimal hμ hν hπ hτ) le_rfl

private lemma smoothCoupling_plan_probability {μ ν : Measure (Vec k)}
    [IsProbabilityMeasure μ] {π : Measure (Vec k × Vec k)}
    (hπ : Coupling π μ ν) : IsProbabilityMeasure π := by
  refine ⟨?_⟩
  have he := congrArg (fun m : Measure (Vec k) => m univ) hπ.fst
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at he
  exact he.trans measure_univ

-- Disintegrate the two plans over their common marginal and take the
-- product of their conditional laws.
private lemma smoothCoupling_glue {π τ : Measure (Vec k × Vec k)}
    [IsProbabilityMeasure π] [IsProbabilityMeasure τ]
    (h : π.map Prod.snd = τ.map Prod.fst) :
    ∃ ρ : Measure (Vec k × Vec k × Vec k),
      ρ.map (fun w => (w.2.1, w.1)) = π ∧
      ρ.map (fun w => (w.1, w.2.2)) = τ := by
  let σ := π.map Prod.swap
  letI : IsProbabilityMeasure σ := by
    refine ⟨?_⟩
    change (π.map Prod.swap) univ = 1
    rw [Measure.map_apply measurable_swap MeasurableSet.univ, preimage_univ, measure_univ]
  have hfst : σ.fst = τ.fst := by
    rw [show σ = π.map Prod.swap from rfl, Measure.fst_map_swap]
    exact h
  let ρ := τ.fst.compProd (σ.condKernel.prod τ.condKernel)
  have h₁ : ρ.map (fun w => (w.1, w.2.1)) = σ := by
    change (τ.fst.compProd (σ.condKernel.prod τ.condKernel)).map
      (Prod.map id Prod.fst) = σ
    rw [← Measure.compProd_map measurable_fst, ← ProbabilityTheory.Kernel.fst_eq,
      ProbabilityTheory.Kernel.fst_prod, ← hfst]
    exact σ.disintegrate σ.condKernel
  have h₂ : ρ.map (fun w => (w.1, w.2.2)) = τ := by
    change (τ.fst.compProd (σ.condKernel.prod τ.condKernel)).map
      (Prod.map id Prod.snd) = τ
    rw [← Measure.compProd_map measurable_snd, ← ProbabilityTheory.Kernel.snd_eq,
      ProbabilityTheory.Kernel.snd_prod]
    exact τ.disintegrate τ.condKernel
  have hm : Measurable (fun w : Vec k × Vec k × Vec k => (w.1, w.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  refine ⟨ρ, ?_, h₂⟩
  calc
    ρ.map (fun w => (w.2.1, w.1)) =
        (ρ.map (fun w => (w.1, w.2.1))).map Prod.swap :=
      (Measure.map_map measurable_swap hm).symm
    _ = σ.map Prod.swap := by rw [h₁]
    _ = π := by
      rw [show σ = π.map Prod.swap from rfl,
        Measure.map_map measurable_swap measurable_swap, Prod.swap_swap_eq, Measure.map_id]

private lemma smoothCoupling_triangle {μ ν ξ : Measure (Vec k)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    {π τ σ : Measure (Vec k × Vec k)} {φ ψ : Vec k → ℝ}
    (hμ : Integrable sqNorm μ) (hν : Integrable sqNorm ν) (hξ : Integrable sqNorm ξ)
    (hπ : Coupling π μ ν) (hτ : Coupling τ ν ξ)
    (hσ : OptimalPlan σ μ ξ φ ψ) (p q r : Vec k) :
    Real.sqrt (∫ z, sqNorm ((z.1 - p) - (z.2 - r)) ∂σ) ≤
      Real.sqrt (∫ z, sqNorm ((z.1 - p) - (z.2 - q)) ∂π) +
      Real.sqrt (∫ z, sqNorm ((z.1 - q) - (z.2 - r)) ∂τ) := by
  letI : IsProbabilityMeasure π := smoothCoupling_plan_probability hπ
  letI : IsProbabilityMeasure τ := smoothCoupling_plan_probability hτ
  obtain ⟨ρ, g₁, g₂⟩ := smoothCoupling_glue (hπ.snd.trans hτ.fst.symm)
  have hm₁ : Measurable (fun w : Vec k × Vec k × Vec k => (w.2.1, w.1)) :=
    (measurable_fst.comp measurable_snd).prodMk measurable_fst
  have hm₂ : Measurable (fun w : Vec k × Vec k × Vec k => (w.1, w.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hρ : Coupling (ρ.map Prod.snd) μ ξ := by
    constructor
    · rw [← hπ.fst, ← g₁, Measure.map_map measurable_fst measurable_snd,
        Measure.map_map measurable_fst hm₁] <;> rfl
    · rw [← hτ.snd, ← g₂, Measure.map_map measurable_snd measurable_snd,
        Measure.map_map measurable_snd hm₂] <;> rfl
  obtain ⟨i₁, e₁⟩ := smoothCoupling_pull hm₁ g₁
    (smoothCoupling_cost hμ hν hπ p q).1
  obtain ⟨i₂, e₂⟩ := smoothCoupling_pull hm₂ g₂
    (smoothCoupling_cost hν hξ hτ q r).1
  have e₃ := (smoothCoupling_pull (ρ := ρ) measurable_snd rfl
    (smoothCoupling_cost hμ hξ hρ p r).1).2
  refine (Real.sqrt_le_sqrt (smoothCoupling_optimal hμ hξ hσ hρ p r)).trans ?_
  rw [e₃, e₁, e₂]
  exact smoothCoupling_minkowski
    (ρ := ρ)
    (X := fun w : Vec k × Vec k × Vec k => w.2.1 - p)
    (Y := fun w : Vec k × Vec k × Vec k => w.1 - q)
    (Z := fun w : Vec k × Vec k × Vec k => w.2.2 - r)
    (by fun_prop) (by fun_prop) (by fun_prop) i₁ i₂

private lemma smoothCoupling_swap {μ ν : Measure (Vec k)}
    {π : Measure (Vec k × Vec k)} (hπ : Coupling π μ ν) (p q : Vec k) :
    Coupling (π.map Prod.swap) ν μ ∧
      (∫ z, sqNorm ((z.1 - q) - (z.2 - p)) ∂(π.map Prod.swap)) =
        ∫ z, sqNorm ((z.1 - p) - (z.2 - q)) ∂π := by
  constructor
  · constructor
    · rw [Measure.map_map measurable_fst measurable_swap]
      exact hπ.snd
    · rw [Measure.map_map measurable_snd measurable_swap]
      exact hπ.fst
  · have hm : Measurable (fun z : Vec k × Vec k =>
        sqNorm ((z.1 - q) - (z.2 - p))) := by
      unfold sqNorm
      fun_prop
    rw [integral_map measurable_swap.aemeasurable hm.aestronglyMeasurable]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    change sqNorm ((z.2 - q) - (z.1 - p)) = sqNorm ((z.1 - p) - (z.2 - q))
    rw [← neg_sub (z.1 - p) (z.2 - q)]
    simp only [sqNorm, Pi.neg_apply, neg_sq]

private lemma smoothCoupling_change {μ ν ξ : Measure (Vec k)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]
    {π τ σ : Measure (Vec k × Vec k)} {φ ψ φ' ψ' : Vec k → ℝ}
    (hμ : Integrable sqNorm μ) (hν : Integrable sqNorm ν) (hξ : Integrable sqNorm ξ)
    (hπ : OptimalPlan π μ ν φ ψ) (hσ : OptimalPlan σ μ ξ φ' ψ')
    (hτ : Coupling τ ν ξ) (p q r : Vec k) :
    |Real.sqrt (∫ z, sqNorm ((z.1 - p) - (z.2 - r)) ∂σ) -
      Real.sqrt (∫ z, sqNorm ((z.1 - p) - (z.2 - q)) ∂π)| ≤
      Real.sqrt (∫ z, sqNorm ((z.1 - q) - (z.2 - r)) ∂τ) := by
  have hu := smoothCoupling_triangle hμ hν hξ hπ.coupling hτ hσ p q r
  obtain ⟨hs, he⟩ := smoothCoupling_swap hτ q r
  have hl := smoothCoupling_triangle hμ hξ hν hσ.coupling hs hπ p r q
  rw [he] at hl
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

-- Integrate the local bound on difference quotients.
private lemma smoothCoupling_fence {N B g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (ha : N a ≤ B a)
    (hB : ∀ s, HasDerivAt B (g s) s)
    (hloc : ∀ s ∈ Icc a b, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ t in 𝓝 s, |N t - N s| ≤ |t - s| * (g s + δ)) :
    N b ≤ B b := by
  have hc : ContinuousOn N (Icc a b) := by
    intro s hs
    apply ContinuousAt.continuousWithinAt
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    have hh : Continuous (fun t : ℝ => |t - s| * (g s + 1)) := by
      fun_prop
    have ht : Tendsto (fun t : ℝ => |t - s| * (g s + 1)) (𝓝 s) (𝓝 0) := by
      simpa using hh.tendsto s
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ ht
    simpa only [Real.dist_eq] using hloc s hs 1 zero_lt_one
  refine image_le_of_liminf_slope_right_le_deriv_boundary (B' := g) hc ha
    (fun s _ => (hB s).continuousAt.continuousWithinAt)
    (fun s _ => (hB s).hasDerivWithinAt) ?_ (right_mem_Icc.mpr hab)
  intro s hs r hr
  obtain ⟨u, hu, hur⟩ := exists_between hr
  have hl : ∀ᶠ t in 𝓝[>] s, |N t - N s| ≤ |t - s| * (g s + (u - g s)) :=
    (hloc s (Ico_subset_Icc_self hs) (u - g s)
      (sub_pos.mpr hu)).filter_mono nhdsWithin_le_nhds
  apply Eventually.frequently
  filter_upwards [hl, self_mem_nhdsWithin] with t ht hts
  have hp : 0 < t - s := sub_pos.mpr hts
  rw [abs_of_pos hp, add_sub_cancel] at ht
  rw [slope_def_field, div_lt_iff₀ hp]
  refine ((le_abs_self _).trans ht).trans_lt ?_
  rw [mul_comm (t - s)]
  exact mul_lt_mul_of_pos_right hur hp

-- Select optimal plans from the fixed initial law and apply the triangle
-- inequality to each short step in both directions.
private lemma smoothCoupling_path {μ : ℝ → Measure (Vec k)} {m : ℝ → Vec k}
    {a b : ℝ} {B g : ℝ → ℝ}
    (hab : a ≤ b)
    (hp : ∀ t, IsProbabilityMeasure (μ t))
    (hi : ∀ t, Integrable sqNorm (μ t))
    (h0 : B a = 0) (hB : ∀ t, HasDerivAt B (g t) t)
    (hstep : ∀ s ∈ Icc a b, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ t in 𝓝 s, ∃ τ : Measure (Vec k × Vec k),
        Coupling τ (μ s) (μ t) ∧
        Real.sqrt (∫ z, sqNorm ((z.1 - m s) - (z.2 - m t)) ∂τ) ≤
          |t - s| * (g s + δ)) :
    ∃ (π : Measure (Vec k × Vec k)) (φ ψ : Vec k → ℝ),
      OptimalPlan π (μ a) (μ b) φ ψ ∧
      (∫ z, sqNorm ((z.1 - m a) - (z.2 - m b)) ∂π) ≤ B b ^ 2 := by
  letI : IsProbabilityMeasure (μ a) := hp a
  have hex : ∀ t, ∃ (π : Measure (Vec k × Vec k)) (φ ψ : Vec k → ℝ),
      OptimalPlan π (μ a) (μ t) φ ψ := by
    intro t
    letI : IsProbabilityMeasure (μ t) := hp t
    exact exists_optimalPlan (hi a) (hi t)
  choose π φ ψ hπ using hex
  let N : ℝ → ℝ := fun t =>
    Real.sqrt (∫ z, sqNorm ((z.1 - m a) - (z.2 - m t)) ∂π t)
  have ha : N a ≤ B a := by
    obtain ⟨τ, hτ, hc⟩ :=
      (hstep a (left_mem_Icc.mpr hab) 1 zero_lt_one).self_of_nhds
    rw [sub_self, abs_zero, zero_mul] at hc
    rw [h0]
    exact (Real.sqrt_le_sqrt
      (smoothCoupling_optimal (hi a) (hi a) (hπ a) hτ (m a) (m a))).trans hc
  have hb : N b ≤ B b := by
    refine smoothCoupling_fence hab ha hB ?_
    intro s hs δ hδ
    filter_upwards [hstep s hs δ hδ] with t ht
    obtain ⟨τ, hτ, hc⟩ := ht
    letI : IsProbabilityMeasure (μ s) := hp s
    letI : IsProbabilityMeasure (μ t) := hp t
    exact (smoothCoupling_change (hi a) (hi s) (hi t)
      (hπ s) (hπ t) hτ (m a) (m s) (m t)).trans hc
  exact ⟨π b, φ b, ψ b, hπ b, (Real.sqrt_le_iff.mp hb).2⟩

private lemma smoothCoupling_length_deriv {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (a C : ℝ) {R : ℝ} (hR : 0 ≤ R) (t : ℝ) :
    HasDerivAt (fun u => C * Real.sqrt R * curveLength V a u)
      (C * Real.sqrt (R * curvature V t)) t := by
  have hs := (lineLog_smooth h).1
  rw [show (2 : WithTop ENat) = 1 + 1 by norm_num] at hs
  have hd : Continuous (deriv (deriv (lineLog (expPot V)))) :=
    (contDiff_one_iff_deriv.mp (contDiff_succ_iff_deriv.mp hs).2.2).2
  have hg : Continuous (fun s => Real.sqrt (curvature V s)) := hd.neg.sqrt
  rw [Real.sqrt_mul hR, ← mul_assoc]
  exact (hg.integral_hasStrictDerivAt a t).hasDerivAt.const_mul (C * Real.sqrt R)

-- Convexity along an arbitrary affine line.
theorem smoothCoupling_line_convex {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (z w : ℝ × Vec k) :
    ConvexOn ℝ univ (fun t : ℝ => V (z + t • w)) := by
  let f : ℝ → ℝ := fun t => V (z + t • w)
  have hf : ContDiff ℝ ∞ f :=
    h.smooth.comp (contDiff_const.add (contDiff_id.smul_const w))
  obtain ⟨hf₁, hf₂⟩ := contDiff_infty_iff_deriv.mp hf
  refine convexOn_univ_of_deriv2_nonneg (f := f) hf₁
    (contDiff_infty_iff_deriv.mp hf₂).1 ?_
  intro t
  have he : (fun u : ℝ => V (z + t • w + u • w)) =
      fun u => f (t + u) := by
    funext u
    simp only [f, add_smul, add_assoc]
  have hn : 0 ≤ α * (w.1 ^ 2 + sqNorm w.2) :=
    mul_nonneg h.alpha_pos.le
      (add_nonneg (sq_nonneg _) (smoothCoupling_nonneg _))
  have hl := hn.trans (h.lower (z + t • w) w)
  rw [he, iteratedDeriv_comp_const_add 2 f t] at hl
  change 0 ≤ iteratedDeriv 2 f (t + 0) at hl
  rw [add_zero, iteratedDeriv_eq_iterate] at hl
  exact hl

private lemma smoothCoupling_mid_potential {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (a b : ℝ) (x y : Vec k) :
    V ((a + b) / 2, (1 / 2 : ℝ) • (x + y)) ≤
      (V (a, x) + V (b, y)) / 2 := by
  have hc := smoothCoupling_line_convex h (a, x) ((b, y) - (a, x))
  have hm := hc.2 (mem_univ 0) (mem_univ 1)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have he : (a, x) + (1 / 2 : ℝ) • ((b, y) - (a, x)) =
      ((a + b) / 2, (1 / 2 : ℝ) • (x + y)) := by
    ext <;> simp <;> ring
  simp only [smul_eq_mul, mul_zero, mul_one, zero_add, zero_smul, add_zero,
    one_smul, add_sub_cancel, he] at hm
  linarith only [hm]

private lemma smoothCoupling_fiber_exp {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (s : ℝ) (x : Vec k) :
    lineFiber (expPot V) s x =
      Real.exp (-V (s, x) - lineLog (expPot V) s) := by
  rw [Real.exp_sub, lineLog, Real.exp_log ((lineLog_smooth h).2.2 s)]
  rfl

private lemma smoothCoupling_mid_ineq {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) (a b : ℝ) (x y : Vec k) :
    Real.sqrt (lineFiber (expPot V) a x * lineFiber (expPot V) b y) ≤
      Real.exp (lineLog (expPot V) ((a + b) / 2) -
        (lineLog (expPot V) a + lineLog (expPot V) b) / 2) *
        lineFiber (expPot V) ((a + b) / 2) ((1 / 2 : ℝ) • (x + y)) := by
  refine Real.sqrt_le_iff.mpr
    ⟨mul_nonneg (Real.exp_pos _).le (smoothCoupling_fiber_nonneg h _ _), ?_⟩
  rw [smoothCoupling_fiber_exp h a x, smoothCoupling_fiber_exp h b y,
    smoothCoupling_fiber_exp h ((a + b) / 2) ((1 / 2 : ℝ) • (x + y)),
    ← Real.exp_add, ← Real.exp_add, sq, ← Real.exp_add, Real.exp_le_exp]
  linarith only [smoothCoupling_mid_potential h a b x y]

private lemma smoothCoupling_density_mul {f : Vec k → ℝ}
    (hf : Measurable f) {c : ℝ} (hc : 0 ≤ c) :
    densityLaw (fun x => c * f x) = ENNReal.ofReal c • densityLaw f := by
  unfold densityLaw
  rw [← withDensity_smul _ hf.ennreal_ofReal]
  congr 1
  funext x
  change ENNReal.ofReal (c * f x) = ENNReal.ofReal c * ENNReal.ofReal (f x)
  exact ENNReal.ofReal_mul hc

private lemma smoothCoupling_midpoint {V : ℝ × Vec k → ℝ} {α β : ℝ}
    (h : SmoothPotential V α β) {a b : ℝ}
    {π : Measure (Vec k × Vec k)} {φ ψ : Vec k → ℝ}
    (hπ : OptimalPlan π (densityLaw (lineFiber (expPot V) a))
      (densityLaw (lineFiber (expPot V) b)) φ ψ) :
    π.map (fun z => (1 / 2 : ℝ) • (z.1 + z.2)) ≤
      ENNReal.ofReal (Real.exp (lineLog (expPot V) ((a + b) / 2) -
        (lineLog (expPot V) a + lineLog (expPot V) b) / 2)) •
        densityLaw (lineFiber (expPot V) ((a + b) / 2)) := by
  let o := (a + b) / 2
  let γ := lineLog (expPot V) o -
    (lineLog (expPot V) a + lineLog (expPot V) b) / 2
  let g : Vec k → ℝ := fun x => Real.exp γ * lineFiber (expPot V) o x
  have hg : ∀ x, 0 ≤ g x := fun x =>
    mul_nonneg (Real.exp_pos _).le (smoothCoupling_fiber_nonneg h o x)
  have mg : Measurable g :=
    measurable_const.mul (smoothCoupling_fiber_measurable h o)
  have he : densityLaw g =
      ENNReal.ofReal (Real.exp γ) • densityLaw (lineFiber (expPot V) o) :=
    smoothCoupling_density_mul (smoothCoupling_fiber_measurable h o)
      (Real.exp_pos γ).le
  have hm := midpoint_density
    (smoothCoupling_fiber_nonneg h a) (smoothCoupling_fiber_nonneg h b) hg
    (smoothCoupling_fiber_measurable h a) (smoothCoupling_fiber_measurable h b) mg
    (smoothCoupling_fiber_mass h a) (smoothCoupling_fiber_mass h b)
    (smoothCoupling_mid_ineq h a b) hπ
  exact hm.trans he.le

/-- Equation (4.1): a coupling of the sections at `a` and `b` whose centered cost is
bounded by the curvature, and which is optimal for the quadratic cost, so that its
midpoint has the density bound (4.3). -/
theorem centered_coupling (hSZ : Inputs.SongZhang) : ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℕ) (V : ℝ × Vec k → ℝ) (α β : ℝ), SmoothPotential V α β →
    ∀ a b R : ℝ, a ≤ b → 0 ≤ R →
      (∀ s ∈ Icc a b, ∀ v, quad (cov (lineFiber (expPot V) s)) v ≤ R * sqNorm v) →
      ∃ π : Measure (Vec k × Vec k),
        Coupling π (densityLaw (lineFiber (expPot V) a)) (densityLaw (lineFiber (expPot V) b)) ∧
        Integrable (fun z => sqNorm (z.1 - z.2)) π ∧
        (∫ z, sqNorm ((z.1 - mean (lineFiber (expPot V) a)) -
          (z.2 - mean (lineFiber (expPot V) b))) ∂π) ≤ C * R * curveLength V a b ^ 2 ∧
        π.map (fun z => (1 / 2 : ℝ) • (z.1 + z.2)) ≤
          ENNReal.ofReal (Real.exp (lineLog (expPot V) ((a + b) / 2) -
            (lineLog (expPot V) a + lineLog (expPot V) b) / 2)) •
            densityLaw (lineFiber (expPot V) ((a + b) / 2)) := by
  obtain ⟨C, hC, hstep⟩ := step_transport hSZ
  refine ⟨C ^ 2, by positivity, ?_⟩
  intro k V α β hV a b R hab hR hcov
  let μ : ℝ → Measure (Vec k) := fun s => densityLaw (lineFiber (expPot V) s)
  let m : ℝ → Vec k := fun s => mean (lineFiber (expPot V) s)
  let B : ℝ → ℝ := fun t => C * Real.sqrt R * curveLength V a t
  let g : ℝ → ℝ := fun s => C * Real.sqrt (R * curvature V s)
  have hloc : ∀ s ∈ Icc a b, ∀ δ : ℝ, 0 < δ →
      ∀ᶠ t in 𝓝 s, ∃ τ : Measure (Vec k × Vec k),
        Coupling τ (μ s) (μ t) ∧
        Real.sqrt (∫ z, sqNorm ((z.1 - m s) - (z.2 - m t)) ∂τ) ≤
          |t - s| * (g s + δ) := by
    intro s hs δ hδ
    obtain ⟨h₀, hp, hh⟩ :=
      hstep k V α β hV s R δ hR hδ (hcov s hs)
    filter_upwards [Metric.ball_mem_nhds s hp] with t ht
    rw [Metric.mem_ball, Real.dist_eq] at ht
    obtain ⟨τ, hτ, _, hc⟩ := hh (t - s) ht
    rw [add_sub_cancel] at hτ hc
    refine ⟨τ, hτ, Real.sqrt_le_iff.mpr ⟨?_, hc⟩⟩
    exact mul_nonneg (abs_nonneg _)
      (add_nonneg (mul_nonneg hC.le (Real.sqrt_nonneg _)) hδ.le)
  have h0 : B a = 0 := by
    simp [B, curveLength]
  have hB : ∀ t, HasDerivAt B (g t) t :=
    smoothCoupling_length_deriv hV a C hR
  obtain ⟨π, φ, ψ, hπ, hc⟩ :=
    smoothCoupling_path (μ := μ) (m := m) (B := B) (g := g)
      hab (smoothCoupling_probability hV) (smoothCoupling_moment hV) h0 hB hloc
  refine ⟨π, hπ.coupling, hπ.cost, ?_,
    smoothCoupling_midpoint hV (a := a) (b := b) hπ⟩
  calc
    _ ≤ (C * Real.sqrt R * curveLength V a b) ^ 2 := hc
    _ = C ^ 2 * R * curveLength V a b ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hR]

end CubeMarginal
