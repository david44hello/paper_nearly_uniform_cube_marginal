-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.CompareDefs
public import CubeMarginal.Core.CubeTools
public import CubeMarginal.Core.FiberMarginal
public import CubeMarginal.Core.FiberLaw
public import CubeMarginal.Core.FiberContinuity
public import LogConcaveEntropy278.ConditionalGap
public import LogConcaveEntropy278.LogConcave
public import LogConcaveEntropy278.Basic
public import LogConcaveEntropy278.Affine
public import LogConcaveEntropy278.Density
public import LogConcaveEntropy278.Gibbs
public import LogConcaveEntropy278.Finiteness
public import LogConcaveEntropy278.Port.PaperLib.InformationTheory.Entropy.Differential

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace CubeMarginal

open LogConcaveEntropy278 (Law)
open LogConcaveEntropy278.Affine (FiniteSecondMoments transform mat)

/-! # A linear change of the section coordinates -/

variable {d k : ℕ} {p : Vec d × Vec k → ℝ} {r : ℝ}

/-- The law of `(X, GY)`, up to a constant factor. -/
def turn (G : Vec k ≃ₗ[ℝ] Vec k) (p : Vec d × Vec k → ℝ) : Vec d × Vec k → ℝ :=
  fun z => p (z.1, G.symm z.2)

/-- The absolute determinant. -/
def absDet (G : Vec k ≃ₗ[ℝ] Vec k) : ℝ := |(G : Vec k →ₗ[ℝ] Vec k).det|

theorem absDet_pos (G : Vec k ≃ₗ[ℝ] Vec k) : 0 < absDet G :=
  abs_pos.mpr (LogConcaveEntropy278.Affine.det_ne_zero G)

theorem marginal_turn (G : Vec k ≃ₗ[ℝ] Vec k) (p : Vec d × Vec k → ℝ) (x : Vec d) :
    marginal (turn G p) x = absDet G * marginal p x := by
  have h := LogConcaveEntropy278.Affine.integral_transform G 0 (fun y => p (x, y))
  simp only [transform, sub_zero, integral_div] at h
  rw [div_eq_iff (LogConcaveEntropy278.Affine.abs_det_ne_zero G)] at h
  exact h.trans (mul_comm _ _)

theorem fiber_turn (G : Vec k ≃ₗ[ℝ] Vec k) (p : Vec d × Vec k → ℝ) (x : Vec d) :
    fiber (turn G p) x = transform G 0 (fiber p x) := by
  funext y
  simp only [fiber, marginal_turn, transform, sub_zero, turn]
  rw [div_div, mul_comm (marginal p x)]
  rfl

theorem Regular.fiber_props (h : Regular p r) {x : Vec d} (hx : x ∈ box d r) :
    Law volume (fiber p x) ∧ FiniteSecondMoments (fiber p x) := by
  obtain ⟨hn, hm, -, hmass, hi, ⟨B, hB⟩, -⟩ := h.fiber_law hx
  have h2 : FiniteSecondMoments (fiber p x) := by
    intro j
    refine (hi 1).mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hn y)), pow_one]
    exact mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (f := fun i => y i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j))
      (hn y)
  exact ⟨LogConcaveEntropy278.Affine.law_of_bounded_finiteSecondMoments hn hmass hB h2, h2⟩

theorem mean_turn (h : Regular p r) (G : Vec k ≃ₗ[ℝ] Vec k) {x : Vec d} (hx : x ∈ box d r) :
    mean (fiber (turn G p) x) = G (mean (fiber p x)) := by
  obtain ⟨hl, h2⟩ := h.fiber_props hx
  rw [fiber_turn]
  exact (LogConcaveEntropy278.Affine.mean_transform G 0 hl h2).trans (add_zero _)

theorem cov_turn (h : Regular p r) (G : Vec k ≃ₗ[ℝ] Vec k) {x : Vec d} (hx : x ∈ box d r) :
    cov (fiber (turn G p) x) = mat G * cov (fiber p x) * (mat G).transpose := by
  obtain ⟨hl, h2⟩ := h.fiber_props hx
  rw [fiber_turn]
  exact LogConcaveEntropy278.Affine.cov_transform G 0 hl h2

theorem logRatio_turn (h : Regular p r) (G : Vec k ≃ₗ[ℝ] Vec k) {x : Vec d} (hx : x ∈ box d r) :
    logRatio (turn G p) x = logRatio p x := by
  have hl (z : Vec d) (hz : z ∈ box d r) :
      Real.log (relDensity (turn G p) z) = Real.log (absDet G) + Real.log (relDensity p z) := by
    have hm := h.positive z hz
    rw [relDensity, relDensity, marginal_turn, mul_left_comm,
      Real.log_mul (absDet_pos G).ne' (by positivity)]
  have hc : ContinuousOn (fun z => Real.log (relDensity p z)) (cube d) := by
    have := (h.logRatio_continuous.add (continuousOn_const
      (c := ∫ z, Real.log (relDensity p z) ∂cubeProb d))).mono (cube_subset_box h.one_lt)
    refine this.congr fun z _ => ?_
    simp only [logRatio, Pi.add_apply, sub_add_cancel]
  have hi : (∫ z, Real.log (relDensity (turn G p) z) ∂cubeProb d) =
      Real.log (absDet G) + ∫ z, Real.log (relDensity p z) ∂cubeProb d := by
    rw [integral_congr_ae ((ae_mem_cube d).mono fun z hz => hl z (cube_subset_box h.one_lt hz)),
      integral_add (integrable_const _) (integrable_cube hc), integral_const, probReal_univ,
      one_smul]
  rw [logRatio, logRatio, hi, hl x hx]
  ring

theorem Regular.turn (h : Regular p r) (G : Vec k ≃ₗ[ℝ] Vec k) : Regular (turn G p) r where
  one_lt := h.one_lt
  nonneg z := h.nonneg _
  measurable := h.measurable.comp
    (measurable_fst.prodMk (G.symm.toContinuousLinearEquiv.continuous.measurable.comp measurable_snd))
  logConcave x y t h0 h1 := by
    have := h.logConcave (x.1, G.symm x.2) (y.1, G.symm y.2) t h0 h1
    simpa only [CubeMarginal.turn, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, map_add,
      map_smul, Prod.smul_mk, Prod.mk_add_mk] using this
  even z := by
    have := h.even (z.1, G.symm z.2)
    simpa only [CubeMarginal.turn, Prod.fst_neg, Prod.snd_neg, map_neg, Prod.neg_mk] using this
  integrable := by
    haveI : Measure.IsAddHaarMeasure (volume : Measure (Vec d × Vec k)) := by
      rw [Measure.volume_eq_prod]; infer_instance
    let T : (Vec d × Vec k) ≃ₗ[ℝ] (Vec d × Vec k) := (LinearEquiv.refl ℝ (Vec d)).prodCongr G.symm
    have hT : LinearMap.det (T : (Vec d × Vec k) →ₗ[ℝ] (Vec d × Vec k)) ≠ 0 :=
      T.isUnit_det'.ne_zero
    have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (Vec d × Vec k)) hT
    have hi : Integrable p (volume.map (T : (Vec d × Vec k) →ₗ[ℝ] (Vec d × Vec k))) := by
      rw [hmap]; exact h.integrable.smul_measure ENNReal.ofReal_ne_top
    exact hi.comp_measurable T.toContinuousLinearEquiv.continuous.measurable
  positive x hx := by
    rw [marginal_turn]; exact mul_pos (absDet_pos G) (h.positive x hx)

/-- `logRatio` has mean zero, so it is an even concave profile. -/
theorem Regular.profile (h : Regular p r) {ε : ℝ} (h0 : 0 ≤ ε)
    (hl : ∀ x ∈ box d r, -ε ≤ logRatio p x) : EvenProfile (logRatio p) ε r where
  one_lt := h.one_lt
  nonneg := h0
  concave := h.logRatio_concave
  even x _ := h.symmetries.1 x
  mean_zero := by
    have hc : ContinuousOn (fun z => Real.log (relDensity p z)) (cube d) := by
      have := (h.logRatio_continuous.add (continuousOn_const
        (c := ∫ z, Real.log (relDensity p z) ∂cubeProb d))).mono (cube_subset_box h.one_lt)
      refine this.congr fun z _ => ?_
      simp only [logRatio, Pi.add_apply, sub_add_cancel]
    simp only [logRatio]
    rw [integral_sub (integrable_cube hc) (integrable_const _), integral_const, probReal_univ,
      one_smul, sub_self]
  lower := hl

/-! ### The two cost functions -/

theorem chordCost_mono {γ τ σ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 ≤ τ) (h : τ ≤ σ) :
    chordCost γ τ ≤ chordCost γ σ := by
  unfold chordCost
  refine mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) ?_) hγ
  gcongr

theorem chordCost_nonneg {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 ≤ τ) : 0 ≤ chordCost γ τ :=
  mul_nonneg hγ (Real.log_nonneg (by linarith [show 0 ≤ τ / (2 * γ) by positivity]))

theorem defect_nonneg {v : ℝ} (hv : 0 ≤ v) : 0 ≤ defect v := mul_nonneg hv (sq_nonneg _)

theorem Delta_eq (p : Vec d × Vec k → ℝ) : Delta p = deltaOf (logRatio p) := rfl

end CubeMarginal
