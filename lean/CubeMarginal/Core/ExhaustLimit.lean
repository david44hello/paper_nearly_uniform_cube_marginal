-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Core.ExhaustDefs
public import CubeMarginal.Core.ExhaustRegular
public import CubeMarginal.Core.ExhaustTools

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace CubeMarginal

open LogConcaveEntropy278 (Law gaussianEntropy)
open LogConcaveEntropy278.Affine (FiniteSecondMoments)

variable {d k : ℕ} {p : Vec d × Vec k → ℝ}

/-- Polynomial decay of an even log-concave density. -/
private theorem decay (hp : EvenLogConcaveDensity p) :
    ∃ B : ℝ, 0 < B ∧ ∀ z, (1 + ‖z.2‖) ^ (k + 4) * p z ≤ B := by
  have h0 := lossFinite_zero_pos hp
  obtain ⟨C, hC⟩ := lossFinite_level hp (t := p 0 / Real.exp 1) (by positivity)
  set D : ℝ := max C 0 with hD
  have hD0 : 0 ≤ D := le_max_right _ _
  refine ⟨(1 + D) ^ (k + 4) * ((k + 4).factorial * Real.exp 2 * p 0), by positivity, fun z => ?_⟩
  rcases (hp.nonneg z).eq_or_lt with hz | hz
  · rw [← hz, mul_zero]; positivity
  set t := Real.log (p 0) - Real.log (p z) with ht
  have ht0 : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log hz
    (lossFinite_peak hp.nonneg hp.logConcave hp.even z))
  have h1 : ‖z.2‖ ≤ D * (2 + t) := by
    refine (norm_snd_le z).trans ((lossFinite_norm_bound hp hC hz).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  have h2 : 1 + ‖z.2‖ ≤ (1 + D) * (2 + t) := by nlinarith
  have h3 : (2 + t) ^ (k + 4) ≤ (k + 4).factorial * Real.exp (2 + t) := by
    have := Real.pow_div_factorial_le_exp (2 + t) (by linarith) (k + 4)
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h4 : p z = p 0 * Real.exp (-t) := by
    rw [ht, neg_sub, Real.exp_sub, Real.exp_log hz, Real.exp_log h0]
    field_simp
  calc (1 + ‖z.2‖) ^ (k + 4) * p z ≤ ((1 + D) * (2 + t)) ^ (k + 4) * p z :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 _) hz.le
    _ ≤ (1 + D) ^ (k + 4) * ((k + 4).factorial * Real.exp (2 + t)) * p z := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h3 (by positivity)) hz.le
    _ = _ := by
        rw [h4, Real.exp_add, Real.exp_neg]
        field_simp

/-- The majorant of the sections. -/
private def tail (k : ℕ) (y : Vec k) : ℝ := (1 + ‖y‖) ^ (-((k : ℝ) + 2))

private theorem tail_integrable (k : ℕ) : Integrable (tail k) := by
  refine integrable_one_add_norm ?_
  simp

private theorem decay_sq {B : ℝ} (hB : ∀ z, (1 + ‖z.2‖) ^ (k + 4) * p z ≤ B) (z : Vec d × Vec k) :
    (1 + ‖z.2‖) ^ 2 * p z ≤ B * tail k z.2 := by
  have h1 : 0 < 1 + ‖z.2‖ := by positivity
  have h2 : tail k z.2 = ((1 + ‖z.2‖) ^ (k + 2))⁻¹ := by
    rw [tail, Real.rpow_neg h1.le, show (k : ℝ) + 2 = ((k + 2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  rw [h2, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc _ = (1 + ‖z.2‖) ^ (k + 4) * p z := by ring
    _ ≤ B := hB z

/-- A log-concave function is continuous almost everywhere. -/
private theorem ae_continuousAt (hn : ∀ z, 0 ≤ p z) (hc : LogConcave p) :
    ∀ᵐ z : Vec d × Vec k, ContinuousAt p z := by
  haveI : Measure.IsAddHaarMeasure (volume : Measure (Vec d × Vec k)) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have hmix (z w : Vec d × Vec k) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
      p z ^ a * p w ^ b ≤ p (a • z + b • w) := by
    have ht := hc z w b hb (by linarith)
    rwa [show 1 - b = a by linarith] at ht
  have hlog : ConcaveOn ℝ {z | 0 < p z} (fun z => Real.log (p z)) := by
    refine concaveOn_iff_forall_pos.mpr ⟨convex_iff_forall_pos.mpr ?_, ?_⟩
    · intro z hz w hw a b ha hb hab
      exact (mul_pos (Real.rpow_pos_of_pos hz a) (Real.rpow_pos_of_pos hw b)).trans_le
        (hmix z w ha hb hab)
    · intro z hz w hw a b ha hb hab
      have hz1 : 0 < p z := hz
      have hw1 : 0 < p w := hw
      have hz' := Real.rpow_pos_of_pos hz1 a
      have hw' := Real.rpow_pos_of_pos hw1 b
      have hl := Real.log_le_log (mul_pos hz' hw') (hmix z w ha hb hab)
      rw [Real.log_mul hz'.ne' hw'.ne', Real.log_rpow hz1, Real.log_rpow hw1] at hl
      exact hl
  have hfr : ∀ᵐ z : Vec d × Vec k, z ∉ frontier {z | 0 < p z} :=
    compl_mem_ae_iff.mpr (hlog.1.addHaar_frontier volume)
  filter_upwards [hfr] with z hz
  by_cases hcl : z ∈ closure {w | 0 < p w}
  · have hint : z ∈ interior {w | 0 < p w} := by
      by_contra hn'; exact hz ⟨hcl, hn'⟩
    have hc' := hlog.continuousOn_interior.continuousAt (isOpen_interior.mem_nhds hint)
    refine hc'.rexp.congr ?_
    filter_upwards [isOpen_interior.mem_nhds hint] with w hw
    exact Real.exp_log (show 0 < p w from interior_subset hw)
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
      (show z ∈ (closure {w | 0 < p w})ᶜ from hcl)] with w hw
    exact le_antisymm (hn w) (le_of_not_gt fun hw' =>
      hw (subset_closure (show w ∈ {v | 0 < p v} from hw')))

/-- The part over the open cube. -/
private def slab (d k : ℕ) : Set (Vec d × Vec k) := openCube d ×ˢ (univ : Set (Vec k))

private theorem measurableSet_slab : MeasurableSet (slab d k) :=
  (isOpen_box d 1).measurableSet.prod MeasurableSet.univ

private theorem majorant_integrable (B : ℝ) :
    Integrable (fun z : Vec d × Vec k => B * tail k z.2) (volume.restrict (slab d k)) := by
  have hfin : IsFiniteMeasure (volume.restrict (openCube d)) := by
    refine ⟨?_⟩
    rw [Measure.restrict_apply_univ]
    exact (measure_mono (openCube_subset_cube d)).trans_lt (isCompact_cube d).measure_lt_top
  have hm : (volume : Measure (Vec d × Vec k)).restrict (slab d k) =
      (volume.restrict (openCube d)).prod volume := by
    rw [slab, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hm]
  have := (integrable_const (μ := volume.restrict (openCube d)) B).mul_prod (tail_integrable k)
  exact this

private theorem marginal_total (hp : EvenLogConcaveDensity p) (hb : CubeBase p) :
    (∫ z in slab d k, p z) = 1 ∧ ∀ᵐ z, z ∉ slab d k → p z = 0 := by
  have hi : Integrable p := lossFinite_integrable hp
  have hi' : Integrable p (volume.prod volume) := hi
  have hopen : MeasurableSet (openCube d) := (isOpen_box d 1).measurableSet
  have e1 : (∫ z in slab d k, p z) = ∫ x in openCube d, marginal p x := by
    rw [slab, Measure.volume_eq_prod, setIntegral_prod _ hi'.integrableOn]
    simp only [Measure.restrict_univ, marginal]
  have hnull : ∀ᵐ x : Vec d, x ∉ openCube d → marginal p x = 0 := by
    have ho := (ae_restrict_iff' (measurableSet_cube d)).mp
      ((cubeProb_ac d).ae_le (ae_mem_openCube d))
    filter_upwards [hb.supported, ho] with x h1 h2 hx
    exact h1 fun hc => hx (h2 hc)
  have e2 : (∫ x in openCube d, marginal p x) = ∫ x, marginal p x := by
    rw [← integral_indicator hopen]
    refine integral_congr_ae (hnull.mono fun x hx => ?_)
    by_cases h : x ∈ openCube d
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hx h]
  have e3 : (∫ x, marginal p x) = 1 := by
    rw [← hp.mass, Measure.volume_eq_prod, integral_prod _ hi']; rfl
  have e4 : (∫ z in slab d k, p z) = 1 := e1.trans (e2.trans e3)
  refine ⟨e4, ?_⟩
  have e5 := integral_add_compl (measurableSet_slab (d := d) (k := k)) hi
  rw [e4, hp.mass] at e5
  have e6 : (∫ z in (slab d k)ᶜ, p z) = 0 := by linarith
  have e7 := (setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hp.nonneg)
    hi.integrableOn).mp e6
  exact (ae_restrict_iff' measurableSet_slab.compl).mp e7

/-- Convergence of the moments. -/
private theorem moment_tendsto (hp : EvenLogConcaveDensity p) (hb : CubeBase p)
    {Φ : Vec d × Vec k → ℝ} (hΦ : Continuous Φ)
    (hK : ∀ z, z.1 ∈ cube d → |Φ z| ≤ (1 + ‖z.2‖) ^ 2) :
    Integrable (fun z => Φ z * p z) ∧
      (∀ s, 0 < s → s < 1 → Integrable (fun z => Φ z * restrictBase s p z)) ∧
      Tendsto (fun s => ∫ z, Φ z * restrictBase s p z) (𝓝[<] 1) (𝓝 (∫ z, Φ z * p z)) := by
  obtain ⟨B, hB0, hB⟩ := decay hp
  obtain ⟨hmass, hout⟩ := marginal_total hp hb
  have hmeas (s : ℝ) : Measurable fun z : Vec d × Vec k => p (s • z.1, z.2) :=
    hp.measurable.comp ((measurable_fst.const_smul s).prodMk measurable_snd)
  have hdom {Ψ : Vec d × Vec k → ℝ} (hK' : ∀ z, z.1 ∈ cube d → |Ψ z| ≤ (1 + ‖z.2‖) ^ 2) (s : ℝ)
      (z : Vec d × Vec k) (hz : z.1 ∈ cube d) : ‖Ψ z * p (s • z.1, z.2)‖ ≤ B * tail k z.2 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hp.nonneg _)]
    exact (mul_le_mul_of_nonneg_right (hK' z hz) (hp.nonneg _)).trans (decay_sq hB (s • z.1, z.2))
  have hmem : ∀ᵐ z ∂(volume : Measure (Vec d × Vec k)).restrict (slab d k), z.1 ∈ cube d :=
    (ae_restrict_mem measurableSet_slab).mono fun z hz => openCube_subset_cube d hz.1
  have hint {Ψ : Vec d × Vec k → ℝ} (hΨ : Continuous Ψ)
      (hK' : ∀ z, z.1 ∈ cube d → |Ψ z| ≤ (1 + ‖z.2‖) ^ 2) (s : ℝ) :
      Integrable (fun z => Ψ z * p (s • z.1, z.2)) (volume.restrict (slab d k)) :=
    (majorant_integrable B).mono' (hΨ.measurable.mul (hmeas s)).aestronglyMeasurable
      (hmem.mono fun z hz => hdom hK' s z hz)
  have hlim {Ψ : Vec d × Vec k → ℝ} (hΨ : Continuous Ψ)
      (hK' : ∀ z, z.1 ∈ cube d → |Ψ z| ≤ (1 + ‖z.2‖) ^ 2) :
      Tendsto (fun s : ℝ => ∫ z in slab d k, Ψ z * p (s • z.1, z.2)) (𝓝[<] 1)
        (𝓝 (∫ z in slab d k, Ψ z * p z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => B * tail k z.2)
      (Eventually.of_forall fun s => (hint hΨ hK' s).aestronglyMeasurable)
      (Eventually.of_forall fun s => hmem.mono fun z hz => hdom hK' s z hz)
      (majorant_integrable B) ?_
    filter_upwards [ae_restrict_of_ae (ae_continuousAt hp.nonneg hp.logConcave)] with z hz
    refine Tendsto.const_mul _ ?_
    have h1 : ContinuousAt (fun s : ℝ => ((s • z.1, z.2) : Vec d × Vec k)) 1 := by fun_prop
    have h2 := h1.tendsto
    simp only [one_smul] at h2
    exact (hz.tendsto.comp h2).mono_left nhdsWithin_le_nhds
  have hone : ∀ z : Vec d × Vec k, z.1 ∈ cube d → |(1 : ℝ)| ≤ (1 + ‖z.2‖) ^ 2 := fun z _ => by
    rw [abs_one]; exact one_le_pow₀ (by linarith [norm_nonneg z.2])
  have hZ := hlim (Ψ := fun _ => 1) continuous_const hone
  simp only [one_mul] at hZ
  rw [hmass] at hZ
  have hform (s : ℝ) : (fun z => Φ z * restrictBase s p z) = (slab d k).indicator
      fun z => Φ z * p (s • z.1, z.2) / ∫ w in slab d k, p (s • w.1, w.2) := by
    funext z
    by_cases hz : z ∈ slab d k
    · rw [indicator_of_mem hz, restrictBase, indicator_of_mem (show z ∈ openCube d ×ˢ univ from hz)]
      exact (mul_div_assoc _ _ _).symm
    · rw [indicator_of_notMem hz, restrictBase,
        indicator_of_notMem (show z ∉ openCube d ×ˢ univ from hz), zero_div, mul_zero]
  have hp1 : (fun z => Φ z * p z) =ᵐ[volume] (slab d k).indicator fun z => Φ z * p z := by
    filter_upwards [hout] with z hz
    by_cases h : z ∈ slab d k
    · rw [indicator_of_mem h]
    · rw [indicator_of_notMem h, hz h, mul_zero]
  have hi1 : IntegrableOn (fun z => Φ z * p z) (slab d k) := by
    have := hint hΦ hK 1
    simp only [one_smul] at this
    exact this
  refine ⟨((integrable_indicator_iff measurableSet_slab).mpr hi1).congr hp1.symm, fun s _ _ => ?_, ?_⟩
  · rw [hform s, integrable_indicator_iff measurableSet_slab]
    exact (hint hΦ hK s).div_const _
  · rw [integral_congr_ae hp1, integral_indicator measurableSet_slab]
    have h1 := (hlim hΦ hK).div hZ one_ne_zero
    rw [div_one] at h1
    refine h1.congr fun s => ?_
    rw [hform s, integral_indicator measurableSet_slab, integral_div]
    rfl

private theorem coord_bound (z : Vec d × Vec k) (hz : z.1 ∈ cube d) (i : Fin d ⊕ Fin k) :
    |jointCoord z i| ≤ 1 + ‖z.2‖ := by
  cases i with
  | inl i => exact (hz i).trans (by linarith [norm_nonneg z.2])
  | inr i => exact (norm_le_pi_norm z.2 i).trans (by linarith)

private theorem coord_continuous (i : Fin d ⊕ Fin k) :
    Continuous fun z : Vec d × Vec k => jointCoord z i := by
  cases i <;> simp only [jointCoord, Sum.elim_inl, Sum.elim_inr] <;> fun_prop

private theorem jointCov_expand {q : Vec d × Vec k → ℝ} (hmass : (∫ z, q z) = 1)
    (h0 : Integrable q) (h1 : ∀ i, Integrable fun z => jointCoord z i * q z)
    (h2 : ∀ i j, Integrable fun z => jointCoord z i * jointCoord z j * q z) (i j : Fin d ⊕ Fin k) :
    jointCov q i j = (∫ z, jointCoord z i * jointCoord z j * q z) - jointMean q i * jointMean q j := by
  have he : (fun z => (jointCoord z i - jointMean q i) * (jointCoord z j - jointMean q j) * q z) =
      fun z => jointCoord z i * jointCoord z j * q z - (jointMean q j * (jointCoord z i * q z) +
        (jointMean q i * (jointCoord z j * q z) - jointMean q i * jointMean q j * q z)) := by
    funext z; ring
  have i1 := (h1 i).const_mul (jointMean q j)
  have i2 := (h1 j).const_mul (jointMean q i)
  have i3 := h0.const_mul (jointMean q i * jointMean q j)
  have i4 : Integrable fun z => jointMean q i * (jointCoord z j * q z) -
    jointMean q i * jointMean q j * q z := i2.sub i3
  have i5 : Integrable fun z => jointMean q j * (jointCoord z i * q z) +
      (jointMean q i * (jointCoord z j * q z) - jointMean q i * jointMean q j * q z) := i1.add i4
  have m1 : (∫ z, jointCoord z i * q z) = jointMean q i := rfl
  have m2 : (∫ z, jointCoord z j * q z) = jointMean q j := rfl
  simp only [jointCov, Matrix.of_apply]
  rw [he, integral_sub (h2 i j) i5, integral_add i1 i4, integral_sub i2 i3, integral_const_mul,
    integral_const_mul, integral_const_mul, hmass, m1, m2]
  ring

private theorem jointCov_tendsto (hd : 1 ≤ d) (hk : 1 ≤ k) (hp : EvenLogConcaveDensity p)
    (hb : CubeBase p) (hf : nearness p ≠ ⊤) :
    Tendsto (fun s => jointCov (restrictBase s p)) (𝓝[<] 1) (𝓝 (jointCov p)) := by
  have hsq (z : Vec d × Vec k) : 1 + ‖z.2‖ ≤ (1 + ‖z.2‖) ^ 2 := by nlinarith [norm_nonneg z.2]
  have k1 (i : Fin d ⊕ Fin k) := moment_tendsto hp hb (coord_continuous i)
    fun z hz => (coord_bound z hz i).trans (hsq z)
  have k2 (i j : Fin d ⊕ Fin k) := moment_tendsto hp hb
    (Φ := fun z => jointCoord z i * jointCoord z j) ((coord_continuous i).mul (coord_continuous j))
    fun z hz => by
      rw [abs_mul, sq]
      exact mul_le_mul (coord_bound z hz i) (coord_bound z hz j) (abs_nonneg _) (by positivity)
  have hIoo : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s ∧ s < 1 := Ioo_mem_nhdsLT zero_lt_one
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
  rw [jointCov_expand hp.mass (lossFinite_integrable hp) (fun i => (k1 i).1) (fun i j => (k2 i j).1)]
  refine Tendsto.congr' ?_ ((k2 i j).2.2.sub ((k1 i).2.2.mul (k1 j).2.2))
  filter_upwards [hIoo] with s hs
  have hP := (restrictBase_regular hd hk hp hb hf hs.1 hs.2).2.1
  exact (jointCov_expand hP.mass (lossFinite_integrable hP) (fun i => (k1 i).2.1 s hs.1 hs.2)
    (fun i j => (k2 i j).2.1 s hs.1 hs.2) i j).symm

private theorem logdet_tendsto {m : ℕ} {A : ℝ → Mat m} {A₀ : Mat m}
    (h : Tendsto A (𝓝[<] 1) (𝓝 A₀)) (hA : A₀.PosDef) :
    Tendsto (fun s => Real.log (A s).det) (𝓝[<] 1) (𝓝 (Real.log A₀.det)) :=
  (((Continuous.matrix_det continuous_id).tendsto A₀).comp h).log hA.det_pos.ne'

private theorem inv_tendsto {m : ℕ} {A : ℝ → Mat m} {A₀ : Mat m}
    (h : Tendsto A (𝓝[<] 1) (𝓝 A₀)) (hA : A₀.PosDef) :
    Tendsto (fun s => (A s)⁻¹) (𝓝[<] 1) (𝓝 A₀⁻¹) := by
  have h1 := ((Continuous.matrix_det continuous_id).tendsto A₀).comp h
  have h2 := ((Continuous.matrix_adjugate continuous_id).tendsto A₀).comp h
  have h3 := (h1.inv₀ hA.det_pos.ne').smul h2
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact h3

private theorem mul_tendsto {l m n : ℕ} {A : ℝ → Matrix (Fin l) (Fin m) ℝ}
    {B : ℝ → Matrix (Fin m) (Fin n) ℝ} {A₀ : Matrix (Fin l) (Fin m) ℝ} {B₀ : Matrix (Fin m) (Fin n) ℝ}
    (hA : Tendsto A (𝓝[<] 1) (𝓝 A₀)) (hB : Tendsto B (𝓝[<] 1) (𝓝 B₀)) :
    Tendsto (fun s => A s * B s) (𝓝[<] 1) (𝓝 (A₀ * B₀)) :=
  ((continuous_fst.matrix_mul continuous_snd).tendsto (A₀, B₀)).comp (hA.prodMk_nhds hB)

section Law

variable (hd : 1 ≤ d) (hk : 1 ≤ k) (hp : EvenLogConcaveDensity p) (hb : CubeBase p)
  (hf : nearness p ≠ ⊤)

include hd hk hp hb hf

/-- The logarithm of the determinant of the conditional covariance is continuous and bounded. -/
private theorem logdet_props :
    ContinuousOn (fun x => Real.log (cov (fiber p x)).det) (openCube d) ∧
      ∃ M : ℝ, ∀ x ∈ openCube d, |Real.log (cov (fiber p x)).det| ≤ M := by
  have hreg := scaleBase_regular hd hk hp hb hf (s := 1 / 2) (by norm_num) (by norm_num)
  have hfib (x : Vec d) : fiber p x = fiber (scaleBase (1 / 2) p) ((2 : ℝ) • x) := by
    have : (1 / 2 : ℝ) • (2 : ℝ) • x = x := by rw [smul_smul]; norm_num
    funext y
    change p (x, y) / marginal p x = p ((1 / 2 : ℝ) • (2 : ℝ) • x, y) /
      marginal p ((1 / 2 : ℝ) • (2 : ℝ) • x)
    rw [this]
  have hbox {x : Vec d} (hx : x ∈ openCube d) := two_smul_mem hd hk hp hb hf hx
  have hpd {x : Vec d} (hx : x ∈ openCube d) : (cov (fiber p x)).PosDef := by
    rw [hfib]; exact (hreg.fiber_law (hbox hx)).2.2.2.2.2.2
  constructor
  · have hc : ContinuousOn (fun x => cov (fiber p x)) (openCube d) := by
      simp only [hfib]
      exact hreg.cov_continuous.comp (by fun_prop) fun x hx => hbox hx
    exact ((Continuous.matrix_det continuous_id).comp_continuousOn hc).log
      fun x hx => (hpd hx).det_pos.ne'
  · obtain ⟨B, hB0, hB⟩ := decay hp
    set κ := ∫ z, Real.log (relDensity p z) ∂cubeProb d with hκ
    set m₀ : ℝ := (2 ^ d)⁻¹ * Real.exp (κ - (nearness p).toReal) with hm₀
    have hm₀pos : 0 < m₀ := by positivity
    have hmarg {x : Vec d} (hx : x ∈ openCube d) : m₀ ≤ marginal p x := by
      have h1 := hb.positive x hx
      have h2 := logRatio_lower hd hk hp hb hf hx
      have h3 : κ - (nearness p).toReal ≤ Real.log (relDensity p x) := by
        rw [logRatio] at h2; linarith
      have h4 : Real.exp (κ - (nearness p).toReal) ≤ relDensity p x := by
        rw [← Real.exp_log (show 0 < relDensity p x from mul_pos (by positivity) h1)]
        exact Real.exp_le_exp.mpr h3
      rw [hm₀, inv_mul_le_iff₀ (by positivity)]
      exact h4
    set J := ∫ y, tail k y with hJ
    set U : ℝ := k * (B * J / m₀) with hU
    set S : ℝ := max 1 (p 0 / m₀) with hS
    set Lw : ℝ := 2 * (-Real.log S - gaussianEntropy k) with hLw
    refine ⟨max U (-Lw), fun x hx => ?_⟩
    have hpos := hb.positive x hx
    have hle := hmarg hx
    obtain ⟨hl, h2⟩ := hreg.fiber_props (hbox hx)
    rw [← hfib] at hl h2
    have hpdx := hpd hx
    have hup : Real.log (cov (fiber p x)).det ≤ U := by
      refine (lossFinite_logdet_le_trace hpdx).trans ?_
      have hi (i : Fin k) : cov (fiber p x) i i ≤ B * J / m₀ := by
        rw [lossFinite_cov_eq hl h2 i i]
        have h3 : (∫ y, y i * y i * fiber p x y) ≤ B * J / m₀ := by
          have h4 : ∀ y, y i * y i * fiber p x y ≤ B / m₀ * tail k y := by
            intro y
            have h5 : y i * y i ≤ (1 + ‖y‖) ^ 2 := by
              have := norm_le_pi_norm y i
              rw [Real.norm_eq_abs] at this
              calc y i * y i = |y i| ^ 2 := by rw [sq_abs, sq]
                _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
            have h6 := decay_sq hB (x, y)
            calc y i * y i * fiber p x y ≤ (1 + ‖y‖) ^ 2 * fiber p x y :=
                  mul_le_mul_of_nonneg_right h5 (hl.nonneg y)
              _ = (1 + ‖y‖) ^ 2 * p (x, y) / marginal p x := (mul_div_assoc _ _ _).symm
              _ ≤ B * tail k y / marginal p x := div_le_div_of_nonneg_right h6 hpos.le
              _ ≤ B * tail k y / m₀ := div_le_div_of_nonneg_left
                  (mul_nonneg hB0.le (Real.rpow_nonneg (by positivity) _)) hm₀pos hle
              _ = _ := by ring
          have h7 : Integrable fun y => y i * y i * fiber p x y := by
            simpa only [sq] using h2 i
          refine (integral_mono h7 ((tail_integrable k).const_mul _) h4).trans (le_of_eq ?_)
          rw [integral_const_mul]; ring
        have h8 : 0 ≤ mean (fiber p x) i * mean (fiber p x) i := mul_self_nonneg _
        linarith
      calc (cov (fiber p x)).trace = ∑ i, cov (fiber p x) i i := rfl
        _ ≤ ∑ _i : Fin k, B * J / m₀ := Finset.sum_le_sum fun i _ => hi i
        _ = U := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hlow : Lw ≤ Real.log (cov (fiber p x)).det := by
      have h3 : LogConcaveEntropy278.entropy volume (fiber p x) ≤
          gaussianEntropy k + Real.log (cov (fiber p x)).det / 2 :=
        LogConcaveEntropy278.Affine.entropy_le_gaussian hl h2
      have h4 : -Real.log S ≤ LogConcaveEntropy278.entropy volume (fiber p x) := by
        have h5 : ∀ y, fiber p x y * Real.log (fiber p x y) ≤ Real.log S * fiber p x y := by
          intro y
          rcases (hl.nonneg y).eq_or_lt with h0 | h0
          · rw [← h0]; simp
          · rw [mul_comm]
            refine mul_le_mul_of_nonneg_right (Real.log_le_log h0 ?_) h0.le
            refine le_trans ?_ (le_max_right _ _)
            calc fiber p x y ≤ p 0 / marginal p x := div_le_div_of_nonneg_right
                  (lossFinite_peak hp.nonneg hp.logConcave hp.even _) hpos.le
              _ ≤ _ := div_le_div_of_nonneg_left (hp.nonneg 0) hm₀pos hle
        have h6 := integral_mono hl.logInt (hl.integrable.const_mul _) h5
        rw [integral_const_mul, hl.mass, mul_one] at h6
        exact neg_le_neg h6
      rw [hLw]; linarith
    exact abs_le.mpr ⟨by linarith [le_max_right U (-Lw)], hup.trans (le_max_left _ _)⟩

/-- Averages with the weight `e^u` of the scaled law. -/
private theorem weighted_tendsto {g : Vec d → ℝ} (hg : ContinuousOn g (openCube d)) {M : ℝ}
    (hM : ∀ x ∈ openCube d, |g x| ≤ M) :
    Tendsto (fun s : ℝ => ∫ x, Real.exp (logRatio (scaleBase s p) x) * g (s • x) ∂cubeProb d)
      (𝓝[<] 1) (𝓝 (∫ x, Real.exp (logRatio p x) * g x ∂cubeProb d)) := by
  obtain ⟨U, hU⟩ := logRatio_bounded hd hk hp hb hf
  have hcont := logRatio_continuousOn hd hk hp hb hf
  have h1 := scale_tendsto (hcont.rexp.mul hg) (M := Real.exp U * M) (fun x hx => by
    simp only [Pi.mul_apply]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hU x hx))) (hM x hx)
      (abs_nonneg _) (Real.exp_pos _).le) (w := fun _ => 1) continuousOn_const
  have h2 := (scaleMean_tendsto hd hk hp hb hf).neg.rexp.mul h1
  rw [neg_zero, Real.exp_zero, one_mul] at h2
  simp only [one_mul, Pi.mul_apply] at h2
  refine h2.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with s hs
  rw [← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [scaleBase_eq hd hk hp hb hf hs.1 hs.2]
  rw [sub_eq_neg_add, Real.exp_add, mul_assoc]

/-- All quantities of the theorem converge as the smaller cubes exhaust the cube. The lower
bound of `u` is taken on the whole larger cube. -/
theorem restrictBase_tendsto_aux :
    Tendsto (fun s => loss (restrictBase s p)) (𝓝[<] 1) (𝓝 (loss p)) ∧
      Tendsto (fun s => Delta (restrictBase s p)) (𝓝[<] 1) (𝓝 (Delta p)) ∧
      Tendsto (fun s => gap (marginal (restrictBase s p))) (𝓝[<] 1) (𝓝 (gap (marginal p))) ∧
      ∃ e : ℝ → ℝ, Tendsto e (𝓝[<] 1) (𝓝 (nearness p).toReal) ∧ ∀ s, 0 < s → s < 1 →
        0 ≤ e s ∧ ∀ x ∈ box d s⁻¹, -e s ≤ logRatio (scaleBase s p) x := by
  have hIoo : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s ∧ s < 1 := Ioo_mem_nhdsLT zero_lt_one
  obtain ⟨U, hU⟩ := logRatio_bounded hd hk hp hb hf
  have hcont := logRatio_continuousOn hd hk hp hb hf
  obtain ⟨hψc, Mψ, hMψ⟩ := logdet_props hd hk hp hb hf
  have hreg {s : ℝ} (h0 : 0 < s) (h1 : s < 1) := restrictBase_regular hd hk hp hb hf h0 h1
  have hJ := jointCov_tendsto hd hk hp hb hf
  obtain ⟨-, -, -, hJpd, hApd, hRpd, -⟩ := finite_integrals hd hk hp hb hf
  obtain ⟨hA, hR⟩ := residualCov_blocks hd hk hp hb hf
  have hsub {ι κ : Type} [Fintype ι] [Fintype κ] (f : ι → Fin d ⊕ Fin k) (g : κ → Fin d ⊕ Fin k) :
      Tendsto (fun s => (jointCov (restrictBase s p)).submatrix f g) (𝓝[<] 1)
        (𝓝 ((jointCov p).submatrix f g)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hJ (f i)) (g j)
  -- the weights
  have hE1 : Tendsto (fun s : ℝ => ∫ x, Real.exp (logRatio (scaleBase s p) x) ∂cubeProb d)
      (𝓝[<] 1) (𝓝 (∫ x, Real.exp (logRatio p x) ∂cubeProb d)) := by
    have := weighted_tendsto hd hk hp hb hf (g := fun _ => 1) continuousOn_const (M := 1)
      (fun _ _ => by simp)
    simpa only [mul_one] using this
  have hu1 : Integrable (fun x => Real.exp (logRatio p x)) (cubeProb d) := by
    refine Integrable.of_bound (hb.logIntegrable.sub (integrable_const _)).aestronglyMeasurable.aemeasurable.exp.aestronglyMeasurable
      (Real.exp U) ((ae_mem_openCube d).mono fun x hx => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hU x hx))
  have hum : AEMeasurable (logRatio p) (cubeProb d) :=
    (hb.logIntegrable.sub (integrable_const _)).aemeasurable
  have hZ : 0 < ∫ x, Real.exp (logRatio p x) ∂cubeProb d := integral_exp_pos hu1
  have htilt := marginal_ae_tilt hp hb (u := logRatio p) (fun x _ => rfl)
    (marginal_mass hd hk hp hb hf)
  have htilt' {s : ℝ} (h0 : 0 < s) (h1 : s < 1) :
      marginal (restrictBase s p) =ᵐ[volume] tiltDensity (logRatio (scaleBase s p)) := by
    obtain ⟨-, hP, hPb, hPn, hlog, -⟩ := hreg h0 h1
    exact marginal_ae_tilt hP hPb hlog (marginal_mass hd hk hP hPb hPn)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- the loss
    rw [loss_eq hd hk hp hb hf, integral_baseLaw htilt hum]
    have h1 : Tendsto (fun s => residualCov (restrictBase s p)) (𝓝[<] 1) (𝓝 (residualCov p)) := by
      rw [hR]
      have hinv := inv_tendsto (hsub Sum.inl Sum.inl) (by rw [← hA]; exact hApd)
      have ht : Tendsto (fun s => ((jointCov (restrictBase s p)).submatrix Sum.inl Sum.inr).transpose)
          (𝓝[<] 1) (𝓝 ((jointCov p).submatrix Sum.inl Sum.inr).transpose) :=
        tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
          tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hJ (Sum.inl j)) (Sum.inr i)
      refine ((hsub Sum.inr Sum.inr).sub
        (mul_tendsto (mul_tendsto ht hinv) (hsub Sum.inl Sum.inr))).congr' ?_
      filter_upwards [hIoo] with s hs
      obtain ⟨-, hP, hPb, hPn, -, -⟩ := hreg hs.1 hs.2
      exact (residualCov_blocks hd hk hP hPb hPn).2.symm
    refine ((logdet_tendsto h1 hRpd).sub
      ((weighted_tendsto hd hk hp hb hf hψc hMψ).div hE1 hZ.ne')).congr' ?_
    filter_upwards [hIoo] with s hs
    obtain ⟨hr, hP, hPb, hPn, hlog, hfib⟩ := hreg hs.1 hs.2
    have hprof := scaleBase_profile hd hk hp hb hf hs.1 hs.2
    have he : (∫ x, Real.exp (logRatio (scaleBase s p) x) *
          Real.log (cov (fiber (restrictBase s p) x)).det ∂cubeProb d) =
        ∫ x, Real.exp (logRatio (scaleBase s p) x) * Real.log (cov (fiber p (s • x))).det
          ∂cubeProb d :=
      integral_congr_ae ((ae_mem_openCube d).mono fun x hx => by simp only [hfib x hx]; rfl)
    rw [loss_eq hd hk hP hPb hPn, integral_baseLaw (htilt' hs.1 hs.2)
      (integrable_cube hprof.continuousOn_cube).aemeasurable, he]
    rfl
  · refine (scaleDelta_tendsto hd hk hp hb hf).congr' ?_
    filter_upwards [hIoo] with s hs
    obtain ⟨-, -, -, -, hlog, -⟩ := hreg hs.1 hs.2
    have he : (∫ x, score x * logRatio (scaleBase s p) x ∂cubeProb d) =
        ∫ x, score x * logRatio (restrictBase s p) x ∂cubeProb d :=
      integral_congr_ae ((ae_mem_openCube d).mono fun x hx => by
        simp only [hlog x hx]; rfl)
    rw [deltaOf, he, Delta]
  · -- the gap of the base law
    have hent {q : Vec d → ℝ} {u : Vec d → ℝ} (h : q =ᵐ[volume] tiltDensity u) :
        entropy q = entropy (tiltDensity u) :=
      congrArg Neg.neg (integral_congr_ae (h.mono fun x hx => by simp only [hx]))
    have hu2 : Integrable (fun x => Real.exp (logRatio p x) * logRatio p x) (cubeProb d) := by
      refine Integrable.of_bound (hum.exp.mul hum).aestronglyMeasurable (Real.exp U * U)
        ((ae_mem_openCube d).mono fun x hx => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul (Real.exp_le_exp.mpr ((le_abs_self _).trans (hU x hx))) (hU x hx)
        (abs_nonneg _) (Real.exp_pos _).le
    have hE2 : Tendsto (fun s : ℝ => (∫ x, Real.exp (logRatio (scaleBase s p) x) *
        logRatio p (s • x) ∂cubeProb d) - (∫ y, logRatio p (s • y) ∂cubeProb d) *
          ∫ x, Real.exp (logRatio (scaleBase s p) x) ∂cubeProb d) (𝓝[<] 1)
        (𝓝 (∫ x, Real.exp (logRatio p x) * logRatio p x ∂cubeProb d)) := by
      have := (weighted_tendsto hd hk hp hb hf hcont hU).sub
        ((scaleMean_tendsto hd hk hp hb hf).mul hE1)
      rwa [zero_mul, sub_zero] at this
    have hcov : Tendsto (fun s => cov (marginal (restrictBase s p))) (𝓝[<] 1)
        (𝓝 (cov (marginal p))) := by
      rw [hA]
      refine (hsub Sum.inl Sum.inl).congr' ?_
      filter_upwards [hIoo] with s hs
      obtain ⟨-, hP, hPb, hPn, -, -⟩ := hreg hs.1 hs.2
      exact (residualCov_blocks hd hk hP hPb hPn).1.symm
    have hlim := (((((hE1.log hZ.ne').const_add (Real.log (2 ^ d))).sub
      (hE2.div hE1 hZ.ne')).const_mul 2).sub_const (d * Real.log 12)).sub (logdet_tendsto hcov hApd)
    rw [gap, hent htilt, entropy_tilt hu1 hu2]
    refine hlim.congr' ?_
    filter_upwards [hIoo] with s hs
    have hprof := scaleBase_profile hd hk hp hb hf hs.1 hs.2
    have hc := hprof.continuousOn_cube
    have hc' : ContinuousOn (fun y => logRatio p (s • y)) (cube d) :=
      hcont.comp (by fun_prop) fun y hy => smul_mem_openCube hs.1 hs.2 hy
    have i1 : Integrable (fun x => Real.exp (logRatio (scaleBase s p) x)) (cubeProb d) :=
      integrable_cube hc.rexp
    have i2 : Integrable (fun x => Real.exp (logRatio (scaleBase s p) x) *
        logRatio (scaleBase s p) x) (cubeProb d) := integrable_cube (hc.rexp.mul hc)
    have i3 : Integrable (fun x => Real.exp (logRatio (scaleBase s p) x) * logRatio p (s • x))
        (cubeProb d) := integrable_cube (hc.rexp.mul hc')
    have he : (∫ x, Real.exp (logRatio (scaleBase s p) x) * logRatio (scaleBase s p) x ∂cubeProb d) =
        (∫ x, Real.exp (logRatio (scaleBase s p) x) * logRatio p (s • x) ∂cubeProb d) -
          (∫ y, logRatio p (s • y) ∂cubeProb d) *
            ∫ x, Real.exp (logRatio (scaleBase s p) x) ∂cubeProb d := by
      rw [← integral_const_mul, ← integral_sub i3 (i1.const_mul _)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have := scaleBase_eq hd hk hp hb hf hs.1 hs.2 x
      simp only
      nth_rw 2 [this]
      ring
    rw [gap, hent (htilt' hs.1 hs.2), entropy_tilt i1 i2, he]
    rfl
  · refine ⟨fun s => (∫ y, logRatio p (s • y) ∂cubeProb d) + (nearness p).toReal, ?_, ?_⟩
    · have := (scaleMean_tendsto hd hk hp hb hf).add_const (nearness p).toReal
      rwa [zero_add] at this
    · intro s h0 h1
      have := scaleBase_profile hd hk hp hb hf h0 h1
      exact ⟨this.nonneg, this.lower⟩

end Law

/-- All quantities of the theorem converge as the smaller cubes exhaust the cube. The lower
bound of `u` is taken on the whole larger cube. -/
theorem restrictBase_tendsto {p : Vec d × Vec k → ℝ} (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hp : EvenLogConcaveDensity p) (hb : CubeBase p) (hf : nearness p ≠ ⊤) :
    Tendsto (fun s => loss (restrictBase s p)) (𝓝[<] 1) (𝓝 (loss p)) ∧
      Tendsto (fun s => Delta (restrictBase s p)) (𝓝[<] 1) (𝓝 (Delta p)) ∧
      Tendsto (fun s => gap (marginal (restrictBase s p))) (𝓝[<] 1) (𝓝 (gap (marginal p))) ∧
      ∃ e : ℝ → ℝ, Tendsto e (𝓝[<] 1) (𝓝 (nearness p).toReal) ∧ ∀ s, 0 < s → s < 1 →
        0 ≤ e s ∧ ∀ x ∈ box d s⁻¹, -e s ≤ logRatio (fun z : Vec d × Vec k => p (s • z.1, z.2)) x :=
  restrictBase_tendsto_aux hd hk hp hb hf

end CubeMarginal
