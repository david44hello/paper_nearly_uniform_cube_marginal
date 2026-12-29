/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
-- Adapted from https://github.com/kajitetsuya/lean-empirical-process/blob/4e877e526d31a52bf60042dcdfa171d808966210/EmpiricalProcess/Literature/DelBarrioLoubesBrenierConverse.lean
-- Apache-2.0, see NOTICE. Selected declarations and module form.
module

public import CubeMarginal.External.Duality.DelBarrioLoubesBrenier

/-!
# Kantorovich potentials from a subdifferential

Selected theorem `exists_isQuadDualFeasible_of_ae_mem_subdiffOn` and conjugate helpers from
`EmpiricalProcess.Literature.DelBarrioLoubesBrenierConverse`.
-/

@[expose] public section

namespace EmpiricalProcess.DelBarrioLoubes

open Filter Set Topology Metric _root_.MeasureTheory
open scoped ENNReal NNReal RealInnerProductSpace

section Conjugate

/-- The supremum `sup_i f_i(x)` in `EReal` of a family of real functions. -/
private noncomputable def supE {X ι : Type*} (f : ι → X → ℝ) (x : X) : EReal :=
  ⨆ i, ((f i x : ℝ) : EReal)

private theorem le_supE {X ι : Type*} (f : ι → X → ℝ) (i : ι) (x : X) :
    ((f i x : ℝ) : EReal) ≤ supE f x :=
  le_iSup (fun i => ((f i x : ℝ) : EReal)) i

private theorem measurable_supE {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {ι : Type*} {f : ι → X → ℝ} (hf : ∀ i, Continuous (f i)) :
    Measurable (supE f) :=
  (lowerSemicontinuous_iSup fun i =>
    (continuous_coe_real_ereal.comp (hf i)).lowerSemicontinuous).measurable

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The conjugate `ψ*(y) = sup_{x ∈ D} (⟪x, y⟫ − ψ x)` of the function equal to `ψ` on `D`. -/
private noncomputable def conjE (D : Set E) (ψ : E → ℝ) : E → EReal :=
  supE (ι := D) fun x y => ⟪(x : E), y⟫ - ψ x

/-- The real conjugate potential (meaningful where `conjE D ψ` is finite). -/
private noncomputable def conjR (D : Set E) (ψ : E → ℝ) (y : E) : ℝ := (conjE D ψ y).toReal

/-- The biconjugate `sup_{y : ψ*(y) < ∞} (⟪x, y⟫ − ψ*(y))`. -/
private noncomputable def biconjE (D : Set E) (ψ : E → ℝ) : E → EReal :=
  supE (ι := {y : E // conjE D ψ y ≠ ⊤}) fun y x => ⟪x, (y : E)⟫ - conjR D ψ y

private noncomputable def biconjR (D : Set E) (ψ : E → ℝ) (x : E) : ℝ := (biconjE D ψ x).toReal

variable {D : Set E} {ψ : E → ℝ}

private theorem le_conjE {x : E} (hx : x ∈ D) (y : E) :
    ((⟪x, y⟫ - ψ x : ℝ) : EReal) ≤ conjE D ψ y :=
  le_supE (ι := D) (fun x y => ⟪(x : E), y⟫ - ψ x) ⟨x, hx⟩ y

private theorem le_biconjE {y : E} (hy : conjE D ψ y ≠ ⊤) (x : E) :
    ((⟪x, y⟫ - conjR D ψ y : ℝ) : EReal) ≤ biconjE D ψ x :=
  le_supE (ι := {y : E // conjE D ψ y ≠ ⊤}) (fun y x => ⟪x, (y : E)⟫ - conjR D ψ y) ⟨y, hy⟩ x

private theorem conjE_ne_bot (hD : D.Nonempty) (y : E) : conjE D ψ y ≠ ⊥ := by
  obtain ⟨x, hx⟩ := hD
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_conjE hx y)

private theorem coe_conjR (hD : D.Nonempty) {y : E} (hy : conjE D ψ y ≠ ⊤) :
    ((conjR D ψ y : ℝ) : EReal) = conjE D ψ y :=
  EReal.coe_toReal hy (conjE_ne_bot hD y)

private theorem le_conjR (hD : D.Nonempty) {x y : E} (hx : x ∈ D) (hy : conjE D ψ y ≠ ⊤) :
    ⟪x, y⟫ - ψ x ≤ conjR D ψ y := by
  have h := le_conjE (ψ := ψ) hx y
  rw [← coe_conjR hD hy, EReal.coe_le_coe_iff] at h
  exact h

private theorem conjE_eq_of_mem_subdiffOn {x s : E} (h : s ∈ subdiffOn D ψ x) :
    conjE D ψ s = ((⟪x, s⟫ - ψ x : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun z => ?_) (le_conjE h.1 s)
  rw [EReal.coe_le_coe_iff]
  have := h.2 z z.2
  rw [inner_sub_right, real_inner_comm (z : E) s, real_inner_comm x s] at this
  show ⟪(z : E), s⟫ - ψ z ≤ ⟪x, s⟫ - ψ x
  linarith

private theorem conjE_ne_top_of_mem_subdiffOn {x s : E} (h : s ∈ subdiffOn D ψ x) :
    conjE D ψ s ≠ ⊤ := by
  rw [conjE_eq_of_mem_subdiffOn h]; exact EReal.coe_ne_top _

private theorem conjR_eq_of_mem_subdiffOn {x s : E} (h : s ∈ subdiffOn D ψ x) :
    conjR D ψ s = ⟪x, s⟫ - ψ x := by
  rw [conjR, conjE_eq_of_mem_subdiffOn h, EReal.toReal_coe]

private theorem biconjE_ne_bot {x₀ s₀ : E} (h₀ : s₀ ∈ subdiffOn D ψ x₀) (x : E) :
    biconjE D ψ x ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (le_biconjE (conjE_ne_top_of_mem_subdiffOn h₀) x)

private theorem coe_biconjR {x₀ s₀ : E} (h₀ : s₀ ∈ subdiffOn D ψ x₀) {x : E}
    (hx : biconjE D ψ x ≠ ⊤) : ((biconjR D ψ x : ℝ) : EReal) = biconjE D ψ x :=
  EReal.coe_toReal hx (biconjE_ne_bot h₀ x)

private theorem biconjE_eq_of_mem_subdiffOn (hD : D.Nonempty) {x s : E}
    (h : s ∈ subdiffOn D ψ x) : biconjE D ψ x = ((ψ x : ℝ) : EReal) := by
  refine le_antisymm (iSup_le fun y => ?_) ?_
  · rw [EReal.coe_le_coe_iff]
    have := le_conjR hD h.1 y.2
    linarith
  · have := le_biconjE (conjE_ne_top_of_mem_subdiffOn h) x
    rw [conjR_eq_of_mem_subdiffOn h] at this
    convert this using 2
    ring

private theorem biconjR_eq_of_mem_subdiffOn (hD : D.Nonempty) {x s : E}
    (h : s ∈ subdiffOn D ψ x) : biconjR D ψ x = ψ x := by
  rw [biconjR, biconjE_eq_of_mem_subdiffOn hD h, EReal.toReal_coe]

/-- Fenchel–Young: `⟪x, y⟫ ≤ ψ**(x) + ψ*(y)` where both are finite. -/
private theorem inner_le_biconjR_add_conjR {x₀ s₀ : E} (h₀ : s₀ ∈ subdiffOn D ψ x₀) {x y : E}
    (hx : biconjE D ψ x ≠ ⊤) (hy : conjE D ψ y ≠ ⊤) :
    ⟪x, y⟫ ≤ biconjR D ψ x + conjR D ψ y := by
  have h := le_biconjE hy x
  rw [← coe_biconjR h₀ hx, EReal.coe_le_coe_iff] at h
  linarith

private theorem biconjR_ge {x₀ s₀ : E} (h₀ : s₀ ∈ subdiffOn D ψ x₀) {x : E}
    (hx : biconjE D ψ x ≠ ⊤) : ⟪x, s₀⟫ - conjR D ψ s₀ ≤ biconjR D ψ x := by
  have h := le_biconjE (conjE_ne_top_of_mem_subdiffOn h₀) x
  rw [← coe_biconjR h₀ hx, EReal.coe_le_coe_iff] at h
  exact h

private theorem conjR_ge {x₀ s₀ : E} (h₀ : s₀ ∈ subdiffOn D ψ x₀) {y : E}
    (hy : conjE D ψ y ≠ ⊤) : ⟪x₀, y⟫ - ψ x₀ ≤ conjR D ψ y :=
  le_conjR ⟨x₀, h₀.1⟩ h₀.1 hy

variable [MeasurableSpace E] [OpensMeasurableSpace E]

private theorem measurable_conjE : Measurable (conjE D ψ) :=
  measurable_supE fun _ => (continuous_const.inner continuous_id).sub continuous_const

private theorem measurable_biconjE : Measurable (biconjE D ψ) :=
  measurable_supE fun _ => (continuous_id.inner continuous_const).sub continuous_const

end Conjugate

section Duality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [SecondCountableTopology E]
variable {P Q : Measure E} {π : Measure (E × E)}

omit [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
private theorem memLp_fst_of_isCoupling (hπ : IsCoupling π P Q) (hP2 : MemLp id 2 P) :
    MemLp (fun z : E × E => z.1) 2 π := by
  have h : MemLp id 2 (π.map Prod.fst) := by rw [hπ.map_fst]; exact hP2
  exact (memLp_map_measure_iff h.aestronglyMeasurable measurable_fst.aemeasurable).1 h

omit [InnerProductSpace ℝ E] [BorelSpace E] [SecondCountableTopology E] in
private theorem memLp_snd_of_isCoupling (hπ : IsCoupling π P Q) (hQ2 : MemLp id 2 Q) :
    MemLp (fun z : E × E => z.2) 2 π := by
  have h : MemLp id 2 (π.map Prod.snd) := by rw [hπ.map_snd]; exact hQ2
  exact (memLp_map_measure_iff h.aestronglyMeasurable measurable_snd.aemeasurable).1 h

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem integrable_sq_norm_of_memLp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → E} (h : MemLp f 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).1 h

/-- Under a coupling of two laws with finite second moments, `⟪x, y⟫` is integrable. -/
private theorem integrable_inner_of_isCoupling (hπ : IsCoupling π P Q) (hP2 : MemLp id 2 P)
    (hQ2 : MemLp id 2 Q) : Integrable (fun z : E × E => ⟪z.1, z.2⟫) π := by
  have h1 := integrable_sq_norm_of_memLp (memLp_fst_of_isCoupling hπ hP2)
  have h2 := integrable_sq_norm_of_memLp (memLp_snd_of_isCoupling hπ hQ2)
  refine (h1.add h2).mono' (continuous_fst.inner continuous_snd).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  show ‖⟪z.1, z.2⟫‖ ≤ ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2
  rw [Real.norm_eq_abs]
  have h3 := abs_real_inner_le_norm z.1 z.2
  nlinarith [sq_nonneg (‖z.1‖ - ‖z.2‖), norm_nonneg z.1, norm_nonneg z.2]

private lemma integrable_of_lower_bounds_and_sum {A : Type*} [MeasurableSpace A]
    {μ : Measure A} {a b f u v : A → ℝ} (ha : AEStronglyMeasurable a μ)
    (hu : Integrable u μ) (hv : Integrable v μ) (hf : Integrable f μ)
    (h : ∀ᵐ z ∂μ, u z ≤ a z ∧ v z ≤ b z ∧ a z + b z = f z) :
    Integrable a μ ∧ Integrable b μ := by
  have hai : Integrable a μ := by
    refine (hu.abs.add (hf.sub hv).abs).mono' ha ?_
    filter_upwards [h] with z hz
    change ‖a z‖ ≤ |u z| + |f z - v z|
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [neg_abs_le (u z), le_abs_self (f z - v z),
      abs_nonneg (u z), abs_nonneg (f z - v z), hz.1, hz.2.1, hz.2.2]
  refine ⟨hai, (hf.sub hai).congr ?_⟩
  filter_upwards [h] with z hz
  change f z - a z = b z
  linarith only [hz.2.2]

private lemma integrable_dual_on_coupling [IsProbabilityMeasure P]
    (hπ : IsCoupling π P Q) (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q)
    {a b : E → ℝ} (ham : Measurable a) (z₀ : E × E) (r : ℝ)
    (hae : ∀ᵐ z ∂π, ⟪z.1, z₀.2⟫ - b z₀.2 ≤ a z.1 ∧
      ⟪z₀.1, z.2⟫ - r ≤ b z.2 ∧ a z.1 + b z.2 = ⟪z.1, z.2⟫) :
    Integrable (fun z : E × E => a z.1) π ∧ Integrable (fun z : E × E => b z.2) π := by
  have := hπ.isProbabilityMeasure_of_fst
  have h1 : Integrable (fun z : E × E => z.1) π :=
    (memLp_fst_of_isCoupling hπ hP2).integrable one_le_two
  have h2 : Integrable (fun z : E × E => z.2) π :=
    (memLp_snd_of_isCoupling hπ hQ2).integrable one_le_two
  have h12 := integrable_inner_of_isCoupling hπ hP2 hQ2
  have hu : Integrable (fun z : E × E => ⟪z.1, z₀.2⟫) π := h1.inner_const z₀.2
  have hv : Integrable (fun z : E × E => ⟪z₀.1, z.2⟫) π := h2.const_inner z₀.1
  exact integrable_of_lower_bounds_and_sum (μ := π) (f := fun z => ⟪z.1, z.2⟫)
    (a := fun z : E × E => a z.1) (b := fun z : E × E => b z.2)
    (u := fun z => ⟪z.1, z₀.2⟫ - b z₀.2) (v := fun z => ⟪z₀.1, z.2⟫ - r)
    (ham.comp measurable_fst).aestronglyMeasurable
    (hu.sub (integrable_const (b z₀.2))) (hv.sub (integrable_const r)) h12
    hae

/-- **Kantorovich potentials from a subdifferential.** Let `π` be a coupling of probability
measures `P` and `Q` with finite second moments, concentrated on the graph
`{(x, y) | y ∈ ∂ψ(x)}` of the subdifferential of the function equal to `ψ` on `D` and `+∞` off
`D` (no convexity is assumed). Then there is a dual-feasible pair `(φ₀, ψ₀)` (`φ₀ ∈ L¹(P)`,
`ψ₀ ∈ L¹(Q)`, `⟪x, y⟫ ≤ φ₀ x + ψ₀ y` on a product of sets of full measure) with
`φ₀ x + ψ₀ y = ⟪x, y⟫` for `π`-almost every `(x, y)`. -/
theorem exists_isQuadDualFeasible_of_ae_mem_subdiffOn [IsProbabilityMeasure P]
    (hπ : IsCoupling π P Q) (hP2 : MemLp id 2 P) (hQ2 : MemLp id 2 Q) {D : Set E}
    {ψ : E → ℝ} (hsub : ∀ᵐ z ∂π, z.2 ∈ subdiffOn D ψ z.1) :
    ∃ φ₀ ψ₀ : E → ℝ, IsQuadDualFeasible P Q φ₀ ψ₀ ∧
      ∀ᵐ z ∂π, φ₀ z.1 + ψ₀ z.2 = ⟪z.1, z.2⟫ := by
  have := hπ.isProbabilityMeasure_of_fst
  obtain ⟨z₀, hz₀⟩ : ∃ z : E × E, z.2 ∈ subdiffOn D ψ z.1 := by
    have : (ae π).NeBot := ae_neBot.2 (IsProbabilityMeasure.ne_zero π)
    exact hsub.exists
  have hD : D.Nonempty := ⟨_, hz₀.1⟩
  set a := biconjR D ψ with ha_def
  set b := conjR D ψ with hb_def
  set SP : Set E := {x | biconjE D ψ x ≠ ⊤} with hSP
  set SQ : Set E := {y | conjE D ψ y ≠ ⊤} with hSQ
  have hSPm : MeasurableSet SP :=
    ((measurableSet_singleton ⊤).preimage measurable_biconjE).compl
  have hSQm : MeasurableSet SQ :=
    ((measurableSet_singleton ⊤).preimage measurable_conjE).compl
  have hae : ∀ᵐ z ∂π, z.1 ∈ SP ∧ z.2 ∈ SQ ∧ a z.1 + b z.2 = ⟪z.1, z.2⟫ := by
    filter_upwards [hsub] with z hz
    refine ⟨?_, conjE_ne_top_of_mem_subdiffOn hz, ?_⟩
    · show biconjE D ψ z.1 ≠ ⊤
      rw [biconjE_eq_of_mem_subdiffOn hD hz]; exact EReal.coe_ne_top _
    · rw [ha_def, hb_def, biconjR_eq_of_mem_subdiffOn hD hz, conjR_eq_of_mem_subdiffOn hz]
      ring
  have hPSP : P SPᶜ = 0 := by
    rw [← hπ.map_fst, Measure.map_apply measurable_fst hSPm.compl]
    exact ae_iff.1 (hae.mono fun z hz => hz.1)
  have hQSQ : Q SQᶜ = 0 := by
    rw [← hπ.map_snd, Measure.map_apply measurable_snd hSQm.compl]
    exact ae_iff.1 (hae.mono fun z hz => hz.2.1)
  have ham : Measurable a := measurable_biconjE.ereal_toReal
  have hbm : Measurable b := measurable_conjE.ereal_toReal
  obtain ⟨hai, hbi⟩ := integrable_dual_on_coupling hπ hP2 hQ2 (b := b) ham z₀ (ψ z₀.1)
    (hae.mono fun z hz => ⟨biconjR_ge hz₀ hz.1, conjR_ge hz₀ hz.2.1, hz.2.2⟩)
  refine ⟨a, b, ⟨?_, ?_, SP, SQ, hPSP, hQSQ, fun x hx y hy => ?_⟩,
    hae.mono fun z hz => hz.2.2⟩
  · rw [← hπ.map_fst]
    exact (integrable_map_measure ham.aestronglyMeasurable measurable_fst.aemeasurable).2 hai
  · rw [← hπ.map_snd]
    exact (integrable_map_measure hbm.aestronglyMeasurable measurable_snd.aemeasurable).2 hbi
  · exact inner_le_biconjR_add_conjR hz₀ hx hy

end Duality

end EmpiricalProcess.DelBarrioLoubes
