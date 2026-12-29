-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.ChordSmoothDefs
public import CubeMarginal.External.Duality.DelBarrioLoubesHilbertDuality

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CubeMarginal

variable {k : ℕ}

/-- An optimal coupling for the quadratic cost, with a pair of dual potentials. -/
structure OptimalPlan (π : Measure (Vec k × Vec k)) (μ ν : Measure (Vec k))
    (φ ψ : Vec k → ℝ) : Prop where
  coupling : Coupling π μ ν
  cost : Integrable (fun z => sqNorm (z.1 - z.2)) π
  left : Integrable φ μ
  right : Integrable ψ ν
  le : ∃ A B : Set (Vec k), μ Aᶜ = 0 ∧ ν Bᶜ = 0 ∧ ∀ x ∈ A, ∀ y ∈ B, ∑ i, x i * y i ≤ φ x + ψ y
  eq : ∀ᵐ z ∂π, ∑ i, z.1 i * z.2 i = φ z.1 + ψ z.2

private theorem sqNorm_sub_eq (x y : Vec k) :
    sqNorm (x - y) = sqNorm x + sqNorm y - 2 * ∑ i, x i * y i := by
  simp only [sqNorm, Pi.sub_apply]
  have h : ∀ i : Fin k, (x i - y i) ^ 2 = x i ^ 2 + y i ^ 2 - 2 * (x i * y i) := fun i => by ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]

private theorem abs_dot_le_sqNorm_add (x y : Vec k) :
    |∑ i, x i * y i| ≤ sqNorm x + sqNorm y := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp only [sqNorm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  nlinarith [sq_nonneg (|x i| - |y i|), sq_abs (x i), sq_abs (y i), abs_nonneg (x i),
    abs_nonneg (y i)]

private theorem Coupling.integral_fst {γ : Measure (Vec k × Vec k)} {μ ν : Measure (Vec k)}
    (hγ : Coupling γ μ ν) {f : Vec k → ℝ} (hf : Integrable f μ) :
    Integrable (fun z => f z.1) γ ∧ (∫ z, f z.1 ∂γ) = ∫ x, f x ∂μ := by
  rw [← hγ.fst] at hf ⊢
  exact ⟨(integrable_map_measure hf.aestronglyMeasurable measurable_fst.aemeasurable).1 hf,
    (integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable).symm⟩

private theorem Coupling.integral_snd {γ : Measure (Vec k × Vec k)} {μ ν : Measure (Vec k)}
    (hγ : Coupling γ μ ν) {f : Vec k → ℝ} (hf : Integrable f ν) :
    Integrable (fun z => f z.2) γ ∧ (∫ z, f z.2 ∂γ) = ∫ y, f y ∂ν := by
  rw [← hγ.snd] at hf ⊢
  exact ⟨(integrable_map_measure hf.aestronglyMeasurable measurable_snd.aemeasurable).1 hf,
    (integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable).symm⟩

private theorem Coupling.ae_mem_fst {γ : Measure (Vec k × Vec k)} {μ ν : Measure (Vec k)}
    (hγ : Coupling γ μ ν) {A : Set (Vec k)} (hA : μ Aᶜ = 0) :
    ∀ᵐ z ∂γ, z.1 ∈ A := by
  let N := toMeasurable μ Aᶜ
  have hNm : MeasurableSet N := measurableSet_toMeasurable μ Aᶜ
  have hN0 : γ (Prod.fst ⁻¹' N) = 0 := by
    rw [← Measure.map_apply measurable_fst hNm, hγ.fst, measure_toMeasurable]
    exact hA
  rw [ae_iff]
  refine measure_mono_null (fun z hz => ?_) hN0
  exact subset_toMeasurable μ Aᶜ hz

private theorem Coupling.ae_mem_snd {γ : Measure (Vec k × Vec k)} {μ ν : Measure (Vec k)}
    (hγ : Coupling γ μ ν) {B : Set (Vec k)} (hB : ν Bᶜ = 0) :
    ∀ᵐ z ∂γ, z.2 ∈ B := by
  let N := toMeasurable ν Bᶜ
  have hNm : MeasurableSet N := measurableSet_toMeasurable ν Bᶜ
  have hN0 : γ (Prod.snd ⁻¹' N) = 0 := by
    rw [← Measure.map_apply measurable_snd hNm, hγ.snd, measure_toMeasurable]
    exact hB
  rw [ae_iff]
  refine measure_mono_null (fun z hz => ?_) hN0
  exact subset_toMeasurable ν Bᶜ hz

private theorem Coupling.integrable_dot {γ : Measure (Vec k × Vec k)} {μ ν : Measure (Vec k)}
    (hγ : Coupling γ μ ν) (hμ : Integrable sqNorm μ) (hν : Integrable sqNorm ν) :
    Integrable (fun z : Vec k × Vec k => ∑ i, z.1 i * z.2 i) γ := by
  have h1 := (hγ.integral_fst hμ).1
  have h2 := (hγ.integral_snd hν).1
  have hcont : Continuous (fun z : Vec k × Vec k => ∑ i, z.1 i * z.2 i) := by fun_prop
  refine (h1.add h2).mono' hcont.aestronglyMeasurable
    ( Filter.Eventually.of_forall fun z => ?_ )
  rw [Real.norm_eq_abs]
  exact abs_dot_le_sqNorm_add z.1 z.2

private theorem Coupling.integrable_sqNorm_sub {γ : Measure (Vec k × Vec k)}
    {μ ν : Measure (Vec k)} (hγ : Coupling γ μ ν)
    (hμ : Integrable sqNorm μ) (hν : Integrable sqNorm ν) :
    Integrable (fun z : Vec k × Vec k => sqNorm (z.1 - z.2)) γ := by
  have h1 := (hγ.integral_fst hμ).1
  have h2 := (hγ.integral_snd hν).1
  have h3 := hγ.integrable_dot hμ hν
  have heq : (fun z : Vec k × Vec k => sqNorm (z.1 - z.2)) =
      fun z => sqNorm z.1 + sqNorm z.2 - 2 * ∑ i, z.1 i * z.2 i :=
    funext fun z => sqNorm_sub_eq z.1 z.2
  rw [heq]
  exact (h1.add h2).sub (h3.const_mul 2)

private theorem Coupling.integral_sqNorm_sub {γ : Measure (Vec k × Vec k)}
    {μ ν : Measure (Vec k)} (hγ : Coupling γ μ ν)
    (hμ : Integrable sqNorm μ) (hν : Integrable sqNorm ν) :
    (∫ z, sqNorm (z.1 - z.2) ∂γ) =
      (∫ x, sqNorm x ∂μ) + (∫ y, sqNorm y ∂ν) - 2 * ∫ z, (∑ i, z.1 i * z.2 i) ∂γ := by
  obtain ⟨h1, e1⟩ := hγ.integral_fst hμ
  obtain ⟨h2, e2⟩ := hγ.integral_snd hν
  have h3 := hγ.integrable_dot hμ hν
  have heq : (fun z : Vec k × Vec k => sqNorm (z.1 - z.2)) =
      fun z => (sqNorm z.1 + sqNorm z.2) - 2 * ∑ i, z.1 i * z.2 i :=
    funext fun z => sqNorm_sub_eq z.1 z.2
  have h12 : Integrable (fun z : Vec k × Vec k => sqNorm z.1 + sqNorm z.2) γ := h1.add h2
  have h3' : Integrable (fun z : Vec k × Vec k => 2 * ∑ i, z.1 i * z.2 i) γ := h3.const_mul 2
  rw [heq, integral_sub h12 h3', integral_add h1 h2, integral_const_mul, e1, e2]

/-- Kantorovich duality with attainment for the quadratic cost (Villani, Theorem 5.10). -/
theorem exists_optimalPlan {μ ν : Measure (Vec k)} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμ : Integrable sqNorm μ) (hν : Integrable sqNorm ν) :
    ∃ (π : Measure (Vec k × Vec k)) (φ ψ : Vec k → ℝ), OptimalPlan π μ ν φ ψ := by
  let E := EuclideanSpace ℝ (Fin k)
  let eLp : Vec k ≃ᵐ E := MeasurableEquiv.toLp 2 (Vec k)
  have hnorm : ∀ x : Vec k, ‖eLp x‖ ^ 2 = sqNorm x := fun x => by
    rw [EuclideanSpace.real_norm_sq_eq]
    rfl
  have hinner : ∀ x y : Vec k, inner ℝ (eLp x) (eLp y) = ∑ i, x i * y i := fun x y => by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change y i * x i = x i * y i
    ring
  let P : Measure E := μ.map eLp
  let Q : Measure E := ν.map eLp
  have hPprob : IsProbabilityMeasure P :=
    ⟨by rw [Measure.map_apply eLp.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hQprob : IsProbabilityMeasure Q :=
    ⟨by rw [Measure.map_apply eLp.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hcomp_norm : ((fun x : E => ‖id x‖ ^ 2) ∘ (eLp : Vec k → E)) = sqNorm := funext hnorm
  have hP2 : MemLp id 2 P := by
    refine (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 ?_
    rw [eLp.measurableEmbedding.integrable_map_iff, hcomp_norm]
    exact hμ
  have hQ2 : MemLp id 2 Q := by
    refine (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).2 ?_
    rw [eLp.measurableEmbedding.integrable_map_iff, hcomp_norm]
    exact hν
  obtain ⟨πE, φE, ψE, hπE, hinnerE, hfE, hvalE⟩ :=
    EmpiricalProcess.DelBarrioLoubes.quadKantorovichDuality_of_memLp_of_completeSpace hP2 hQ2
  obtain ⟨SP, SQ, hPSP, hQSQ, hleE⟩ := hfE.le_add
  let SP' : Set E := (toMeasurable P SPᶜ)ᶜ
  let SQ' : Set E := (toMeasurable Q SQᶜ)ᶜ
  have hSP'm : MeasurableSet SP' := (measurableSet_toMeasurable P SPᶜ).compl
  have hSQ'm : MeasurableSet SQ' := (measurableSet_toMeasurable Q SQᶜ).compl
  have hSP'sub : SP' ⊆ SP := compl_subset_comm.2 (subset_toMeasurable P SPᶜ)
  have hSQ'sub : SQ' ⊆ SQ := compl_subset_comm.2 (subset_toMeasurable Q SQᶜ)
  have hPSP' : P SP'ᶜ = 0 := by
    rw [compl_compl, measure_toMeasurable]
    exact hPSP
  have hQSQ' : Q SQ'ᶜ = 0 := by
    rw [compl_compl, measure_toMeasurable]
    exact hQSQ
  let eProd : Vec k × Vec k ≃ᵐ E × E := eLp.prodCongr eLp
  let π : Measure (Vec k × Vec k) := πE.map eProd.symm
  let φ : Vec k → ℝ := φE ∘ eLp
  let ψ : Vec k → ℝ := ψE ∘ eLp
  have hfst_comp : Prod.fst ∘ (eProd.symm : E × E → Vec k × Vec k) = eLp.symm ∘ Prod.fst := by
    ext z; rfl
  have hsnd_comp : Prod.snd ∘ (eProd.symm : E × E → Vec k × Vec k) = eLp.symm ∘ Prod.snd := by
    ext z; rfl
  have hcoup : Coupling π μ ν := by
    refine ⟨?_, ?_⟩
    · rw [Measure.map_map measurable_fst eProd.symm.measurable, hfst_comp,
        ← Measure.map_map eLp.symm.measurable measurable_fst, hπE.map_fst]
      dsimp only [P]
      rw [Measure.map_map eLp.symm.measurable eLp.measurable, eLp.symm_comp_self, Measure.map_id]
    · rw [Measure.map_map measurable_snd eProd.symm.measurable, hsnd_comp,
        ← Measure.map_map eLp.symm.measurable measurable_snd, hπE.map_snd]
      dsimp only [Q]
      rw [Measure.map_map eLp.symm.measurable eLp.measurable, eLp.symm_comp_self, Measure.map_id]
  have hφ : Integrable φ μ := eLp.measurableEmbedding.integrable_map_iff.1 hfE.integrable_left
  have hψ : Integrable ψ ν := eLp.measurableEmbedding.integrable_map_iff.1 hfE.integrable_right
  let A : Set (Vec k) := eLp ⁻¹' SP'
  let B : Set (Vec k) := eLp ⁻¹' SQ'
  have hμA : μ Aᶜ = 0 := by
    have : Aᶜ = eLp ⁻¹' SP'ᶜ := rfl
    rw [this, ← Measure.map_apply eLp.measurable hSP'm.compl]
    exact hPSP'
  have hνB : ν Bᶜ = 0 := by
    have : Bᶜ = eLp ⁻¹' SQ'ᶜ := rfl
    rw [this, ← Measure.map_apply eLp.measurable hSQ'm.compl]
    exact hQSQ'
  have hleAB : ∀ x ∈ A, ∀ y ∈ B, ∑ i, x i * y i ≤ φ x + ψ y := by
    intro x hx y hy
    rw [← hinner x y]
    exact hleE (eLp x) (hSP'sub hx) (eLp y) (hSQ'sub hy)
  have hae_le : ∀ᵐ z ∂π, ∑ i, z.1 i * z.2 i ≤ φ z.1 + ψ z.2 := by
    filter_upwards [hcoup.ae_mem_fst hμA, hcoup.ae_mem_snd hνB] with z hz1 hz2
    exact hleAB z.1 hz1 z.2 hz2
  have hdiff_int :
      Integrable (fun z : Vec k × Vec k => (φ z.1 + ψ z.2) - ∑ i, z.1 i * z.2 i) π :=
    ((hcoup.integral_fst hφ).1.add (hcoup.integral_snd hψ).1).sub (hcoup.integrable_dot hμ hν)
  have hdiff_nn :
      0 ≤ᵐ[π] fun z : Vec k × Vec k => (φ z.1 + ψ z.2) - ∑ i, z.1 i * z.2 i :=
    hae_le.mono fun z hz => sub_nonneg.2 hz
  have hint_dot_eq : (∫ z, (∑ i, z.1 i * z.2 i) ∂π) = ∫ w, inner ℝ w.1 w.2 ∂πE := by
    have hcomp :
        (fun w : E × E => ∑ i, ((eProd.symm w).1 i) * ((eProd.symm w).2 i)) =
          fun w : E × E => inner ℝ w.1 w.2 := by
      ext w
      have hw : eLp (eLp.symm w.1) = w.1 ∧ eLp (eLp.symm w.2) = w.2 :=
        ⟨eLp.apply_symm_apply w.1, eLp.apply_symm_apply w.2⟩
      have := hinner (eLp.symm w.1) (eLp.symm w.2)
      rw [hw.1, hw.2] at this
      exact this.symm
    rw [integral_map eProd.symm.measurable.aemeasurable
      (by fun_prop : Continuous fun z : Vec k × Vec k => ∑ i, z.1 i * z.2 i).aestronglyMeasurable]
    exact integral_congr_ae (Filter.Eventually.of_forall (congrFun hcomp))
  have hint_φ_eq : (∫ x, φ x ∂μ) = ∫ x, φE x ∂P := by
    dsimp only [P, φ]
    rw [integral_map eLp.measurable.aemeasurable hfE.integrable_left.aestronglyMeasurable]
    rfl
  have hint_ψ_eq : (∫ y, ψ y ∂ν) = ∫ y, ψE y ∂Q := by
    dsimp only [Q, ψ]
    rw [integral_map eLp.measurable.aemeasurable hfE.integrable_right.aestronglyMeasurable]
    rfl
  have hdiff_zero :
      (∫ z, ((φ z.1 + ψ z.2) - ∑ i, z.1 i * z.2 i) ∂π) = 0 := by
    obtain ⟨hφ1, eφ1⟩ := hcoup.integral_fst hφ
    obtain ⟨hψ2, eψ2⟩ := hcoup.integral_snd hψ
    have hφψ : Integrable (fun z : Vec k × Vec k => φ z.1 + ψ z.2) π := hφ1.add hψ2
    rw [integral_sub hφψ (hcoup.integrable_dot hμ hν), integral_add hφ1 hψ2,
      eφ1, eψ2, hint_φ_eq, hint_ψ_eq, hint_dot_eq]
    exact sub_eq_zero.2 hvalE
  have hae_eq0 := (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).1 hdiff_zero
  have hae_eq : ∀ᵐ z ∂π, ∑ i, z.1 i * z.2 i = φ z.1 + ψ z.2 :=
    hae_eq0.mono fun z hz => (sub_eq_zero.1 hz).symm
  exact ⟨π, φ, ψ, hcoup, hcoup.integrable_sqNorm_sub hμ hν, hφ, hψ,
    ⟨A, B, hμA, hνB, hleAB⟩, hae_eq⟩

theorem OptimalPlan.optimal {π π' : Measure (Vec k × Vec k)} {μ ν : Measure (Vec k)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {φ ψ : Vec k → ℝ}
    (hμ : Integrable sqNorm μ) (hν : Integrable sqNorm ν) (h : OptimalPlan π μ ν φ ψ)
    (h' : Coupling π' μ ν) :
    (∫ z, sqNorm (z.1 - z.2) ∂π) ≤ ∫ z, sqNorm (z.1 - z.2) ∂π' := by
  obtain ⟨A, B, hA, hB, hle⟩ := h.le
  obtain ⟨hφ_π, eφ_π⟩ := h.coupling.integral_fst h.left
  obtain ⟨hψ_π, eψ_π⟩ := h.coupling.integral_snd h.right
  obtain ⟨hφ_π', eφ_π'⟩ := h'.integral_fst h.left
  obtain ⟨hψ_π', eψ_π'⟩ := h'.integral_snd h.right
  have hae_le' : ∀ᵐ z ∂π', ∑ i, z.1 i * z.2 i ≤ φ z.1 + ψ z.2 := by
    filter_upwards [h'.ae_mem_fst hA, h'.ae_mem_snd hB] with z hz1 hz2
    exact hle z.1 hz1 z.2 hz2
  have hdot_le : (∫ z, (∑ i, z.1 i * z.2 i) ∂π') ≤ ∫ z, (∑ i, z.1 i * z.2 i) ∂π := by
    calc (∫ z, (∑ i, z.1 i * z.2 i) ∂π')
        ≤ ∫ z, (φ z.1 + ψ z.2) ∂π' :=
          integral_mono_ae (h'.integrable_dot hμ hν) (hφ_π'.add hψ_π') hae_le'
      _ = (∫ x, φ x ∂μ) + ∫ y, ψ y ∂ν := by
          rw [integral_add hφ_π' hψ_π', eφ_π', eψ_π']
      _ = ∫ z, (φ z.1 + ψ z.2) ∂π := by
          rw [integral_add hφ_π hψ_π, eφ_π, eψ_π]
      _ = ∫ z, (∑ i, z.1 i * z.2 i) ∂π :=
          (integral_congr_ae h.eq).symm
  rw [h.coupling.integral_sqNorm_sub hμ hν, h'.integral_sqNorm_sub hμ hν]
  linarith

end CubeMarginal
