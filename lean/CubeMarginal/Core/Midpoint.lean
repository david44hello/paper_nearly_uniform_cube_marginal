-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.OptimalPlan

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace CubeMarginal

section Helpers

private lemma integrable_of_integral_eq_one {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hi : (∫ x, f x ∂μ) = 1) : Integrable f μ := by
  by_contra hni
  rw [integral_undef hni] at hi
  norm_num at hi

private lemma isProbabilityMeasure_densityLaw {k : ℕ} {f : Vec k → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hi : (∫ x, f x) = 1) :
    IsProbabilityMeasure (densityLaw f) := by
  have hint : Integrable f volume := integrable_of_integral_eq_one hi
  refine ⟨?_⟩
  rw [densityLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hf0), hi, ENNReal.ofReal_one]

private lemma det_eq_prod_of_basis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι ℝ E) (T : E →ₗ[ℝ] E) (d : ι → ℝ)
    (hT : ∀ i, T (B i) = d i • B i) : T.det = ∏ i, d i := by
  rw [← LinearMap.det_toMatrix B]
  have hmat : LinearMap.toMatrix B B T = Matrix.diagonal d := by
    ext i j
    rw [LinearMap.toMatrix_apply, hT j, map_smul, smul_apply, B.repr_self,
      smul_eq_mul, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; simp
    · have h' : i ≠ j := Ne.symm h; simp [h']
  rw [hmat, Matrix.det_diagonal]

private lemma det_mul_two_sub_det_le_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : E →L[ℝ] E)
    (hsym : ∀ v w : E, inner ℝ (L v) w = inner ℝ v (L w))
    (h0 : ∀ v : E, 0 ≤ inner ℝ (L v) v)
    (h2 : ∀ v : E, inner ℝ (L v) v ≤ 2 * ‖v‖ ^ 2) :
    0 ≤ L.det ∧ 0 ≤ ((2 : ℝ) • ContinuousLinearMap.id ℝ E - L).det ∧
      L.det * ((2 : ℝ) • ContinuousLinearMap.id ℝ E - L).det ≤ 1 := by
  let n := Module.finrank ℝ E
  have hn : Module.finrank ℝ E = n := rfl
  have hL : L.toLinearMap.IsSymmetric := hsym
  let b := hL.eigenvectorBasis hn
  let eig := hL.eigenvalues hn
  have heig_bounds : ∀ i : Fin n, 0 ≤ eig i ∧ eig i ≤ 2 := fun i => by
    have hbnorm : ‖b i‖ = 1 := b.orthonormal.1 i
    have hbinner : inner ℝ (b i) (b i) = 1 := by
      rw [real_inner_self_eq_norm_sq, hbnorm, one_pow]
    have hLb : L (b i) = eig i • b i := hL.apply_eigenvectorBasis hn i
    have heq : inner ℝ (L (b i)) (b i) = eig i := by
      rw [hLb, real_inner_smul_left, hbinner, mul_one]
    refine ⟨?_, ?_⟩
    · rw [← heq]; exact h0 (b i)
    · have hle := h2 (b i)
      rw [heq, hbnorm, one_pow, mul_one] at hle
      exact hle
  have hLdet : L.det = ∏ i, eig i := by
    refine det_eq_prod_of_basis b.toBasis L.toLinearMap eig fun i => ?_
    rw [b.coe_toBasis]
    exact hL.apply_eigenvectorBasis hn i
  let M : E →L[ℝ] E := (2 : ℝ) • ContinuousLinearMap.id ℝ E - L
  have hMdet : M.det = ∏ i, (2 - eig i) := by
    refine det_eq_prod_of_basis b.toBasis M.toLinearMap (fun i => 2 - eig i) fun i => ?_
    have hLb : L (b.toBasis i) = eig i • b.toBasis i := by
      rw [b.coe_toBasis]
      exact hL.apply_eigenvectorBasis hn i
    show (2 : ℝ) • b.toBasis i - L (b.toBasis i) = (2 - eig i) • b.toBasis i
    rw [hLb, sub_smul]
  refine ⟨?_, ?_, ?_⟩
  · rw [hLdet]
    exact Finset.prod_nonneg fun i _ => (heig_bounds i).1
  · rw [hMdet]
    exact Finset.prod_nonneg fun i _ => sub_nonneg.2 (heig_bounds i).2
  · rw [hLdet, hMdet, ← Finset.prod_mul_distrib]
    have hprod : ∀ s : Finset (Fin n), ∏ i ∈ s, (eig i * (2 - eig i)) ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have ha0 : 0 ≤ eig a * (2 - eig a) :=
          mul_nonneg (heig_bounds a).1 (sub_nonneg.2 (heig_bounds a).2)
        have ha1 : eig a * (2 - eig a) ≤ 1 := by nlinarith [sq_nonneg (eig a - 1)]
        nlinarith
    exact hprod Finset.univ

private lemma volume_image_null_of_lipschitz {k : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} {C : ℝ≥0}
    (hf : LipschitzWith C f) {N : Set (EuclideanSpace ℝ (Fin k))}
    (hN : (volume : Measure (EuclideanSpace ℝ (Fin k))) N = 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin k))) (f '' N) = 0 := by
  let E := EuclideanSpace ℝ (Fin k)
  let eCLE : Vec k ≃L[ℝ] E := (EuclideanSpace.equiv (Fin k) ℝ).symm
  let eLp : Vec k ≃ᵐ E := MeasurableEquiv.toLp 2 (Vec k)
  have he_eq : (eCLE : Vec k → E) = eLp := rfl
  have he_symm_eq : (eCLE.symm : E → Vec k) = eLp.symm := rfl
  have hmp_symm : MeasurePreserving eLp.symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
  have hmp : MeasurePreserving eLp volume volume := hmp_symm.symm
  let g : Vec k → Vec k := eCLE.symm ∘ f ∘ eCLE
  obtain ⟨Kg, hKg⟩ : ∃ Kg, LipschitzWith Kg g :=
    ⟨_, eCLE.symm.toContinuousLinearMap.lipschitzWith.comp
      (hf.comp eCLE.toContinuousLinearMap.lipschitzWith)⟩
  let N₀ : Set (Vec k) := eLp ⁻¹' N
  have hN₀ : (volume : Measure (Vec k)) N₀ = 0 := by
    let M := toMeasurable volume N
    have hMm : MeasurableSet M := measurableSet_toMeasurable volume N
    have hM0 : volume M = 0 := by rw [measure_toMeasurable]; exact hN
    refine measure_mono_null (preimage_mono (subset_toMeasurable volume N)) ?_
    rw [← hmp.map_eq] at hM0
    rwa [Measure.map_apply eLp.measurable hMm] at hM0
  have hHaus : (volume : Measure (Vec k)) (g '' N₀) = 0 := by
    rw [← hausdorffMeasure_pi_real] at hN₀ ⊢
    have hle := hKg.hausdorffMeasure_image_le (Nat.cast_nonneg (Fintype.card (Fin k))) N₀
    rw [hN₀, mul_zero] at hle
    exact le_bot_iff.1 hle
  have himg : f '' N ⊆ eLp.symm ⁻¹' (g '' N₀) := by
    rintro _ ⟨p, hp, rfl⟩
    refine ⟨eLp.symm p, ?_, ?_⟩
    · show eLp (eLp.symm p) ∈ N
      rw [eLp.apply_symm_apply]
      exact hp
    · dsimp only [g, Function.comp_apply]
      rw [he_eq, he_symm_eq, eLp.apply_symm_apply]
  let M₁ := toMeasurable volume (g '' N₀)
  have hM₁m : MeasurableSet M₁ := measurableSet_toMeasurable volume (g '' N₀)
  have hM₁0 : volume M₁ = 0 := by rw [measure_toMeasurable]; exact hHaus
  refine measure_mono_null (himg.trans (preimage_mono (subset_toMeasurable volume (g '' N₀)))) ?_
  rw [← Measure.map_apply eLp.symm.measurable hM₁m, hmp_symm.map_eq]
  exact hM₁0

private lemma setLIntegral_image_le_of_isCompact {k : ℕ}
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)} (hf_cont : Continuous f)
    {K : Set (EuclideanSpace ℝ (Fin k))} (hK : IsCompact K)
    (hf_diff : ∀ p ∈ K, HasFDerivAt f (fderiv ℝ f p) p)
    {w : EuclideanSpace ℝ (Fin k) → ℝ≥0∞} (hw : Measurable w) :
    ∫⁻ y in f '' K, w y ∂volume ≤
      ∫⁻ p in K, ENNReal.ofReal |(fderiv ℝ f p).det| * w (f p) ∂volume := by
  let E := EuclideanSpace ℝ (Fin k)
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hdet_m : Measurable (fun p : E => ENNReal.ofReal |(fderiv ℝ f p).det|) :=
    ENNReal.measurable_ofReal.comp
      (continuous_abs.measurable.comp
        (ContinuousLinearMap.continuous_det.measurable.comp (measurable_fderiv ℝ f)))
  let ν₁ : Measure E := volume.restrict (f '' K)
  let μK : Measure E := (volume.restrict K).withDensity
    (fun p : E => ENNReal.ofReal |(fderiv ℝ f p).det|)
  let ν₂ : Measure E := μK.map f
  have hle_meas : ν₁ ≤ ν₂ := by
    refine Measure.le_iff.2 fun U hU => ?_
    rw [Measure.restrict_apply hU, Measure.map_apply hf_cont.measurable hU,
      withDensity_apply _ (hf_cont.measurable hU), Measure.restrict_restrict (hf_cont.measurable hU)]
    have hset : U ∩ f '' K = f '' (f ⁻¹' U ∩ K) := by
      ext y
      simp only [mem_inter_iff, mem_image, mem_preimage]
      constructor
      · rintro ⟨hyU, p, hpK, rfl⟩
        exact ⟨p, ⟨hyU, hpK⟩, rfl⟩
      · rintro ⟨p, ⟨hyU, hpK⟩, rfl⟩
        exact ⟨hyU, p, hpK, rfl⟩
    rw [hset]
    exact addHaar_image_le_lintegral_abs_det_fderiv volume ((hf_cont.measurable hU).inter hKm)
      fun p hp => (hf_diff p hp.2).hasFDerivWithinAt
  calc ∫⁻ y in f '' K, w y ∂volume
      = ∫⁻ y, w y ∂ν₁ := rfl
    _ ≤ ∫⁻ y, w y ∂ν₂ := lintegral_mono' hle_meas le_rfl
    _ = ∫⁻ p, w (f p) ∂μK := lintegral_map hw hf_cont.measurable
    _ = ∫⁻ p in K, ENNReal.ofReal |(fderiv ℝ f p).det| * w (f p) ∂volume := by
        change ∫⁻ p, (w ∘ f) p ∂((volume.restrict K).withDensity
          fun p => ENNReal.ofReal |(fderiv ℝ f p).det|) = _
        rw [lintegral_withDensity_eq_lintegral_mul₀ hdet_m.aemeasurable
          (hw.comp hf_cont.measurable).aemeasurable]
        rfl

private lemma midpoint_map_le_branch {k : ℕ}
    {πE : Measure (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))}
    [IsProbabilityMeasure πE]
    {Γ₀ : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))}
    (hΓ₀0 : πE Γ₀ᶜ = 0)
    {proj : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hproj_m : Measurable proj)
    {F : EuclideanSpace ℝ (Fin k) → ℝ} (hF_nn : ∀ x, 0 ≤ F x) (mF : Measurable F)
    (hmap_proj : πE.map proj = volume.withDensity (fun x => ENNReal.ofReal (F x)))
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)}
    (hf_lip : LipschitzWith 2 f)
    (hf_on : ∀ z ∈ Γ₀, proj z = f ((1 / 2 : ℝ) • (z.1 + z.2)))
    {Ω : Set (EuclideanSpace ℝ (Fin k))} (hΩm : MeasurableSet Ω) (hΩ0 : volume Ωᶜ = 0)
    (hf_diff : ∀ p ∈ Ω, HasFDerivAt f (fderiv ℝ f p) p)
    {S : Set (EuclideanSpace ℝ (Fin k))} (hSm : MeasurableSet S) :
    (πE.map (fun z => (1 / 2 : ℝ) • (z.1 + z.2))) S ≤
      ∫⁻ p in S, ENNReal.ofReal (F (f p) * |(fderiv ℝ f p).det|) ∂volume := by
  let E := EuclideanSpace ℝ (Fin k)
  let midE : E × E → E := fun z => (1 / 2 : ℝ) • (z.1 + z.2)
  have hmid_m : Measurable midE := by fun_prop
  let P : Measure E := πE.map midE
  have hPprob : IsProbabilityMeasure P :=
    ⟨by rw [Measure.map_apply hmid_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hf_cont : Continuous f := hf_lip.continuous
  let μF : Measure E := volume.withDensity (fun x => ENNReal.ofReal (F x))
  have hP_null : P (S ∩ Ωᶜ) = 0 := by
    have hvol_img : volume (f '' Ωᶜ) = 0 := volume_image_null_of_lipschitz hf_lip hΩ0
    let M := toMeasurable volume (f '' Ωᶜ)
    have hMm : MeasurableSet M := measurableSet_toMeasurable volume (f '' Ωᶜ)
    have hM0 : volume M = 0 := by rw [measure_toMeasurable]; exact hvol_img
    have hμFM : μF M = 0 := by
      rw [withDensity_apply _ hMm, Measure.restrict_eq_zero.2 hM0, lintegral_zero_measure]
    have hsub : midE ⁻¹' (S ∩ Ωᶜ) ⊆ Γ₀ᶜ ∪ proj ⁻¹' M := by
      intro z hz
      by_cases hzΓ : z ∈ Γ₀
      · right
        show proj z ∈ M
        rw [hf_on z hzΓ]
        exact subset_toMeasurable volume (f '' Ωᶜ) ⟨midE z, hz.2, rfl⟩
      · exact Or.inl hzΓ
    rw [Measure.map_apply hmid_m (hSm.inter hΩm.compl)]
    have hprojM : πE (proj ⁻¹' M) = μF M := by
      rw [← Measure.map_apply hproj_m hMm, hmap_proj]
    refine nonpos_iff_eq_zero.1 ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_))
    rw [hΓ₀0, hprojM, hμFM, add_zero]
  let T : Set E := S ∩ Ω
  have hTm : MeasurableSet T := hSm.inter hΩm
  have hPT : P T ≤ ∫⁻ p in S, ENNReal.ofReal (F (f p) * |(fderiv ℝ f p).det|) ∂volume := by
    rw [hTm.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top P T)]
    refine iSup₂_le fun K hKT => iSup_le fun hK => ?_
    have hfK_m : MeasurableSet (f '' K) := (hK.image hf_cont).isClosed.measurableSet
    have hsubK : midE ⁻¹' K ⊆ Γ₀ᶜ ∪ proj ⁻¹' (f '' K) := by
      intro z hz
      by_cases hzΓ : z ∈ Γ₀
      · right
        show proj z ∈ f '' K
        rw [hf_on z hzΓ]
        exact ⟨midE z, hz, rfl⟩
      · exact Or.inl hzΓ
    have hPK : P K ≤ μF (f '' K) := by
      rw [Measure.map_apply hmid_m hK.isClosed.measurableSet]
      refine (measure_mono hsubK).trans ((measure_union_le _ _).trans ?_)
      have hprojK : πE (proj ⁻¹' (f '' K)) = μF (f '' K) := by
        rw [← Measure.map_apply hproj_m hfK_m, hmap_proj]
      rw [hΓ₀0, hprojK, zero_add]
    calc P K
        ≤ μF (f '' K) := hPK
      _ = ∫⁻ y in f '' K, ENNReal.ofReal (F y) ∂volume := withDensity_apply _ hfK_m
      _ ≤ ∫⁻ p in K, ENNReal.ofReal |(fderiv ℝ f p).det| * ENNReal.ofReal (F (f p)) ∂volume :=
          setLIntegral_image_le_of_isCompact hf_cont hK
            (fun p hp => hf_diff p (hKT hp).2) (ENNReal.measurable_ofReal.comp mF)
      _ = ∫⁻ p in K, ENNReal.ofReal (F (f p) * |(fderiv ℝ f p).det|) ∂volume := by
          refine lintegral_congr fun p => ?_
          rw [mul_comm, ← ENNReal.ofReal_mul (hF_nn (f p))]
      _ ≤ ∫⁻ p in S, ENNReal.ofReal (F (f p) * |(fderiv ℝ f p).det|) ∂volume :=
          lintegral_mono_set (hKT.trans inter_subset_left)
  have hS_union : S = T ∪ (S ∩ Ωᶜ) := (inter_union_compl S Ω).symm
  have hP_union : P S ≤ P T + P (S ∩ Ωᶜ) := by
    dsimp only [P]
    conv_lhs => rw [hS_union]
    exact measure_union_le T (S ∩ Ωᶜ)
  calc P S
      ≤ P T + P (S ∩ Ωᶜ) := hP_union
    _ = P T := by rw [hP_null, add_zero]
    _ ≤ ∫⁻ p in S, ENNReal.ofReal (F (f p) * |(fderiv ℝ f p).det|) ∂volume := hPT

end Helpers

/-- Equation (4.3): the density of the midpoint of an optimal pair. -/
theorem midpoint_density {k : ℕ} {f₀ f₁ g : Vec k → ℝ} (h₀ : ∀ x, 0 ≤ f₀ x) (h₁ : ∀ x, 0 ≤ f₁ x)
    (hg : ∀ x, 0 ≤ g x) (m₀ : Measurable f₀) (m₁ : Measurable f₁) (mg : Measurable g)
    (i₀ : (∫ x, f₀ x) = 1) (i₁ : (∫ x, f₁ x) = 1)
    (hfg : ∀ x y, Real.sqrt (f₀ x * f₁ y) ≤ g ((1 / 2 : ℝ) • (x + y)))
    {π : Measure (Vec k × Vec k)} {φ ψ : Vec k → ℝ}
    (hπ : OptimalPlan π (densityLaw f₀) (densityLaw f₁) φ ψ) :
    π.map (fun z => (1 / 2 : ℝ) • (z.1 + z.2)) ≤ densityLaw g := by
  have _ : (∀ x, 0 ≤ g x) ∧ (∫ x, f₁ x) = 1 := ⟨hg, i₁⟩
  have hμ_prob : IsProbabilityMeasure (densityLaw f₀) := isProbabilityMeasure_densityLaw h₀ i₀
  have hπ_prob : IsProbabilityMeasure π := by
    refine ⟨?_⟩
    have h1 := congrArg (fun m : Measure (Vec k) => m univ) hπ.coupling.fst
    rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at h1
    rw [h1]
    exact measure_univ
  -- Transport to `E = EuclideanSpace ℝ (Fin k)`
  let E := EuclideanSpace ℝ (Fin k)
  let eLp : Vec k ≃ᵐ E := MeasurableEquiv.toLp 2 (Vec k)
  have hmp_symm : MeasurePreserving eLp.symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin k)
  have hinner : ∀ x y : Vec k, inner ℝ (eLp x) (eLp y) = ∑ i, x i * y i := fun x y => by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change y i * x i = x i * y i
    ring
  let F₀ : E → ℝ := f₀ ∘ eLp.symm
  let F₁ : E → ℝ := f₁ ∘ eLp.symm
  let G : E → ℝ := g ∘ eLp.symm
  have hF₀_nn : ∀ x, 0 ≤ F₀ x := fun x => h₀ _
  have hF₁_nn : ∀ x, 0 ≤ F₁ x := fun x => h₁ _
  have mF₀ : Measurable F₀ := m₀.comp eLp.symm.measurable
  have mF₁ : Measurable F₁ := m₁.comp eLp.symm.measurable
  have hFG : ∀ x y : E, Real.sqrt (F₀ x * F₁ y) ≤ G ((1 / 2 : ℝ) • (x + y)) := fun x y =>
    hfg (eLp.symm x) (eLp.symm y)
  have hmap_dens : ∀ {h : Vec k → ℝ},
      (densityLaw h).map eLp = volume.withDensity (fun x : E => ENNReal.ofReal (h (eLp.symm x))) := by
    intro h
    ext s hs
    rw [Measure.map_apply eLp.measurable hs, densityLaw,
      withDensity_apply _ (eLp.measurable hs), withDensity_apply _ hs]
    have hcomp := (hmp_symm.setLIntegral_comp_emb eLp.symm.measurableEmbedding
      (fun x : Vec k => ENNReal.ofReal (h x)) s).symm
    have hpre : eLp.symm '' s = eLp ⁻¹' s := by
      ext x
      simp only [mem_image, mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩; simpa using hy
      · intro hx; exact ⟨eLp x, hx, eLp.symm_apply_apply x⟩
    rwa [hpre] at hcomp
  let eProd : Vec k × Vec k ≃ᵐ E × E := eLp.prodCongr eLp
  let πE : Measure (E × E) := π.map eProd
  have hπE_prob : IsProbabilityMeasure πE :=
    ⟨by rw [Measure.map_apply eProd.measurable MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let μE : Measure E := volume.withDensity (fun x => ENNReal.ofReal (F₀ x))
  let νE : Measure E := volume.withDensity (fun x => ENNReal.ofReal (F₁ x))
  have hπE_fst : πE.map Prod.fst = μE := by
    have hcomp : Prod.fst ∘ (eProd : Vec k × Vec k → E × E) = eLp ∘ Prod.fst := by ext z; rfl
    rw [Measure.map_map measurable_fst eProd.measurable, hcomp,
      ← Measure.map_map eLp.measurable measurable_fst, hπ.coupling.fst, hmap_dens]
    rfl
  have hπE_snd : πE.map Prod.snd = νE := by
    have hcomp : Prod.snd ∘ (eProd : Vec k × Vec k → E × E) = eLp ∘ Prod.snd := by ext z; rfl
    rw [Measure.map_map measurable_snd eProd.measurable, hcomp,
      ← Measure.map_map eLp.measurable measurable_snd, hπ.coupling.snd, hmap_dens]
    rfl
  -- Good set `Γ₀` of full `πE` measure
  let φE : E → ℝ := φ ∘ eLp.symm
  let ψE : E → ℝ := ψ ∘ eLp.symm
  obtain ⟨A₀, B₀, hA₀, hB₀, hle₀⟩ := hπ.le
  let A₀' : Set (Vec k) := (toMeasurable (densityLaw f₀) A₀ᶜ)ᶜ
  let B₀' : Set (Vec k) := (toMeasurable (densityLaw f₁) B₀ᶜ)ᶜ
  have hA₀'m : MeasurableSet A₀' := (measurableSet_toMeasurable _ _).compl
  have hB₀'m : MeasurableSet B₀' := (measurableSet_toMeasurable _ _).compl
  have hA₀'sub : A₀' ⊆ A₀ := compl_subset_comm.2 (subset_toMeasurable _ _)
  have hB₀'sub : B₀' ⊆ B₀ := compl_subset_comm.2 (subset_toMeasurable _ _)
  let A' : Set E := eLp.symm ⁻¹' A₀'
  let B' : Set E := eLp.symm ⁻¹' B₀'
  have hA'm : MeasurableSet A' := eLp.symm.measurable hA₀'m
  have hB'm : MeasurableSet B' := eLp.symm.measurable hB₀'m
  have hμEA' : μE A'ᶜ = 0 := by
    dsimp only [μE, F₀, Function.comp_def]
    rw [← hmap_dens, Measure.map_apply eLp.measurable hA'm.compl]
    have hpre : eLp ⁻¹' A'ᶜ = A₀'ᶜ := by
      ext x; simp [A', eLp.symm_apply_apply]
    rw [hpre, compl_compl, measure_toMeasurable]
    exact hA₀
  have hνEB' : νE B'ᶜ = 0 := by
    dsimp only [νE, F₁, Function.comp_def]
    rw [← hmap_dens, Measure.map_apply eLp.measurable hB'm.compl]
    have hpre : eLp ⁻¹' B'ᶜ = B₀'ᶜ := by
      ext y; simp [B', eLp.symm_apply_apply]
    rw [hpre, compl_compl, measure_toMeasurable]
    exact hB₀
  have hleE : ∀ x ∈ A', ∀ y ∈ B', inner ℝ x y ≤ φE x + ψE y := by
    intro x hx y hy
    have hxy := hinner (eLp.symm x) (eLp.symm y)
    rw [eLp.apply_symm_apply, eLp.apply_symm_apply] at hxy
    rw [hxy]
    exact hle₀ (eLp.symm x) (hA₀'sub hx) (eLp.symm y) (hB₀'sub hy)
  let E₀ : Set (Vec k × Vec k) :=
    (toMeasurable π {z : Vec k × Vec k | ∑ i, z.1 i * z.2 i = φ z.1 + ψ z.2}ᶜ)ᶜ
  have hE₀m : MeasurableSet E₀ := (measurableSet_toMeasurable _ _).compl
  have hE₀0 : π E₀ᶜ = 0 := by
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.1 hπ.eq
  have hE₀_sub : E₀ ⊆ {z : Vec k × Vec k | ∑ i, z.1 i * z.2 i = φ z.1 + ψ z.2} :=
    compl_subset_comm.2 (subset_toMeasurable _ _)
  let Γ₀ : Set (E × E) := {w : E × E | w.1 ∈ A' ∧ w.2 ∈ B' ∧ eProd.symm w ∈ E₀}
  have hΓ₀m : MeasurableSet Γ₀ :=
    (hA'm.preimage measurable_fst).inter
      ((hB'm.preimage measurable_snd).inter (hE₀m.preimage eProd.symm.measurable))
  have hΓ₀0 : πE Γ₀ᶜ = 0 := by
    have hsub : Γ₀ᶜ ⊆ (Prod.fst ⁻¹' A'ᶜ) ∪ ((Prod.snd ⁻¹' B'ᶜ) ∪ (eProd.symm ⁻¹' E₀ᶜ)) := by
      intro w hw
      simp only [Γ₀, mem_compl_iff, mem_ofPred_eq, not_and_or] at hw
      rcases hw with h1 | h2 | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    refine nonpos_iff_eq_zero.1 ((measure_mono hsub).trans ((measure_union_le _ _).trans ?_))
    have h1 : πE (Prod.fst ⁻¹' A'ᶜ) = 0 := by
      rw [← Measure.map_apply measurable_fst hA'm.compl, hπE_fst]; exact hμEA'
    have h2 : πE (Prod.snd ⁻¹' B'ᶜ) = 0 := by
      rw [← Measure.map_apply measurable_snd hB'm.compl, hπE_snd]; exact hνEB'
    have h3 : πE (eProd.symm ⁻¹' E₀ᶜ) = 0 := by
      rw [Measure.map_apply eProd.measurable (hE₀m.compl.preimage eProd.symm.measurable)]
      have hpre : eProd ⁻¹' (eProd.symm ⁻¹' E₀ᶜ) = E₀ᶜ := by
        ext z; simp [eProd.symm_apply_apply]
      rw [hpre]; exact hE₀0
    rw [h1, zero_add]
    exact (measure_union_le _ _).trans (by rw [h2, h3, add_zero])
  have hΓ₀_eq : ∀ w ∈ Γ₀, inner ℝ w.1 w.2 = φE w.1 + ψE w.2 := by
    intro w hw
    have heq := hE₀_sub hw.2.2
    have hxy := hinner (eProd.symm w).1 (eProd.symm w).2
    have hw1 : eLp (eProd.symm w).1 = w.1 := eLp.apply_symm_apply w.1
    have hw2 : eLp (eProd.symm w).2 = w.2 := eLp.apply_symm_apply w.2
    rw [hw1, hw2] at hxy
    rw [hxy]
    exact heq
  have hΓ₀_ne : Γ₀.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    have h1 : πE Γ₀ᶜ = 1 := by rw [hne, compl_empty, measure_univ]
    rw [hΓ₀0] at h1
    exact zero_ne_one h1
  obtain ⟨z₀, hz₀⟩ := hΓ₀_ne
  let x₀ : E := z₀.1
  let y₀ : E := z₀.2
  have hx₀A : x₀ ∈ A' := hz₀.1
  have hy₀B : y₀ ∈ B' := hz₀.2.1
  -- Convex potential `φt(x) = sup_{y ∈ B'} (⟪x, y⟫ - ψE y)` on its effective domain `D`
  let valSet : E → Set ℝ := fun x => (fun y : E => inner ℝ x y - ψE y) '' B'
  let D : Set E := {x : E | BddAbove (valSet x)}
  let φt : E → ℝ := fun x => sSup (valSet x)
  have hval_ne : ∀ x : E, (valSet x).Nonempty := fun x => ⟨_, y₀, hy₀B, rfl⟩
  have hle_φt : ∀ {x y : E}, x ∈ D → y ∈ B' → inner ℝ x y - ψE y ≤ φt x :=
    fun hx hy => le_csSup hx ⟨_, hy, rfl⟩
  have hφt_le_iff : ∀ {x : E} {r : ℝ},
      (x ∈ D ∧ φt x ≤ r) ↔ ∀ y ∈ B', inner ℝ x y - ψE y ≤ r := by
    intro x r
    constructor
    · rintro ⟨hx, hr⟩ y hy
      exact (hle_φt hx hy).trans hr
    · intro h
      refine ⟨⟨r, ?_⟩, csSup_le (hval_ne x) ?_⟩
      · rintro _ ⟨y, hy, rfl⟩; exact h y hy
      · rintro _ ⟨y, hy, rfl⟩; exact h y hy
  have hA'_D : ∀ x ∈ A', x ∈ D ∧ φt x ≤ φE x := fun x hx =>
    hφt_le_iff.2 fun y hy => by linarith [hleE x hx y hy]
  have hx₀D : x₀ ∈ D := (hA'_D x₀ hx₀A).1
  have hD_conv : ∀ {x₁ x₂ : E} {a b : ℝ},
      x₁ ∈ D → x₂ ∈ D → 0 ≤ a → 0 ≤ b → a + b = 1 →
        a • x₁ + b • x₂ ∈ D ∧ φt (a • x₁ + b • x₂) ≤ a * φt x₁ + b * φt x₂ := by
    intro x₁ x₂ a b hx₁ hx₂ ha hb hab
    refine hφt_le_iff.2 fun y hy => ?_
    have h1 := hle_φt hx₁ hy
    have h2 := hle_φt hx₂ hy
    have hlin : inner ℝ (a • x₁ + b • x₂) y - ψE y =
        a * (inner ℝ x₁ y - ψE y) + b * (inner ℝ x₂ y - ψE y) := by
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have : ψE y = (a + b) * ψE y := by rw [hab, one_mul]
      linarith
    rw [hlin]
    nlinarith
  have hEpi_closed : IsClosed {p : E × ℝ | p.1 ∈ D ∧ φt p.1 ≤ p.2} := by
    have heq : {p : E × ℝ | p.1 ∈ D ∧ φt p.1 ≤ p.2} =
        ⋂ (y : E) (_ : y ∈ B'), {p : E × ℝ | inner ℝ p.1 y - ψE y ≤ p.2} := by
      ext p
      simp only [mem_ofPred_eq, mem_iInter, hφt_le_iff]
    rw [heq]
    exact isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le (by fun_prop) continuous_snd
  -- Moreau–Yosida regularization `Θ(q) = sup_{x ∈ D} (⟪x, q⟫ - ‖x‖²/2 - φt(x))`
  let obj : E → E → ℝ := fun q x => inner ℝ x q - ‖x‖ ^ 2 / 2 - φt x
  let Θ : E → ℝ := fun q => sSup (obj q '' D)
  have hobj_quad : ∀ (q : E) {x : E}, x ∈ D →
      obj q x + ‖x - (q - y₀)‖ ^ 2 / 2 ≤ ‖q - y₀‖ ^ 2 / 2 + ψE y₀ := by
    intro q x hx
    have hmin := hle_φt hx hy₀B
    have hsq := norm_sub_sq_real x (q - y₀)
    dsimp only [obj]
    rw [inner_sub_right] at hsq
    linarith
  have hobj_bdd : ∀ q : E, BddAbove (obj q '' D) := fun q => by
    refine ⟨‖q - y₀‖ ^ 2 / 2 + ψE y₀, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have := hobj_quad q hx
    have h0 : 0 ≤ ‖x - (q - y₀)‖ ^ 2 / 2 := by positivity
    linarith
  have hexists_prox : ∀ q : E, ∃ u ∈ D, obj q u = Θ q := by
    intro q
    have hne : (obj q '' D).Nonempty := ⟨obj q x₀, x₀, hx₀D, rfl⟩
    have hseq : ∀ n : ℕ, ∃ x ∈ D, Θ q - 1 / ((n : ℝ) + 1) < obj q x := by
      intro n
      have hlt : Θ q - 1 / ((n : ℝ) + 1) < Θ q := by
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      obtain ⟨_, ⟨x, hxD, rfl⟩, hlt'⟩ := exists_lt_of_lt_csSup hne hlt
      exact ⟨x, hxD, hlt'⟩
    choose xseq hxD hxlt using hseq
    let M : ℝ := 2 * (‖q - y₀‖ ^ 2 / 2 + ψE y₀ - (Θ q - 1))
    let R : ℝ := Real.sqrt (max M 0)
    have hx_ball : ∀ n : ℕ, xseq n ∈ Metric.closedBall (q - y₀) R := by
      intro n
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
      have hge : Θ q - 1 ≤ obj q (xseq n) := by linarith [hxlt n]
      have hq := hobj_quad q (hxD n)
      have hsq_le : ‖xseq n - (q - y₀)‖ ^ 2 ≤ max M 0 := by
        refine le_trans ?_ (le_max_left M 0)
        dsimp only [M]
        linarith
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt hsq_le
    obtain ⟨u, -, σ, hσ, hulim⟩ :=
      (isCompact_closedBall (q - y₀) R).tendsto_subseq hx_ball
    have hinv_zero : Tendsto (fun n : ℕ => 1 / (((σ n : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hσ.tendsto_atTop
    have hlow_lim : Tendsto (fun n : ℕ => Θ q - 1 / (((σ n : ℕ) : ℝ) + 1)) atTop (𝓝 (Θ q)) := by
      simpa using tendsto_const_nhds.sub hinv_zero
    have hobj_lim : Tendsto (fun n : ℕ => obj q (xseq (σ n))) atTop (𝓝 (Θ q)) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds
        (fun n => (hxlt (σ n)).le)
        (fun n => le_csSup (hobj_bdd q) ⟨xseq (σ n), hxD (σ n), rfl⟩)
    have hr_lim :
        Tendsto (fun n : ℕ => inner ℝ (xseq (σ n)) q - ‖xseq (σ n)‖ ^ 2 / 2 - obj q (xseq (σ n)))
          atTop (𝓝 (inner ℝ u q - ‖u‖ ^ 2 / 2 - Θ q)) :=
      (((hulim.inner tendsto_const_nhds).sub
        ((hulim.norm.pow 2).div_const 2)).sub hobj_lim)
    have hp_mem : ∀ n : ℕ,
        (xseq (σ n), inner ℝ (xseq (σ n)) q - ‖xseq (σ n)‖ ^ 2 / 2 - obj q (xseq (σ n))) ∈
          {p : E × ℝ | p.1 ∈ D ∧ φt p.1 ≤ p.2} := by
      intro n
      refine ⟨hxD (σ n), ?_⟩
      dsimp only [obj]
      linarith
    have hu_epi : (u, inner ℝ u q - ‖u‖ ^ 2 / 2 - Θ q) ∈
        {p : E × ℝ | p.1 ∈ D ∧ φt p.1 ≤ p.2} :=
      hEpi_closed.mem_of_tendsto (hulim.prodMk_nhds hr_lim) (Eventually.of_forall hp_mem)
    refine ⟨u, hu_epi.1, le_antisymm ?_ ?_⟩
    · exact le_csSup (hobj_bdd q) ⟨u, hu_epi.1, rfl⟩
    · dsimp only [obj] at hu_epi ⊢
      linarith [hu_epi.2]
  let prox : E → E := fun q => Classical.choose (hexists_prox q)
  have hprox_D : ∀ q : E, prox q ∈ D := fun q => (Classical.choose_spec (hexists_prox q)).1
  have hprox_obj : ∀ q : E, obj q (prox q) = Θ q := fun q =>
    (Classical.choose_spec (hexists_prox q)).2
  have hprox_var : ∀ (q : E) {z : E}, z ∈ D →
      inner ℝ (q - prox q) (z - prox q) ≤ φt z - φt (prox q) := by
    intro q z hz
    let u := prox q
    have huD : u ∈ D := hprox_D q
    by_contra hnot
    push Not at hnot
    let δ : ℝ := inner ℝ (q - u) (z - u) - (φt z - φt u)
    have hδ : 0 < δ := sub_pos.2 hnot
    have hdenom : 0 < ‖z - u‖ ^ 2 + 1 := by positivity
    let t : ℝ := min (1 / 2) (δ / (‖z - u‖ ^ 2 + 1))
    have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ hdenom)
    have ht_half : t ≤ 1 / 2 := min_le_left _ _
    have ht_bound : t * (‖z - u‖ ^ 2 + 1) ≤ δ := by
      have : t ≤ δ / (‖z - u‖ ^ 2 + 1) := min_le_right _ _
      rwa [le_div_iff₀ hdenom] at this
    let w : E := (1 - t) • u + t • z
    have hw_conv := hD_conv huD hz (by linarith) ht0.le (sub_add_cancel 1 t)
    have hw_eq : w = u + t • (z - u) := by
      dsimp only [w]
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hobj_le : obj q w ≤ obj q u := by
      rw [hprox_obj q]
      exact le_csSup (hobj_bdd q) ⟨w, hw_conv.1, rfl⟩
    have hnorm_w : ‖w‖ ^ 2 = ‖u‖ ^ 2 + 2 * t * inner ℝ u (z - u) + t ^ 2 * ‖z - u‖ ^ 2 := by
      rw [hw_eq, norm_add_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht0.le, mul_pow]
      ring
    have hinner_w : inner ℝ w q = inner ℝ u q + t * inner ℝ (z - u) q := by
      rw [hw_eq, inner_add_left, real_inner_smul_left]
    have hinner_qu : inner ℝ (q - u) (z - u) = inner ℝ (z - u) q - inner ℝ u (z - u) := by
      rw [inner_sub_left, real_inner_comm q (z - u)]
    dsimp only [obj] at hobj_le
    rw [hinner_w, hnorm_w] at hobj_le
    have hφw : φt w ≤ φt u + t * (φt z - φt u) := by
      calc φt w ≤ (1 - t) * φt u + t * φt z := hw_conv.2
        _ = φt u + t * (φt z - φt u) := by ring
    have ht_δ : t * δ = t * inner ℝ (z - u) q - t * inner ℝ u (z - u) - t * (φt z - φt u) := by
      dsimp only [δ]
      rw [hinner_qu]
      ring
    have hkey : t * δ ≤ t ^ 2 * (‖z - u‖ ^ 2 / 2) := by
      linarith [hobj_le, hφw, ht_δ]
    have hkey' : δ ≤ t * (‖z - u‖ ^ 2 / 2) := by
      have : t * δ ≤ t * (t * (‖z - u‖ ^ 2 / 2)) := by linarith
      exact le_of_mul_le_mul_left this ht0
    nlinarith [sq_nonneg ‖z - u‖]
  have heq_prox : ∀ {q x : E}, x ∈ D →
      (∀ z ∈ D, inner ℝ (q - x) (z - x) ≤ φt z - φt x) → x = prox q := by
    intro q x hx hvar
    have h1 := hvar (prox q) (hprox_D q)
    have h2 := hprox_var q hx
    have hsum : ‖prox q - x‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have hlin : inner ℝ (prox q - x) (prox q - x) =
          inner ℝ (q - x) (prox q - x) + inner ℝ (q - prox q) (x - prox q) := by
        simp only [inner_sub_left, inner_sub_right, real_inner_comm x (prox q)]
        ring
      linarith [h1, h2, hlin]
    have hnorm0 : ‖prox q - x‖ = 0 := sq_eq_zero_iff.1 (le_antisymm hsum (sq_nonneg _))
    exact (sub_eq_zero.1 (norm_eq_zero.1 hnorm0)).symm
  have hprox_Γ₀ : ∀ w ∈ Γ₀, prox (w.1 + w.2) = w.1 := by
    intro w hw
    have hw1D := (hA'_D w.1 hw.1).1
    have hφt_eq : φt w.1 = inner ℝ w.1 w.2 - ψE w.2 := by
      refine le_antisymm ?_ (hle_φt hw1D hw.2.1)
      linarith [(hA'_D w.1 hw.1).2, hΓ₀_eq w hw]
    symm
    refine heq_prox hw1D fun z hz => ?_
    have hz_le := hle_φt hz hw.2.1
    have hsub : (w.1 + w.2) - w.1 = w.2 := add_sub_cancel_left w.1 w.2
    rw [hsub, inner_sub_right, real_inner_comm z w.2, real_inner_comm w.1 w.2, hφt_eq]
    linarith
  have hprox_firm : ∀ q₁ q₂ : E,
      ‖prox q₁ - prox q₂‖ ^ 2 ≤ inner ℝ (prox q₁ - prox q₂) (q₁ - q₂) := by
    intro q₁ q₂
    have h1 := hprox_var q₁ (hprox_D q₂)
    have h2 := hprox_var q₂ (hprox_D q₁)
    rw [← real_inner_self_eq_norm_sq]
    have hlin : inner ℝ (prox q₁ - prox q₂) (q₁ - q₂) -
        inner ℝ (prox q₁ - prox q₂) (prox q₁ - prox q₂) =
          -(inner ℝ (q₁ - prox q₁) (prox q₂ - prox q₁) +
            inner ℝ (q₂ - prox q₂) (prox q₁ - prox q₂)) := by
      simp only [inner_sub_left, inner_sub_right,
        real_inner_comm q₁ (prox q₁), real_inner_comm q₂ (prox q₁),
        real_inner_comm q₁ (prox q₂), real_inner_comm q₂ (prox q₂),
        real_inner_comm (prox q₁) (prox q₂)]
      ring
    linarith [h1, h2, hlin]
  have hprox_lip1 : ∀ q₁ q₂ : E, ‖prox q₁ - prox q₂‖ ≤ ‖q₁ - q₂‖ := by
    intro q₁ q₂
    have h1 := hprox_firm q₁ q₂
    have h2 := real_inner_le_norm (prox q₁ - prox q₂) (q₁ - q₂)
    by_cases h0 : ‖prox q₁ - prox q₂‖ = 0
    · rw [h0]; exact norm_nonneg _
    · have hpos : 0 < ‖prox q₁ - prox q₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      nlinarith
  -- Differentiability of `Θ` everywhere with derivative `J (prox q)`
  let J : E →L[ℝ] (E →L[ℝ] ℝ) := (InnerProductSpace.toDual ℝ E).toContinuousLinearMap
  have hJ_apply : ∀ u v : E, J u v = inner ℝ u v := fun _ _ =>
    InnerProductSpace.toDual_apply_apply
  have hΘ_fderiv : ∀ q : E, HasFDerivAt Θ (J (prox q)) q := by
    intro q
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : E) hc] with h hh
    rw [Metric.mem_ball, dist_zero_right] at hh
    have hlow : Θ q + inner ℝ (prox q) h ≤ Θ (q + h) := by
      have heq : obj (q + h) (prox q) = Θ q + inner ℝ (prox q) h := by
        rw [← hprox_obj q]
        dsimp only [obj]
        rw [inner_add_right]
        ring
      rw [← heq]
      exact le_csSup (hobj_bdd (q + h)) ⟨prox q, hprox_D q, rfl⟩
    have hhigh : Θ (q + h) ≤ Θ q + inner ℝ (prox (q + h)) h := by
      have heq : Θ (q + h) = obj q (prox (q + h)) + inner ℝ (prox (q + h)) h := by
        rw [← hprox_obj (q + h)]
        dsimp only [obj]
        rw [inner_add_right]
        ring
      rw [heq]
      have hle := le_csSup (hobj_bdd q) ⟨prox (q + h), hprox_D (q + h), rfl⟩
      linarith
    have hdiff_nn : 0 ≤ Θ (q + h) - Θ q - inner ℝ (prox q) h := by linarith
    have hdiff_le : Θ (q + h) - Θ q - inner ℝ (prox q) h ≤ ‖h‖ ^ 2 := by
      calc Θ (q + h) - Θ q - inner ℝ (prox q) h
          ≤ inner ℝ (prox (q + h)) h - inner ℝ (prox q) h := by linarith
        _ = inner ℝ (prox (q + h) - prox q) h := (inner_sub_left _ _ _).symm
        _ ≤ ‖prox (q + h) - prox q‖ * ‖h‖ := real_inner_le_norm _ _
        _ ≤ ‖(q + h) - q‖ * ‖h‖ :=
            mul_le_mul_of_nonneg_right (hprox_lip1 (q + h) q) (norm_nonneg h)
        _ = ‖h‖ ^ 2 := by rw [add_sub_cancel_left, sq]
    rw [hJ_apply, Real.norm_eq_abs, abs_of_nonneg hdiff_nn]
    calc Θ (q + h) - Θ q - inner ℝ (prox q) h
        ≤ ‖h‖ ^ 2 := hdiff_le
      _ = ‖h‖ * ‖h‖ := sq ‖h‖
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)
  -- Midpoint maps `X(p) = prox (2p)` and `Y(p) = 2p - X(p)`
  let X : E → E := fun p => prox ((2 : ℝ) • p)
  let Y : E → E := fun p => (2 : ℝ) • p - X p
  have hX_on_Γ₀ : ∀ z ∈ Γ₀, z.1 = X ((1 / 2 : ℝ) • (z.1 + z.2)) := by
    intro z hz
    dsimp only [X]
    have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • (z.1 + z.2)) = z.1 + z.2 := by
      rw [smul_smul]; norm_num
    rw [h2, hprox_Γ₀ z hz]
  have hY_on_Γ₀ : ∀ z ∈ Γ₀, z.2 = Y ((1 / 2 : ℝ) • (z.1 + z.2)) := by
    intro z hz
    dsimp only [Y]
    rw [← hX_on_Γ₀ z hz]
    have h2 : (2 : ℝ) • ((1 / 2 : ℝ) • (z.1 + z.2)) = z.1 + z.2 := by
      rw [smul_smul]; norm_num
    rw [h2, add_sub_cancel_left]
  have hX_lip : LipschitzWith 2 X := by
    refine LipschitzWith.of_dist_le_mul fun p₁ p₂ => ?_
    rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
    calc ‖X p₁ - X p₂‖
        ≤ ‖(2 : ℝ) • p₁ - (2 : ℝ) • p₂‖ := hprox_lip1 _ _
      _ = ‖(2 : ℝ) • (p₁ - p₂)‖ := by rw [smul_sub]
      _ = 2 * ‖p₁ - p₂‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hY_lip : LipschitzWith 2 Y := by
    refine LipschitzWith.of_dist_le_mul fun p₁ p₂ => ?_
    rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
    let q₁ := (2 : ℝ) • p₁
    let q₂ := (2 : ℝ) • p₂
    have hY_sq : ‖Y p₁ - Y p₂‖ ^ 2 ≤ ‖q₁ - q₂‖ ^ 2 := by
      have heq : Y p₁ - Y p₂ = (q₁ - q₂) - (prox q₁ - prox q₂) := by
        dsimp only [Y, X, q₁, q₂]; abel
      rw [heq, norm_sub_sq_real]
      have hfirm := hprox_firm q₁ q₂
      rw [real_inner_comm (prox q₁ - prox q₂) (q₁ - q₂)]
      linarith [sq_nonneg ‖prox q₁ - prox q₂‖]
    have hY_le : ‖Y p₁ - Y p₂‖ ≤ ‖q₁ - q₂‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (Y p₁ - Y p₂)), ← Real.sqrt_sq (norm_nonneg (q₁ - q₂))]
      exact Real.sqrt_le_sqrt hY_sq
    calc ‖Y p₁ - Y p₂‖
        ≤ ‖(2 : ℝ) • p₁ - (2 : ℝ) • p₂‖ := hY_le
      _ = ‖(2 : ℝ) • (p₁ - p₂)‖ := by rw [smul_sub]
      _ = 2 * ‖p₁ - p₂‖ := by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have hX_mono : ∀ p₁ p₂ : E, 0 ≤ inner ℝ (X p₁ - X p₂) (p₁ - p₂) := by
    intro p₁ p₂
    have hfirm := hprox_firm ((2 : ℝ) • p₁) ((2 : ℝ) • p₂)
    have h2 : (2 : ℝ) • p₁ - (2 : ℝ) • p₂ = (2 : ℝ) • (p₁ - p₂) := (smul_sub _ _ _).symm
    rw [h2, real_inner_smul_right] at hfirm
    have h0 : 0 ≤ ‖prox ((2 : ℝ) • p₁) - prox ((2 : ℝ) • p₂)‖ ^ 2 := sq_nonneg _
    dsimp only [X]
    linarith
  have hX_upper : ∀ p₁ p₂ : E, inner ℝ (X p₁ - X p₂) (p₁ - p₂) ≤ 2 * ‖p₁ - p₂‖ ^ 2 := by
    intro p₁ p₂
    have hlip : ‖X p₁ - X p₂‖ ≤ 2 * ‖p₁ - p₂‖ := by
      simpa [dist_eq_norm] using hX_lip.dist_le_mul p₁ p₂
    calc inner ℝ (X p₁ - X p₂) (p₁ - p₂)
        ≤ ‖X p₁ - X p₂‖ * ‖p₁ - p₂‖ := real_inner_le_norm _ _
      _ ≤ (2 * ‖p₁ - p₂‖) * ‖p₁ - p₂‖ :=
          mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
      _ = 2 * ‖p₁ - p₂‖ ^ 2 := by ring
  -- Rademacher set `Ω` where `X` (and hence `Y`) is differentiable
  let Ω : Set E := {p : E | DifferentiableAt ℝ X p}
  have hΩm : MeasurableSet Ω := measurableSet_of_differentiableAt ℝ X
  have hΩ_ae : ∀ᵐ p ∂(volume : Measure E), p ∈ Ω := hX_lip.ae_differentiableAt
  have hΩ0 : (volume : Measure E) Ωᶜ = 0 := ae_iff.1 hΩ_ae
  have hX_diff : ∀ p ∈ Ω, HasFDerivAt X (fderiv ℝ X p) p := fun _ hp => hp.hasFDerivAt
  have hY_fderiv_eq : ∀ p ∈ Ω,
      HasFDerivAt Y ((2 : ℝ) • ContinuousLinearMap.id ℝ E - fderiv ℝ X p) p := fun p hp =>
    ((hasFDerivAt_id p).const_smul (2 : ℝ)).sub (hX_diff p hp)
  have hY_diff : ∀ p ∈ Ω, HasFDerivAt Y (fderiv ℝ Y p) p := fun p hp => by
    have hd := hY_fderiv_eq p hp
    rwa [hd.fderiv]
  -- Symmetry and determinant product bound on `Ω`
  have hΩ_det : ∀ p ∈ Ω,
      0 ≤ (fderiv ℝ X p).det ∧ 0 ≤ (fderiv ℝ Y p).det ∧
        (fderiv ℝ X p).det * (fderiv ℝ Y p).det ≤ 1 := by
    intro p hp
    let L : E →L[ℝ] E := fderiv ℝ X p
    have hL : HasFDerivAt X L p := hX_diff p hp
    have hY_eq : fderiv ℝ Y p = (2 : ℝ) • ContinuousLinearMap.id ℝ E - L :=
      (hY_fderiv_eq p hp).fderiv
    -- Symmetry via `second_derivative_symmetric_of_eventually_of_real` on `Θ`
    have hsym : ∀ v w : E, inner ℝ (L v) w = inner ℝ v (L w) := by
      intro v w
      let q₀ : E := (2 : ℝ) • p
      have hhalf_eq : (1 / 2 : ℝ) • q₀ = p := by
        dsimp only [q₀]; rw [smul_smul]; norm_num
      have hprox_comp : prox = X ∘ fun q : E => (1 / 2 : ℝ) • q := by
        ext q; dsimp only [X, Function.comp_apply]; rw [smul_smul]; norm_num
      have hhalf_d : HasFDerivAt (fun q : E => (1 / 2 : ℝ) • q)
          ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E) q₀ :=
        (hasFDerivAt_id q₀).const_smul (1 / 2 : ℝ)
      have hL_q₀ : HasFDerivAt X L ((1 / 2 : ℝ) • q₀) := by rwa [hhalf_eq]
      have hprox_d : HasFDerivAt prox (L.comp ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E)) q₀ := by
        rw [hprox_comp]
        exact hL_q₀.comp q₀ hhalf_d
      have hJprox_d : HasFDerivAt (fun q => J (prox q))
          (J.comp (L.comp ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E))) q₀ :=
        J.hasFDerivAt.comp q₀ hprox_d
      have h2nd := second_derivative_symmetric_of_eventually_of_real
        (Eventually.of_forall hΘ_fderiv) hJprox_d v w
      have h2nd_eval : ∀ a b : E,
          ((J.comp (L.comp ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E))) a) b =
            (1 / 2 : ℝ) * inner ℝ (L a) b := fun a b => by
        change J (L ((1 / 2 : ℝ) • a)) b = (1 / 2 : ℝ) * inner ℝ (L a) b
        rw [L.map_smul, hJ_apply, real_inner_smul_left]
      rw [h2nd_eval v w, h2nd_eval w v] at h2nd
      have hvw : inner ℝ (L v) w = inner ℝ (L w) v := by linarith
      rw [hvw, real_inner_comm (L w) v]
    -- Quadratic form bounds `0 ≤ ⟪L v, v⟫ ≤ 2 ‖v‖²`
    have hquad0 : ∀ v : E, 0 ≤ inner ℝ (L v) v := by
      intro v
      by_cases hv : v = 0
      · subst hv; simp
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hv_ne : ‖v‖ ≠ 0 := hv_pos.ne'
      by_contra hlt
      push Not at hlt
      let ε : ℝ := (-inner ℝ (L v) v) / (2 * ‖v‖ ^ 2)
      have hε : 0 < ε := div_pos (by linarith) (by positivity)
      have ho := Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 hL) hε
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.1 ho
      let t : ℝ := r / (2 * ‖v‖)
      have ht_pos : 0 < t := div_pos hr_pos (by positivity)
      let h : E := t • v
      have hnorm_tv : ‖h‖ = t * ‖v‖ := by
        dsimp only [h]; rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hh_norm : ‖h‖ = r / 2 := by
        rw [hnorm_tv]; dsimp only [t]; field_simp [hv_ne]
      have hh_lt : dist h 0 < r := by rw [dist_zero_right, hh_norm]; linarith
      have hbound := hr hh_lt
      have hinner_err :
          inner ℝ (X (p + h) - X p) v - t * inner ℝ (L v) v ≤ ε * ‖h‖ * ‖v‖ := by
        have heq : inner ℝ (X (p + h) - X p) v - t * inner ℝ (L v) v =
            inner ℝ (X (p + h) - X p - L h) v := by
          simp only [h, map_smul, inner_sub_left, real_inner_smul_left]
        rw [heq]
        calc inner ℝ (X (p + h) - X p - L h) v
            ≤ ‖X (p + h) - X p - L h‖ * ‖v‖ := real_inner_le_norm _ _
          _ ≤ (ε * ‖h‖) * ‖v‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg v)
      have hmono_t : 0 ≤ inner ℝ (X (p + h) - X p) v := by
        have hm := hX_mono (p + h) p
        have hsub : (p + h) - p = t • v := add_sub_cancel_left p h
        rw [hsub, real_inner_smul_right] at hm
        exact nonneg_of_mul_nonneg_right hm ht_pos
      rw [hnorm_tv] at hinner_err
      have hε_mul : ε * (t * ‖v‖) * ‖v‖ = t * ((-inner ℝ (L v) v) / 2) := by
        dsimp only [ε]; field_simp [hv_ne]
      rw [hε_mul] at hinner_err
      have : -t * inner ℝ (L v) v ≤ t * ((-inner ℝ (L v) v) / 2) := by linarith
      have : -inner ℝ (L v) v ≤ (-inner ℝ (L v) v) / 2 :=
        le_of_mul_le_mul_left (by linarith) ht_pos
      linarith
    have hquad2 : ∀ v : E, inner ℝ (L v) v ≤ 2 * ‖v‖ ^ 2 := by
      intro v
      by_cases hv : v = 0
      · subst hv; simp
      have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hv_ne : ‖v‖ ≠ 0 := hv_pos.ne'
      by_contra hgt
      push Not at hgt
      let ε : ℝ := (inner ℝ (L v) v - 2 * ‖v‖ ^ 2) / (2 * ‖v‖ ^ 2)
      have hε : 0 < ε := div_pos (by linarith) (by positivity)
      have ho := Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 hL) hε
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.1 ho
      let t : ℝ := r / (2 * ‖v‖)
      have ht_pos : 0 < t := div_pos hr_pos (by positivity)
      let h : E := t • v
      have hnorm_tv : ‖h‖ = t * ‖v‖ := by
        dsimp only [h]; rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hh_norm : ‖h‖ = r / 2 := by
        rw [hnorm_tv]; dsimp only [t]; field_simp [hv_ne]
      have hh_lt : dist h 0 < r := by rw [dist_zero_right, hh_norm]; linarith
      have hbound := hr hh_lt
      have hinner_err :
          t * inner ℝ (L v) v - inner ℝ (X (p + h) - X p) v ≤ ε * ‖h‖ * ‖v‖ := by
        have heq : t * inner ℝ (L v) v - inner ℝ (X (p + h) - X p) v =
            inner ℝ (-(X (p + h) - X p - L h)) v := by
          simp only [h, map_smul, inner_neg_left, inner_sub_left, real_inner_smul_left]
          ring
        rw [heq]
        calc inner ℝ (-(X (p + h) - X p - L h)) v
            ≤ ‖-(X (p + h) - X p - L h)‖ * ‖v‖ := real_inner_le_norm _ _
          _ = ‖X (p + h) - X p - L h‖ * ‖v‖ := by rw [norm_neg]
          _ ≤ (ε * ‖h‖) * ‖v‖ := mul_le_mul_of_nonneg_right hbound (norm_nonneg v)
      have hup_t : inner ℝ (X (p + h) - X p) v ≤ 2 * t * ‖v‖ ^ 2 := by
        have hu := hX_upper (p + h) p
        have hsub : (p + h) - p = t • v := add_sub_cancel_left p h
        rw [hsub, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at hu
        have hu' : t * inner ℝ (X (p + h) - X p) v ≤ t * (2 * t * ‖v‖ ^ 2) := by linarith
        exact le_of_mul_le_mul_left hu' ht_pos
      rw [hnorm_tv] at hinner_err
      have hε_mul : ε * (t * ‖v‖) * ‖v‖ = t * ((inner ℝ (L v) v - 2 * ‖v‖ ^ 2) / 2) := by
        dsimp only [ε]; field_simp [hv_ne]
      rw [hε_mul] at hinner_err
      have : t * (inner ℝ (L v) v - 2 * ‖v‖ ^ 2) ≤ t * ((inner ℝ (L v) v - 2 * ‖v‖ ^ 2) / 2) := by
        linarith
      have : inner ℝ (L v) v - 2 * ‖v‖ ^ 2 ≤ (inner ℝ (L v) v - 2 * ‖v‖ ^ 2) / 2 :=
        le_of_mul_le_mul_left this ht_pos
      linarith
    rw [hY_eq]
    exact det_mul_two_sub_det_le_one L hsym hquad0 hquad2
  -- Combine both branches via Radon–Nikodym density of `P = πE.map midE`
  let midE : E × E → E := fun z => (1 / 2 : ℝ) • (z.1 + z.2)
  have hmidE_m : Measurable midE := by fun_prop
  let P : Measure E := πE.map midE
  have hP_prob : IsProbabilityMeasure P :=
    ⟨by rw [Measure.map_apply hmidE_m MeasurableSet.univ, preimage_univ, measure_univ]⟩
  let w₀ : E → ℝ := fun p => F₀ (X p) * |(fderiv ℝ X p).det|
  let w₁ : E → ℝ := fun p => F₁ (Y p) * |(fderiv ℝ Y p).det|
  let W₀ : E → ℝ≥0∞ := fun p => ENNReal.ofReal (w₀ p)
  let W₁ : E → ℝ≥0∞ := fun p => ENNReal.ofReal (w₁ p)
  have hw₀_nn : ∀ p, 0 ≤ w₀ p := fun p => mul_nonneg (hF₀_nn _) (abs_nonneg _)
  have hw₁_nn : ∀ p, 0 ≤ w₁ p := fun p => mul_nonneg (hF₁_nn _) (abs_nonneg _)
  have hP_le_W₀ : ∀ S, MeasurableSet S → P S ≤ ∫⁻ p in S, W₀ p ∂volume := fun S hSm =>
    midpoint_map_le_branch hΓ₀0 measurable_fst hF₀_nn mF₀ hπE_fst hX_lip hX_on_Γ₀ hΩm hΩ0
      hX_diff hSm
  have hP_le_W₁ : ∀ S, MeasurableSet S → P S ≤ ∫⁻ p in S, W₁ p ∂volume := fun S hSm =>
    midpoint_map_le_branch hΓ₀0 measurable_snd hF₁_nn mF₁ hπE_snd hY_lip hY_on_Γ₀ hΩm hΩ0
      hY_diff hSm
  have hPac : P ≪ volume := Measure.AbsolutelyContinuous.mk fun S hSm hS0 =>
    nonpos_iff_eq_zero.1 ((hP_le_W₀ S hSm).trans_eq
      (by rw [Measure.restrict_eq_zero.2 hS0, lintegral_zero_measure]))
  have hP_rn_eq : ∀ S, MeasurableSet S → ∫⁻ p in S, P.rnDeriv volume p ∂volume = P S := by
    intro S hSm
    rw [← withDensity_apply _ hSm, Measure.withDensity_rnDeriv_eq P volume hPac]
  have hrn_le_W₀ : P.rnDeriv volume ≤ᵐ[volume] W₀ :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv P volume)
      fun S hSm _ => (hP_rn_eq S hSm).trans_le (hP_le_W₀ S hSm)
  have hrn_le_W₁ : P.rnDeriv volume ≤ᵐ[volume] W₁ :=
    ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv P volume)
      fun S hSm _ => (hP_rn_eq S hSm).trans_le (hP_le_W₁ S hSm)
  have hrn_le_G : P.rnDeriv volume ≤ᵐ[volume] fun p => ENNReal.ofReal (G p) := by
    filter_upwards [hrn_le_W₀, hrn_le_W₁, Measure.rnDeriv_lt_top P volume, hΩ_ae] with
      p hp0 hp1 hptop hpΩ
    let r : ℝ := (P.rnDeriv volume p).toReal
    have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
    have hofReal_r : ENNReal.ofReal r = P.rnDeriv volume p := ENNReal.ofReal_toReal hptop.ne
    have hr_w₀ : r ≤ w₀ p :=
      (ENNReal.ofReal_le_ofReal_iff (hw₀_nn p)).1 (by rwa [hofReal_r])
    have hr_w₁ : r ≤ w₁ p :=
      (ENNReal.ofReal_le_ofReal_iff (hw₁_nn p)).1 (by rwa [hofReal_r])
    obtain ⟨hdetX_nn, hdetY_nn, hdet_prod⟩ := hΩ_det p hpΩ
    have hw₀_eq : w₀ p = F₀ (X p) * (fderiv ℝ X p).det := by
      dsimp only [w₀]; rw [abs_of_nonneg hdetX_nn]
    have hw₁_eq : w₁ p = F₁ (Y p) * (fderiv ℝ Y p).det := by
      dsimp only [w₁]; rw [abs_of_nonneg hdetY_nn]
    have hmid_XY : (1 / 2 : ℝ) • (X p + Y p) = p := by
      dsimp only [Y]
      rw [add_sub_cancel, smul_smul]
      norm_num
    have hr_G : r ≤ G p := by
      calc r
          = Real.sqrt (r * r) := (Real.sqrt_mul_self hr_nn).symm
        _ ≤ Real.sqrt (w₀ p * w₁ p) :=
            Real.sqrt_le_sqrt (mul_le_mul hr_w₀ hr_w₁ hr_nn (hw₀_nn p))
        _ = Real.sqrt ((F₀ (X p) * F₁ (Y p)) * ((fderiv ℝ X p).det * (fderiv ℝ Y p).det)) := by
            rw [hw₀_eq, hw₁_eq]; ring_nf
        _ ≤ Real.sqrt ((F₀ (X p) * F₁ (Y p)) * 1) :=
            Real.sqrt_le_sqrt
              (mul_le_mul_of_nonneg_left hdet_prod (mul_nonneg (hF₀_nn _) (hF₁_nn _)))
        _ = Real.sqrt (F₀ (X p) * F₁ (Y p)) := by rw [mul_one]
        _ ≤ G ((1 / 2 : ℝ) • (X p + Y p)) := hFG (X p) (Y p)
        _ = G p := by rw [hmid_XY]
    rw [← hofReal_r]
    exact ENNReal.ofReal_le_ofReal hr_G
  have hP_le_G : P ≤ (densityLaw g).map eLp := by
    rw [hmap_dens]
    refine Measure.le_iff.2 fun S hSm => ?_
    rw [← hP_rn_eq S hSm, withDensity_apply _ hSm]
    exact setLIntegral_mono_ae (ENNReal.measurable_ofReal.comp (mg.comp eLp.symm.measurable)).aemeasurable
      (hrn_le_G.mono fun _ hp _ => hp)
  -- Pull `P ≤ (densityLaw g).map eLp` back to `Vec k` via `eLp.symm`
  have hpull := Measure.map_mono hP_le_G eLp.symm.measurable
  have hP_pull : P.map eLp.symm = π.map (fun z => (1 / 2 : ℝ) • (z.1 + z.2)) := by
    dsimp only [P, πE]
    rw [Measure.map_map eLp.symm.measurable hmidE_m,
      Measure.map_map (eLp.symm.measurable.comp hmidE_m) eProd.measurable]
    rfl
  have hG_pull : ((densityLaw g).map eLp).map eLp.symm = densityLaw g := by
    rw [Measure.map_map eLp.symm.measurable eLp.measurable, eLp.symm_comp_self, Measure.map_id]
  rwa [hP_pull, hG_pull] at hpull

end CubeMarginal
