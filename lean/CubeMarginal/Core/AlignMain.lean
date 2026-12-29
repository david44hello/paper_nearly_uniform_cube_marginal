-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.AlignLevel
public import CubeMarginal.Core.LevelLimit
public import CubeMarginal.Core.ShearGap
public import CubeMarginal.Core.SkewMain

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

section Sections

variable {d k N m : ℕ} {K : Set (Vec d × Vec k)} {V : Vec d → ℝ} {r : Fin N → ℕ} {l : Fin m → ℕ}
  {A : Sum' (Sum.elim r l) ≃ₗ[ℝ] Vec k}
  {F : (i : Fin N ⊕ Fin m) → Vec d → Set (Vec (Sum.elim r l i))}

private theorem align_reference (r : Fin N → ℕ) (l : Fin m → ℕ) :
    ∀ i, ConvexBody (reference r l i) := by
  rintro (i | j)
  · exact skewMain_cube (r i)
  · exact skewMain_ball (l j)

private theorem align_sections (hP : ProductSections K (Sum.elim r l) A F)
    (hF : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x))
    (hE : ∀ x ∈ openCube d, ∀ j, Ellipsoid (F (.inr j) x)) :
    ∀ x ∈ openCube d, bodyGap (fiberSet K x) =
      (∑ i, bodyGap (F (.inl i) x)) + ∑ j, bodyGap (ball (l j)) := by
  intro x hx
  rw [hP x hx, bodyGap_sections A (B := fun i => F i x) (hF x hx), Fintype.sum_sum_type]
  congr 1
  exact Finset.sum_congr rfl fun j _ => bodyGap_ellipsoid (hE x hx j)

/-- First part of Theorem 9.1 for one body. -/
private theorem align_first {C : ℝ} (hd : 1 ≤ d) (hk : 1 ≤ k) (hK : BodyData K V)
    (hn : nearness (weighted K V) ≠ ⊤) (htr : TransferConclusion C K V (weighted K V))
    (hP : ProductSections K (Sum.elim r l) A F)
    (hF : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x))
    (hE : ∀ x ∈ openCube d, ∀ j, Ellipsoid (F (.inr j) x)) :
    Delta (weighted K V) / 2 + ∫ x, ∑ i, bodyGap (F (.inl i) x) ∂baseLaw (weighted K V) ≤
      jointGap (weighted K V) - ∑ j, bodyGap (ball (l j)) := by
  obtain ⟨hs1, hs2, hs3, -⟩ := weighted_spec hd hk hK
  obtain ⟨b, hb, hb1, hbase⟩ := skewMain_base hd hk hK (u := logRatio (weighted K V))
    (fun _ _ => rfl)
  obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = baseLaw (weighted K V) := ⟨_, rfl⟩
  rw [← hρ] at hbase
  have hreal : ρ.real univ = 1 := by
    have h1 := hbase fun _ => 1
    simp only [mul_one] at h1
    rw [hb1, integral_const, smul_eq_mul, mul_one] at h1
    exact h1
  have hfin : IsFiniteMeasure ρ := by
    refine ⟨lt_top_iff_ne_top.mpr fun h => ?_⟩
    rw [Measure.real, h, ENNReal.toReal_top] at hreal
    exact zero_ne_one hreal
  have hopen : MeasurableSet (openCube d) := (skewMain_open d 1).measurableSet
  have hae : ∀ᵐ x ∂ρ, x ∈ openCube d := by
    have h1 := hbase ((openCube d)ᶜ.indicator fun _ => 1)
    rw [integral_indicator_const _ hopen.compl] at h1
    have h2 : (∫ x, Real.exp (logRatio (weighted K V) x) *
        (openCube d)ᶜ.indicator (fun _ => (1 : ℝ)) x ∂cubeProb d) = 0 := by
      refine integral_eq_zero_of_ae ((skewMain_ae d).mono fun x hx => ?_)
      simp only [Pi.zero_apply]
      rw [indicator_of_notMem (notMem_compl_iff.mpr hx), mul_zero]
    rw [h2, mul_zero, smul_eq_mul, mul_one] at h1
    exact ae_iff.mpr ((measureReal_eq_zero_iff).mp h1)
  have hgap := align_sections hP hF hE
  have hint : Integrable (fun x => bodyGap (fiberSet K x)) ρ := by
    have h1 := (finite_integrals hd hk hs1 hs2 hn).2.2.2.2.2.2.2.2.2.2
    rw [← hρ] at h1
    refine h1.congr (hae.mono fun x hx => ?_)
    simp only [bodyGap]
    rw [(hs3 x hx).2]
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ j, bodyGap (ball (l j)) := ⟨_, rfl⟩
  have hint' : Integrable (fun x => ∑ i, bodyGap (F (.inl i) x)) ρ := by
    refine (hint.sub (integrable_const B)).congr (hae.mono fun x hx => ?_)
    simp only [Pi.sub_apply]
    rw [hgap x hx, hB, add_sub_cancel_right]
  have hsum : (∫ x, bodyGap (fiberSet K x) ∂ρ) = (∫ x, ∑ i, bodyGap (F (.inl i) x) ∂ρ) + B := by
    calc _ = ∫ x, ((∑ i, bodyGap (F (.inl i) x)) + B) ∂ρ :=
          integral_congr_ae (hae.mono fun x hx => by simp only; rw [hgap x hx, hB])
      _ = _ := by rw [integral_add hint' (integrable_const B), integral_const, hreal, one_smul]
  have h1 := htr.transfer
  rw [← hρ, hsum] at h1
  rw [← hρ, ← hB]
  linarith

/-- An inequality between continuous functions that holds almost everywhere on the cube holds
on the open cube. -/
private theorem align_everywhere {f g : Vec d → ℝ} (hf : ContinuousOn f (openCube d))
    (hg : ContinuousOn g (openCube d)) (h : ∀ᵐ x ∂cubeProb d, f x ≤ g x) :
    ∀ x ∈ openCube d, f x ≤ g x := by
  have ho : IsOpen (openCube d ∩ {x | g x < f x}) := by
    have h1 := (hf.sub hg).isOpen_inter_preimage (skewMain_open d 1) (isOpen_Ioi (a := (0 : ℝ)))
    have h2 : openCube d ∩ {x | g x < f x} = box d 1 ∩ (f - g) ⁻¹' Ioi 0 := by
      ext x
      simp only [mem_inter_iff, mem_setOf_eq, mem_preimage, mem_Ioi, Pi.sub_apply, sub_pos]
      rfl
    rw [h2]; exact h1
  have h0 : ∀ᵐ x ∂volume.restrict (cube d), f x ≤ g x := (cubeProb_ac d).ae_le h
  have hz : volume (openCube d ∩ {x | g x < f x}) = 0 := by
    rw [ae_iff, Measure.restrict_apply₀' (measurableSet_cube d).nullMeasurableSet] at h0
    have hsub : openCube d ∩ {x | g x < f x} ⊆ {x | ¬f x ≤ g x} ∩ cube d :=
      fun x hx => ⟨not_le.mpr hx.2, openCube_subset_cube d hx.1⟩
    exact measure_mono_null hsub h0
  have he := (ho.measure_eq_zero_iff volume).mp hz
  intro x hx
  by_contra hn
  have : x ∈ openCube d ∩ {x | g x < f x} := ⟨hx, not_le.mp hn⟩
  rw [he] at this
  exact this

end Sections

/-- The stability estimate for one body with a larger cube. -/
private theorem align_level_bound (h : Theorem12) (r₀ : ℕ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧
    ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧
    ∀ (d k : ℕ), 1 ≤ d → 1 ≤ k → ∀ (K : Set (Vec d × Vec k)) (V : Vec d → ℝ), BodyData K V →
    ∀ (N m : ℕ) (r : Fin N → ℕ) (l : Fin m → ℕ) (A : Sum' (Sum.elim r l) ≃ₗ[ℝ] Vec k)
      (F : (i : Fin N ⊕ Fin m) → Vec d → Set (Vec (Sum.elim r l i))) (ρ ε : ℝ) (u : Vec d → ℝ),
      (∀ i, r i ≤ r₀) → ProductSections K (Sum.elim r l) A F → (∀ i, MovingBody ρ (F i)) →
      (∀ j, ∀ x ∈ box d ρ, Ellipsoid (F (.inr j) x)) → EvenProfile u ε ρ →
      ConcaveOn ℝ (box d ρ) (fun x => u x - ∑ i, volLog (F i) x) →
      (∀ x ∈ openCube d, u x = logRatio (weighted K V) x) →
      deltaOf u = Delta (weighted K V) → ε ≤ ε₀ →
      (∀ x ∈ openCube d, ∀ i, boxDist (F (.inl i) x) ≤ a * bodyGap (F (.inl i) x)) →
      Delta (weighted K V) / 4 ≤ jointGap (weighted K V) - ∑ j, bodyGap (ball (l j)) ∧
      c * distImages (weighted K V) (Sum.elim r l) (reference r l) ≤
        jointGap (weighted K V) - ∑ j, bodyGap (ball (l j)) := by
  obtain ⟨ε₁, C₁, hε₁, -, -, ht⟩ := h
  obtain ⟨ε₂, M, hε₂, hM, hexp⟩ := base_exp 1 zero_le_one 0
  obtain ⟨ε₃, hε₃, hal⟩ := align_level r₀
  refine ⟨min (min ε₁ ε₂) (min ε₃ (1 / 2)), by positivity, fun a ha => ?_⟩
  obtain ⟨C, hC, halign⟩ := hal a ha
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = min (1 / 4) (1 / (2 * M)) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q ≤ 1 / 4 := by rw [hq]; exact min_le_left _ _
  have hq2 : q ≤ 1 / (2 * M) := by rw [hq]; exact min_le_right _ _
  refine ⟨q / C, by positivity, ?_⟩
  intro d k hd hk K V hK N m r l A F ρ ε u hr hP hF hE hu hrest hlog hdelta hε hbox
  have e1 : ε ≤ ε₁ := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e2 : ε ≤ ε₂ := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e3 : ε ≤ ε₃ := hε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : ε ≤ 1 / 2 := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsub := skewMain_open_subset (d := d) hu.one_lt
  have hnear : nearness (weighted K V) ≤ (ε₁ : EReal) := by
    unfold nearness
    refine iSup_le fun x => iSup_le fun hx => ?_
    have hlow := hu.lower x (hsub hx)
    rw [hlog x hx] at hlow
    exact EReal.coe_le_coe_iff.mpr (by linarith)
  have htr := ht d k hd hk K V hK hnear
  have hD : 0 ≤ deltaOf u := hdelta.symm ▸ htr.delta_nonneg
  have hbody : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x) := fun x hx i => (hF i).body x (hsub hx)
  have hell : ∀ x ∈ openCube d, ∀ j, Ellipsoid (F (.inr j) x) := fun x hx j => hE j x (hsub hx)
  have hgap := align_sections hP hbody hell
  obtain ⟨B, hB⟩ : ∃ B, B = ∑ j, bodyGap (ball (l j)) := ⟨_, rfl⟩
  rw [← hB]
  -- the sum of the gaps
  obtain ⟨W, hW⟩ : ∃ W : Vec d → ℝ, W = fun x => ∑ i, bodyGap (F (.inl i) x) := ⟨_, rfl⟩
  have hcw (i : Fin N) : ContinuousOn (fun x => bodyGap (F (.inl i) x)) (box d ρ) :=
    (box_continuous hu.one_lt (hF (.inl i))).2
  have hcW : ContinuousOn W (box d ρ) := by rw [hW]; exact skewMain_sum_cont hcw
  have hcv : ContinuousOn (fun x => Real.exp (u x)) (box d ρ) := hu.continuousOn.rexp
  have hiW : Integrable W (cubeProb d) := skewMain_integrable hu.one_lt hcW
  have hiv : Integrable (fun x => Real.exp (u x)) (cubeProb d) := skewMain_integrable hu.one_lt hcv
  have hivW : Integrable (fun x => Real.exp (u x) * W x) (cubeProb d) :=
    skewMain_integrable hu.one_lt (hcv.mul hcW)
  have hWn : ∀ x ∈ openCube d, 0 ≤ W x := fun x hx => by
    rw [hW]
    refine Finset.sum_nonneg fun i _ => ?_
    exact nonneg_of_mul_nonneg_right ((boxDist_nonneg _).trans (hbox x hx i)) ha
  have hWsum : (∫ x, W x ∂cubeProb d) = ∑ i, ∫ x, bodyGap (F (.inl i) x) ∂cubeProb d := by
    rw [hW]
    exact integral_finsetSum _ fun i _ => skewMain_integrable hu.one_lt (hcw i)
  have hW0 : 0 ≤ ∫ x, W x ∂cubeProb d := integral_nonneg_of_ae ((skewMain_ae d).mono hWn)
  -- the weight
  obtain ⟨b, hb, hb1, hbase⟩ := skewMain_base hd hk hK hlog
  have hZ : (∫ x, Real.exp (u x) ∂cubeProb d) ≤ M := by
    have hm := hexp d u ε ρ hu e2
    simp only [pow_zero, one_mul, mul_one] at hm
    refine le_trans (integral_mono hiv (skewMain_integrable hu.one_lt
      (hu.continuousOn.sup continuousOn_const).rexp) fun x => ?_) hm
    exact Real.exp_le_exp.mpr (le_max_left _ _)
  have hbM : 1 / M ≤ b := by
    rw [div_le_iff₀ hM]
    calc (1 : ℝ) = b * ∫ x, Real.exp (u x) ∂cubeProb d := hb1.symm
      _ ≤ b * M := mul_le_mul_of_nonneg_left hZ hb.le
  have hhalf : 1 / 2 * (∫ x, W x ∂cubeProb d) ≤ ∫ x, Real.exp (u x) * W x ∂cubeProb d := by
    rw [← integral_const_mul]
    refine integral_mono_ae (hiW.const_mul _) hivW ((skewMain_ae d).mono fun x hx => ?_)
    have h1 := hu.lower x (hsub hx)
    have h2 : 1 / 2 ≤ Real.exp (u x) := by linarith [Real.add_one_le_exp (u x)]
    exact mul_le_mul_of_nonneg_right h2 (hWn x hx)
  have heq : (∫ x, bodyGap (fiberSet K x) ∂baseLaw (weighted K V)) =
      b * (∫ x, Real.exp (u x) * W x ∂cubeProb d) + B := by
    rw [hbase]
    have h1 : (∫ x, Real.exp (u x) * bodyGap (fiberSet K x) ∂cubeProb d) =
        ∫ x, (Real.exp (u x) * W x + Real.exp (u x) * B) ∂cubeProb d := by
      refine integral_congr_ae ((skewMain_ae d).mono fun x hx => ?_)
      simp only
      rw [hgap x hx, hW, hB, mul_add]
    rw [h1, integral_add hivW (hiv.mul_const B), integral_mul_const, mul_add, ← mul_assoc b _ B,
      hb1, one_mul]
  have htrans := htr.transfer
  rw [heq, ← hdelta] at htrans
  have hmain : deltaOf u / 2 + 1 / (2 * M) * (∫ x, W x ∂cubeProb d) ≤
      jointGap (weighted K V) - B := by
    have h1 : 1 / M * (1 / 2 * ∫ x, W x ∂cubeProb d) ≤
        b * ∫ x, Real.exp (u x) * W x ∂cubeProb d :=
      mul_le_mul hbM hhalf (by positivity) hb.le
    have h2 : 1 / (2 * M) * (∫ x, W x ∂cubeProb d) = 1 / M * (1 / 2 * ∫ x, W x ∂cubeProb d) := by
      field_simp
    rw [h2]
    linarith
  have hdist := halign d k hd hk K V hK N m r l A F ρ ε u (fun i x => bodyGap (F (.inl i) x)) hr hP
    hF hE hu hrest hlog e3 (fun i => skewMain_integrable hu.one_lt (hcw i))
    ((skewMain_ae d).mono fun x hx i => hbox x hx i)
  rw [← hWsum] at hdist
  have h2M : 0 ≤ 1 / (2 * M) * ∫ x, W x ∂cubeProb d := by positivity
  refine ⟨by rw [← hdelta]; linarith, ?_⟩
  calc _ ≤ q / C * (C * (deltaOf u + ∫ x, W x ∂cubeProb d)) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
    _ = q * deltaOf u + q * ∫ x, W x ∂cubeProb d := by field_simp
    _ ≤ 1 / 4 * deltaOf u + 1 / (2 * M) * ∫ x, W x ∂cubeProb d :=
        add_le_add (mul_le_mul_of_nonneg_right hq1 hD) (mul_le_mul_of_nonneg_right hq2 hW0)
    _ ≤ _ := by linarith

/-- The equality case for a constant weight on a sheared product. -/
private theorem align_shear {d k N m : ℕ} {K : Set (Vec d × Vec k)} {V : Vec d → ℝ}
    {r : Fin N → ℕ} {l : Fin m → ℕ} {A : Sum' (Sum.elim r l) ≃ₗ[ℝ] Vec k}
    {F : (i : Fin N ⊕ Fin m) → Vec d → Set (Vec (Sum.elim r l i))} {a : ℝ} (ha : 0 < a)
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hK : BodyData K V) (hP : ProductSections K (Sum.elim r l) A F)
    (hF : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x))
    (hE : ∀ x ∈ openCube d, ∀ j, Ellipsoid (F (.inr j) x))
    (hbox : ∀ x ∈ openCube d, ∀ i, boxDist (F (.inl i) x) ≤ a * bodyGap (F (.inl i) x))
    (hV : ∃ c : ℝ, ∀ x ∈ openCube d, V x = c) (hS : ShearProduct K) :
    jointGap (weighted K V) = ∑ j, bodyGap (ball (l j)) ↔
      ∀ x ∈ openCube d, ∀ i, Parallelepiped (F (.inl i) x) := by
  obtain ⟨hjoint, htrans⟩ := shear_gap hd hk hK hP hF hV hS
  have hz := skewMain_zero d
  have he : (∑ j, bodyGap (F (.inr j) 0)) = ∑ j, bodyGap (ball (l j)) :=
    Finset.sum_congr rfl (fun j _ => bodyGap_ellipsoid (hE 0 hz j))
  rw [Fintype.sum_sum_type, he] at hjoint
  constructor
  · intro hgap
    have hn (i : Fin N) : 0 ≤ bodyGap (F (.inl i) 0) :=
      nonneg_of_mul_nonneg_right ((boxDist_nonneg _).trans (hbox 0 hz i)) ha
    have hsum : (∑ i, bodyGap (F (.inl i) 0)) = 0 := by linarith only [hjoint, hgap]
    intro x hx i
    have hi : bodyGap (F (.inl i) 0) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hn i).mp hsum i (Finset.mem_univ i)
    refine (boxDist_eq_zero_iff (hF x hx (.inl i))).mp ?_
    obtain ⟨b, hb⟩ := htrans x hx (.inl i)
    have h1 : bodyGap (F (.inl i) x) = 0 := by
      rw [hb, ← hi]
      exact bodyGap_image (LinearEquiv.refl ℝ _) b (hF 0 hz (.inl i))
    refine le_antisymm ?_ (boxDist_nonneg _)
    have h2 := hbox x hx i
    rwa [h1, mul_zero] at h2
  · intro hpar
    have hzero : (∑ i, bodyGap (F (.inl i) 0)) = 0 :=
      Finset.sum_eq_zero fun i _ => bodyGap_parallelepiped (hpar 0 hz i)
    rw [hjoint, hzero, zero_add]

/-- Theorem 9.1 from Theorem 1.2. -/
theorem alignment_of_transfer (h : Theorem12) : Theorem91 := by
  refine ⟨fun r₀ _ => ?_, ?_⟩
  · obtain ⟨ε₁, hε₁, hlevel⟩ := align_level_bound h r₀
    obtain ⟨ε₂, C, hε₂, -, -, htransfer⟩ := h
    obtain ⟨ε₀, hε₀⟩ : ∃ ε₀, ε₀ = min (ε₁ / 2) ε₂ := ⟨_, rfl⟩
    have hε₀0 : 0 < ε₀ := by rw [hε₀]; positivity
    have hle₂ : ε₀ ≤ ε₂ := by rw [hε₀]; exact min_le_right _ _
    have hle₁ : ε₀ ≤ ε₁ / 2 := by rw [hε₀]; exact min_le_left _ _
    refine ⟨ε₀, hε₀0, ?_, ?_⟩
    · intro d k hd hk K V hK hnear N m r l A F _ _ hP hF
      have hbody : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x) := by
        rintro x hx (i | j)
        · exact (hF x hx).1 i
        · exact skewMain_ellipsoid ((hF x hx).2 j)
      exact align_first hd hk hK (skewMain_near hnear).1
        (htransfer d k hd hk K V hK (hnear.trans (EReal.coe_le_coe_iff.mpr hle₂))) hP hbody
        fun x hx => (hF x hx).2
    · intro a ha
      obtain ⟨c, hc, hlev⟩ := hlevel a ha
      refine ⟨c, hc, ?_⟩
      intro d k hd hk K V hK hnear N m r l A F hr _ hP hF _ hbox
      obtain ⟨hf, hnear'⟩ := skewMain_near hnear
      have hbody : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x) := by
        rintro x hx (i | j)
        · exact (hF x hx).1 i
        · exact skewMain_ellipsoid ((hF x hx).2 j)
      have hell : ∀ x ∈ openCube d, ∀ j, Ellipsoid (F (.inr j) x) := fun x hx => (hF x hx).2
      have htr := htransfer d k hd hk K V hK (hnear.trans (EReal.coe_le_coe_iff.mpr hle₂))
      obtain ⟨e, he, hdata⟩ := level_data hd hk hK hf hP hbody
      obtain ⟨hD, hJ, hdist⟩ := level_limit hd hk hK hf
      -- the hypothesis on the factors holds everywhere on the open cube
      have hbox' : ∀ x ∈ openCube d, ∀ i, boxDist (F (.inl i) x) ≤ a * bodyGap (F (.inl i) x) := by
        intro x hx i
        obtain ⟨-, -, hmove, -⟩ := hdata (1 / 2) (by norm_num) (by norm_num)
        have h2 : (1 : ℝ) < (1 / 2 : ℝ)⁻¹ := by norm_num
        obtain ⟨g1, g2⟩ := box_continuous h2 (hmove (.inl i))
        have hmaps : MapsTo (fun y : Vec d => (2 : ℝ) • y) (openCube d) (box d (1 / 2 : ℝ)⁻¹) := by
          intro y hy j
          have h3 := hy j
          simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_two]
          norm_num
          exact h3
        have hs : Continuous (fun y : Vec d => (2 : ℝ) • y) := continuous_const_smul 2
        have hh (y : Vec d) : (1 / 2 : ℝ) • (2 : ℝ) • y = y := by
          rw [smul_smul]; norm_num
        have c1 : ContinuousOn (fun y => boxDist (F (.inl i) y)) (openCube d) := by
          have := g1.comp hs.continuousOn hmaps
          simpa only [Function.comp_def, hh] using this
        have c2 : ContinuousOn (fun y => bodyGap (F (.inl i) y)) (openCube d) := by
          have := g2.comp hs.continuousOn hmaps
          simpa only [Function.comp_def, hh] using this
        exact align_everywhere c1 (continuousOn_const.mul c2) (hbox.mono fun y hy => hy i) x hx
      have hsmall : (nearness (weighted K V)).toReal < ε₁ := by linarith
      have hpos : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t := mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
      have hlt : ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 := self_mem_nhdsWithin
      have hε : ∀ᶠ t : ℝ in 𝓝[<] 1, e t < ε₁ := he.eventually (Iio_mem_nhds hsmall)
      have hev : ∀ᶠ t : ℝ in 𝓝[<] 1,
          Delta (weighted (shrink t K) fun x => V (t • x)) / 4 ≤
            jointGap (weighted (shrink t K) fun x => V (t • x)) - ∑ j, bodyGap (ball (l j)) ∧
          c * distImages (weighted (shrink t K) fun x => V (t • x)) (Sum.elim r l) (reference r l) ≤
            jointGap (weighted (shrink t K) fun x => V (t • x)) - ∑ j, bodyGap (ball (l j)) := by
        filter_upwards [hpos, hlt, hε] with t ht ht' het
        obtain ⟨hKt, hPt, hFt, u, hu, hrest, hlog, hdelta⟩ := hdata t ht ht'
        have hmem {x : Vec d} (hx : x ∈ box d t⁻¹) : t • x ∈ openCube d := skewMain_smul ht hx
        exact hlev d k hd hk (shrink t K) (fun x => V (t • x)) hKt N m r l A
          (fun i x => F i (t • x)) t⁻¹ (e t) u (fun i => (hr i).2) hPt hFt
          (fun j x hx => hell (t • x) (hmem hx) j) hu hrest hlog hdelta het.le
          fun x hx i => hbox' (t • x) (hmem (skewMain_open_subset hu.one_lt hx)) i
      have hlim : Delta (weighted K V) / 4 ≤ jointGap (weighted K V) - ∑ j, bodyGap (ball (l j)) ∧
          c * distImages (weighted K V) (Sum.elim r l) (reference r l) ≤
            jointGap (weighted K V) - ∑ j, bodyGap (ball (l j)) :=
        skewMain_pass (D := fun t => Delta (weighted (shrink t K) fun x => V (t • x)))
          (J := fun t => jointGap (weighted (shrink t K) fun x => V (t • x)))
          (Y := fun t => distImages (weighted (shrink t K) fun x => V (t • x)) (Sum.elim r l)
            (reference r l)) (R := ∑ j, bodyGap (ball (l j))) hc hD hJ
          (hdist (Fin N ⊕ Fin m) (Sum.elim r l) (reference r l) (align_reference r l)) hev
      refine ⟨hlim.2, ?_, ?_⟩
      · intro heq
        have hzero : Delta (weighted K V) = 0 := by linarith only [htr.delta_nonneg, hlim.1, heq]
        obtain ⟨hV, hS⟩ := htr.delta_zero.mp hzero
        exact ⟨hV, hS, (align_shear ha hd hk hK hP hbody hell hbox' hV hS).mp heq⟩
      · rintro ⟨hV, hS, hpar⟩
        exact (align_shear ha hd hk hK hP hbody hell hbox' hV hS).mpr hpar
  · intro d k _ _ N m r l _ _ T
    rw [jointGap_image T (align_reference r l), Fintype.sum_sum_type]
    have h1 : (∑ i : Fin N, bodyGap (reference r l (.inl i))) = 0 :=
      Finset.sum_eq_zero fun i _ => bodyGap_cube (r i)
    rw [h1, zero_add]
    rfl

end CubeMarginal
