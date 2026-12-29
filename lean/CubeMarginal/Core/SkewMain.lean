-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.SkewPlane
public import CubeMarginal.Core.PlanarExcess
public import CubeMarginal.Core.AlignLevel
public import CubeMarginal.Core.LevelLimit
public import CubeMarginal.Core.ShearGap

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

lemma skewMain_open (d : ℕ) (r : ℝ) : IsOpen (box d r) := by
  simp only [box, setOf_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_apply i).abs continuous_const

lemma skewMain_zero (d : ℕ) : (0 : Vec d) ∈ openCube d := by
  simp [openCube]

lemma skewMain_subset {d : ℕ} {r : ℝ} (hr : 1 < r) :
    cube d ⊆ box d r := by
  intro x hx i
  exact lt_of_le_of_lt (hx i) hr

lemma skewMain_open_subset {d : ℕ} {r : ℝ} (hr : 1 < r) :
    openCube d ⊆ box d r := by
  intro x hx i
  exact lt_trans (hx i) hr

lemma skewMain_ae (d : ℕ) : ∀ᵐ x ∂cubeProb d, x ∈ openCube d := by
  obtain ⟨p, C, _, _, _, h⟩ := exists_chordLaw
  obtain ⟨π, hπ⟩ := h d
  have ha : ∀ᵐ z ∂π, z.1 ∈ openCube d := by
    filter_upwards [hπ.chord] with z hz
    simpa using hz 0 (by norm_num)
  have hm : MeasurableSet (openCube d) := (skewMain_open d 1).measurableSet
  rw [← hπ.fst, ae_iff]
  change (π.map Prod.fst) (openCube d)ᶜ = 0
  rw [Measure.map_apply measurable_fst hm.compl]
  exact ae_iff.mp ha

lemma skewMain_cube (d : ℕ) : ConvexBody (cube d) := by
  have he : cube d = Icc (fun _ : Fin d => (-1 : ℝ)) (fun _ => (1 : ℝ)) := by
    ext x
    simp [cube, mem_Icc, Pi.le_def, abs_le, forall_and]
  refine ⟨?_, ?_, 0, ?_⟩
  · rw [he]
    exact isCompact_Icc
  · rw [he]
    exact convex_Icc _ _
  · have hs : box d 1 ⊆ cube d := by
      intro x hx i
      exact (hx i).le
    exact interior_maximal hs (skewMain_open d 1) (skewMain_zero d)

lemma skewMain_integrable {d : ℕ} {r : ℝ} {f : Vec d → ℝ}
    (hr : 1 < r) (hf : ContinuousOn f (box d r)) :
    Integrable f (cubeProb d) := by
  have hi : IntegrableOn f (cube d) :=
    (hf.mono (skewMain_subset hr)).integrableOn_compact (skewMain_cube d).compact
  unfold cubeProb
  exact hi.smul_measure (by simp)

lemma skewMain_ball (n : ℕ) : ConvexBody (ball n) := by
  have hc : Continuous (fun x : Vec n => sqNorm x) := by
    unfold sqNorm
    fun_prop
  refine ⟨?_, ?_, 0, ?_⟩
  · apply (skewMain_cube n).compact.of_isClosed_subset
    · exact isClosed_le hc continuous_const
    · intro x hx i
      change sqNorm x ≤ 1 at hx
      have hi : x i ^ 2 ≤ sqNorm x := by
        unfold sqNorm
        exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      nlinarith [sq_abs (x i)]
  · intro x hx y hy a b ha hb hab
    change sqNorm x ≤ 1 at hx
    change sqNorm y ≤ 1 at hy
    change sqNorm (a • x + b • y) ≤ 1
    calc
      sqNorm (a • x + b • y) ≤ ∑ i, (a * x i ^ 2 + b * y i ^ 2) := by
        unfold sqNorm
        apply Finset.sum_le_sum
        intro i _
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc
          (a * x i + b * y i) ^ 2 =
              (a + b) * (a * x i ^ 2 + b * y i ^ 2) -
                a * b * (x i - y i) ^ 2 := by ring
          _ ≤ a * x i ^ 2 + b * y i ^ 2 := by
            rw [hab, one_mul]
            exact sub_le_self _ (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
      _ = a * sqNorm x + b * sqNorm y := by
        simp only [sqNorm, Finset.sum_add_distrib, Finset.mul_sum]
      _ ≤ 1 := by
        linarith [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb]
  · have hs : {x : Vec n | sqNorm x < 1} ⊆ ball n := by
      intro x hx
      change sqNorm x < 1 at hx
      change sqNorm x ≤ 1
      exact hx.le
    apply interior_maximal hs (isOpen_lt hc continuous_const)
    simp [sqNorm]

lemma skewMain_ellipsoid {n : ℕ} {B : Set (Vec n)} (h : Ellipsoid B) :
    ConvexBody B := by
  obtain ⟨T, c, rfl⟩ := h
  have hT : Continuous (fun x => T x) := T.toLinearMap.continuous_of_finiteDimensional
  have hS : Continuous (fun x => T.symm x) :=
    T.symm.toLinearMap.continuous_of_finiteDimensional
  have hb := skewMain_ball n
  refine ⟨hb.compact.image (hT.add continuous_const), ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb' hab
    refine ⟨a • x + b • y, hb.convex hx hy ha hb' hab, ?_⟩
    simp only [map_add, map_smul, smul_add]
    rw [add_add_add_comm, ← add_smul, hab, one_smul]
  · obtain ⟨x, hx⟩ := hb.interior_nonempty
    let U := (fun y => T.symm (y - c)) ⁻¹' interior (ball n)
    have ho : IsOpen U :=
      isOpen_interior.preimage (hS.comp (continuous_id.sub continuous_const))
    have hs : U ⊆ (fun y => T y + c) '' ball n := by
      intro y hy
      exact ⟨T.symm (y - c), interior_subset hy, by simp⟩
    refine ⟨T x + c, interior_maximal hs ho ?_⟩
    simpa [U] using hx

private lemma skewMain_reference {N m : ℕ} (l : Fin m → ℕ) :
    ∀ i, ConvexBody (reference (fun _ : Fin N => 2) l i) := by
  rintro (i | j)
  · exact skewMain_cube 2
  · exact skewMain_ball (l j)

lemma skewMain_smul {d : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Vec d} (hx : x ∈ box d t⁻¹) : t • x ∈ openCube d := by
  intro i
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht]
  calc
    t * |x i| < t * t⁻¹ := mul_lt_mul_of_pos_left (hx i) ht
    _ = 1 := mul_inv_cancel₀ ht.ne'

lemma skewMain_sum_cont {d N : ℕ} {s : Set (Vec d)}
    {f : Fin N → Vec d → ℝ} (hf : ∀ i, ContinuousOn (f i) s) :
    ContinuousOn (fun x => ∑ i, f i x) s := by
  classical
  have aux : ∀ a : Finset (Fin N), ContinuousOn (fun x => ∑ i ∈ a, f i x) s := by
    intro a
    induction a using Finset.induction_on with
    | empty => simpa using (continuousOn_const : ContinuousOn (fun _ : Vec d => (0 : ℝ)) s)
    | @insert i a hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hf i).add ih
  exact aux Finset.univ

private lemma skewMain_skew_cont {d : ℕ} {r : ℝ} {F : Vec d → Set (Vec 2)}
    (hr : 1 < r) (h : MovingBody r F) :
    ContinuousOn (fun x => skew (F x)) (box d r) := by
  let D : Vec 2 × Vec 2 → Vec 2 := fun z => (1 / 2 : ℝ) • (z.1 - z.2)
  let H : Vec d → Set (Vec 2) := fun x => D '' (F x ×ˢ F x)
  have hD : Continuous D := by
    unfold D
    fun_prop
  have heq : ∀ x, H x = (1 / 2 : ℝ) • (F x - F x) := by
    intro x
    ext w
    constructor
    · rintro ⟨⟨y, z⟩, hyz, rfl⟩
      exact ⟨y - z, ⟨y, hyz.1, z, hyz.2, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, z, hz, rfl⟩, rfl⟩
      exact ⟨(y, z), ⟨hy, hz⟩, rfl⟩
  have hmove : ∀ a ∈ box d r, ∀ b ∈ box d r, ∀ t ∈ Icc (0 : ℝ) 1,
      ∀ y ∈ H a, ∀ z ∈ H b, (1 - t) • y + t • z ∈ H ((1 - t) • a + t • b) := by
    rintro a ha b hb t ht _ ⟨⟨y₁, y₂⟩, hy, rfl⟩ _ ⟨⟨z₁, z₂⟩, hz, rfl⟩
    refine ⟨((1 - t) • y₁ + t • z₁, (1 - t) • y₂ + t • z₂),
      ⟨h.moving a ha b hb t ht y₁ hy.1 z₁ hz.1,
        h.moving a ha b hb t ht y₂ hy.2 z₂ hz.2⟩, ?_⟩
    ext i
    simp only [D, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hneg : ∀ x ∈ box d r, ∀ y ∈ H x, -y ∈ H (-x) := by
    rintro x hx _ ⟨⟨y, z⟩, hyz, rfl⟩
    refine ⟨(-y, -z), ⟨(h.symm x hx y).mp hyz.1, (h.symm x hx z).mp hyz.2⟩, ?_⟩
    ext i
    simp only [D, Pi.smul_apply, Pi.neg_apply, Pi.sub_apply, smul_eq_mul]
    ring
  have hH : MovingBody r H := by
    refine ⟨?_, hmove, ?_⟩
    · intro x hx
      have hb := h.body x hx
      refine ⟨(hb.compact.prod hb.compact).image hD, ?_, ?_⟩
      · intro y hy z hz a b ha hb' hab
        have hm := hmove x hx x hx b ⟨hb', by linarith⟩ y hy z hz
        rw [show 1 - b = a by linarith, ← add_smul, hab, one_smul] at hm
        exact hm
      · obtain ⟨z, hz⟩ := hb.interior_nonempty
        let U := (fun w : Vec 2 => (2 : ℝ) • w + z) ⁻¹' interior (F x)
        have ho : IsOpen U := isOpen_interior.preimage (by fun_prop)
        have hs : U ⊆ H x := by
          intro w hw
          refine ⟨((2 : ℝ) • w + z, z), ⟨interior_subset hw, interior_subset hz⟩, ?_⟩
          ext i
          simp only [D, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
          ring
        refine ⟨0, interior_maximal hs ho ?_⟩
        simpa [U] using hz
    · intro x hx y
      constructor
      · exact hneg x hx y
      · intro hy
        have hx' : -x ∈ box d r := by
          intro i
          simpa using hx i
        simpa using hneg (-x) hx' (-y) hy
  have hvol : ∀ {G : Vec d → Set (Vec 2)}, MovingBody r G →
      ContinuousOn (fun x => volume.real (G x)) (box d r) := by
    intro G hG
    have hc := (moving_facts hr hG).2.1
    apply (Real.continuous_exp.comp_continuousOn hc).congr
    intro x hx
    exact (Real.exp_log (unif_facts (hG.body x hx)).1).symm
  have hc := ((hvol hH).div (hvol h)
    (fun x hx => (unif_facts (h.body x hx)).1.ne')).sub
      (continuousOn_const : ContinuousOn (fun _ : Vec d => (1 : ℝ)) (box d r))
  apply hc.congr
  intro x _
  change skew (F x) = volume.real (H x) / volume.real (F x) - 1
  rw [heq, skew]

lemma skewMain_base {d k : ℕ} {K : Set (Vec d × Vec k)} {V : Vec d → ℝ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (h : BodyData K V) {u : Vec d → ℝ}
    (hu : ∀ x ∈ openCube d, u x = logRatio (weighted K V) x) :
    ∃ b : ℝ, 0 < b ∧ b * (∫ x, Real.exp (u x) ∂cubeProb d) = 1 ∧
      ∀ f : Vec d → ℝ, (∫ x, f x ∂baseLaw (weighted K V)) =
        b * ∫ x, Real.exp (u x) * f x ∂cubeProb d := by
  let p := weighted K V
  obtain ⟨hp, hb, _⟩ := weighted_spec hd hk h
  have hi : Integrable p := by
    by_contra hn
    have hm : (∫ z, p z) = 1 := hp.mass
    rw [integral_undef hn] at hm
    norm_num at hm
  have hm : Measurable (marginal p) := by
    unfold marginal
    exact hp.measurable.stronglyMeasurable.integral_prod_right'.measurable
  have hn : ∀ x, 0 ≤ marginal p x := by
    intro x
    exact integral_nonneg fun y => hp.nonneg (x, y)
  have hmass : (∫ x, marginal p x) = 1 := by
    change (∫ x, ∫ y, p (x, y)) = 1
    exact (integral_prod p hi).symm.trans hp.mass
  have hconv : ∀ f : Vec d → ℝ, (∫ x, marginal p x * f x) =
      ∫ x, relDensity p x * f x ∂cubeProb d := by
    intro f
    have hind : (∫ x in cube d, marginal p x * f x) =
        ∫ x, marginal p x * f x := by
      rw [← integral_indicator (skewMain_cube d).compact.measurableSet]
      apply integral_congr_ae
      filter_upwards [] with x
      by_cases hx : x ∈ cube d
      · rw [indicator_of_mem hx]
      · have ho : x ∉ openCube d := fun hx' => hx (fun i => (hx' i).le)
        have hz : marginal p x = 0 := by
          simp [marginal, p, weighted, rawWeight, Set.indicator, ho]
        rw [indicator_of_notMem hx, hz, zero_mul]
    simp only [cubeProb, integral_smul_measure, smul_eq_mul, relDensity, mul_assoc,
      integral_const_mul, hind, ENNReal.toReal_inv, ENNReal.toReal_pow]
    norm_num
    <;> field_simp
  have hrel : (∫ x, relDensity p x ∂cubeProb d) = 1 := by
    simpa only [mul_one, hmass] using (hconv (fun _ => 1)).symm
  let a := ∫ y, Real.log (relDensity p y) ∂cubeProb d
  let b := Real.exp a
  have he : ∀ᵐ x ∂cubeProb d, relDensity p x = b * Real.exp (u x) := by
    filter_upwards [skewMain_ae d] with x hx
    have hpos : 0 < relDensity p x :=
      mul_pos (by positivity) (hb.positive x hx)
    have hx' : u x = Real.log (relDensity p x) - a := hu x hx
    rw [hx']
    unfold b
    rw [← Real.exp_add, add_sub_cancel, Real.exp_log hpos]
  refine ⟨b, Real.exp_pos _, ?_, ?_⟩
  · rw [← integral_const_mul]
    refine Eq.trans ?_ hrel
    apply integral_congr_ae
    filter_upwards [he] with x hx
    exact hx.symm
  · intro f
    have hden : (∫ x, f x ∂baseLaw p) = ∫ x, marginal p x * f x := by
      unfold baseLaw densityLaw
      rw [integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
        (by exact Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
      apply integral_congr_ae
      filter_upwards [] with x
      rw [ENNReal.toReal_ofReal (hn x), smul_eq_mul]
    change (∫ x, f x ∂baseLaw p) = _
    rw [hden, hconv, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx, mul_assoc]

private lemma skewMain_arith {c C η S M ε b Z D G U W P Q R J : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hη : 0 < η) (hM : 0 < M)
    (hηS : η * S ≤ 1 / 8) (hCS : C * S * ε ≤ 1 / 8)
    (hb : 0 < b) (hbZ : b * Z = 1) (hZ : 1 ≤ Z) (hZM : Z ≤ M)
    (hD : 0 ≤ D) (hG : 0 ≤ G) (hU : 1 / 2 * G ≤ U)
    (hP : P ≤ S * D) (hQ : Q ≤ S * ε * D)
    (hW : c * U - η * P - C * Q ≤ W)
    (hJ : b * W + R + D / 2 ≤ J) :
    D / 4 + c / (2 * M) * G ≤ J - R := by
  have hb1 : b ≤ 1 := by
    linarith only [hbZ, mul_le_mul_of_nonneg_left hZ hb.le]
  have hbM : 1 ≤ b * M := by
    linarith only [hbZ, mul_le_mul_of_nonneg_left hZM hb.le]
  have hcost : η * P + C * Q ≤ D / 4 := by
    linarith only [mul_le_mul_of_nonneg_left hP hη.le,
      mul_le_mul_of_nonneg_left hQ hC.le,
      mul_le_mul_of_nonneg_right hηS hD,
      mul_le_mul_of_nonneg_right hCS hD]
  have hw : c * U - D / 4 ≤ W := by
    linarith only [hcost, hW]
  have hcoef : c / (2 * M) ≤ b * c / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hbM hc.le]
  have hgu : c / (2 * M) * G ≤ b * (c * U) := by
    linarith only [mul_le_mul_of_nonneg_right hcoef hG,
      mul_le_mul_of_nonneg_left hU (mul_nonneg hb.le hc.le)]
  linarith only [hJ, hgu, mul_le_mul_of_nonneg_left hw hb.le,
    mul_le_mul_of_nonneg_right hb1 hD]

private lemma skewMain_planar :
    ∃ ε₀ a : ℝ, 0 < ε₀ ∧ 0 < a ∧
    ∀ (d k N : ℕ), 1 ≤ d → 1 ≤ k →
    ∀ (K : Set (Vec d × Vec k)) (V : Vec d → ℝ), BodyData K V →
    ∀ (F : Fin N → Vec d → Set (Vec 2)) (r ε : ℝ) (u : Vec d → ℝ) (R : ℝ),
      (∀ i, MovingBody r (F i)) → EvenProfile u ε r →
      ConcaveOn ℝ (box d r) (fun x => u x - ∑ i, volLog (F i) x) →
      (∀ x ∈ openCube d, u x = logRatio (weighted K V) x) →
      (∀ x ∈ openCube d, bodyGap (fiberSet K x) = (∑ i, bodyGap (F i x)) + R) →
      ε ≤ ε₀ → 0 ≤ deltaOf u →
      (∫ x, bodyGap (fiberSet K x) ∂baseLaw (weighted K V)) + deltaOf u / 2 ≤
        jointGap (weighted K V) →
      deltaOf u / 4 + a * (∑ i, ∫ x, boxDist (F i x) ∂cubeProb d) ≤
        jointGap (weighted K V) - R := by
  obtain ⟨ε₁, S, hε₁, hS, hplan⟩ := planar_excess
  obtain ⟨ε₂, B, hε₂, _, htv⟩ := base_tv
  obtain ⟨ε₃, M, hε₃, hM, hexp⟩ := base_exp 1 zero_le_one 0
  let η := 1 / (8 * S)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨c, C, hc, hC, hplane⟩ := skew_plane η hη
  let ε₀ := min ε₁ (min ε₂ (min ε₃ (min (1 / 2) (1 / (8 * C * S)))))
  have hε₀ : 0 < ε₀ := by unfold ε₀; positivity
  refine ⟨ε₀, c / (2 * M), hε₀, by positivity, ?_⟩
  intro d k N hd hk K V hK F r ε u R hF hu hrest hlog hgap hε hD hJ
  unfold ε₀ at hε
  simp only [le_min_iff] at hε
  obtain ⟨hεp, hεv, hεe, hεh, hεs⟩ := hε
  obtain ⟨hP, hQ⟩ := hplan d N r ε u F hF hu hrest hεp
  have hZ := (htv d u ε r hu hεv).1
  obtain ⟨b, hb, hbZ, hbase⟩ := skewMain_base hd hk hK hlog
  let v := fun x => Real.exp (u x)
  let G := fun x => ∑ i, boxDist (F i x)
  let W := fun x => ∑ i, bodyGap (F i x)
  let P := fun x => ∑ i, skew (F i x)
  let Q := fun x => ∑ i, skew (F i x) ^ 2
  have hcu : ContinuousOn u (box d r) := by
    simpa only [(skewMain_open d r).interior_eq] using hu.concave.continuousOn_interior
  have hcv : ContinuousOn v (box d r) :=
    Real.continuous_exp.comp_continuousOn hcu
  have hcg : ∀ i, ContinuousOn (fun x => boxDist (F i x)) (box d r) :=
    fun i => (box_continuous hu.one_lt (hF i)).1
  have hcw : ∀ i, ContinuousOn (fun x => bodyGap (F i x)) (box d r) :=
    fun i => (box_continuous hu.one_lt (hF i)).2
  have hcs : ∀ i, ContinuousOn (fun x => skew (F i x)) (box d r) :=
    fun i => skewMain_skew_cont hu.one_lt (hF i)
  have hcG : ContinuousOn G (box d r) := skewMain_sum_cont hcg
  have hcW : ContinuousOn W (box d r) := skewMain_sum_cont hcw
  have hcP : ContinuousOn P (box d r) := skewMain_sum_cont hcs
  have hcQ : ContinuousOn Q (box d r) :=
    skewMain_sum_cont (f := fun i x => skew (F i x) ^ 2) (fun i => (hcs i).pow 2)
  have hiv : Integrable v (cubeProb d) := skewMain_integrable hu.one_lt hcv
  have hiG : Integrable G (cubeProb d) := skewMain_integrable hu.one_lt hcG
  have hiU : Integrable (fun x => v x * G x) (cubeProb d) :=
    skewMain_integrable hu.one_lt (hcv.mul hcG)
  have hiW : Integrable (fun x => v x * W x) (cubeProb d) :=
    skewMain_integrable hu.one_lt (hcv.mul hcW)
  have hiP : Integrable (fun x => v x * P x) (cubeProb d) :=
    skewMain_integrable hu.one_lt (hcv.mul hcP)
  have hiQ : Integrable (fun x => v x * Q x) (cubeProb d) :=
    skewMain_integrable hu.one_lt (hcv.mul hcQ)
  have hZM : (∫ x, v x ∂cubeProb d) ≤ M := by
    have hm := hexp d u ε r hu hεe
    simp only [pow_zero, one_mul, mul_one] at hm
    have hmax : ContinuousOn (fun x => max (u x) 0) (box d r) := by
      have hcmax : Continuous (fun t : ℝ => max t 0) := by fun_prop
      exact hcmax.comp_continuousOn hcu
    have hi : Integrable (fun x => Real.exp (max (u x) 0)) (cubeProb d) :=
      skewMain_integrable hu.one_lt
        (Real.continuous_exp.comp_continuousOn hmax)
    apply le_trans _ hm
    exact integral_mono hiv hi (fun x => Real.exp_le_exp.mpr (le_max_left _ _))
  have hGn : ∀ x, 0 ≤ G x := by
    intro x
    exact Finset.sum_nonneg fun i _ => boxDist_nonneg _
  have hG : 0 ≤ ∫ x, G x ∂cubeProb d := integral_nonneg hGn
  have hU : 1 / 2 * (∫ x, G x ∂cubeProb d) ≤ ∫ x, v x * G x ∂cubeProb d := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hiG.const_mul _) hiU
    filter_upwards [skewMain_ae d] with x hx
    have hl := hu.lower x (skewMain_open_subset hu.one_lt hx)
    have he : 1 / 2 ≤ v x := by
      unfold v
      linarith [Real.add_one_le_exp (u x)]
    exact mul_le_mul_of_nonneg_right he (hGn x)
  have hW : c * (∫ x, v x * G x ∂cubeProb d) -
        η * (∫ x, v x * P x ∂cubeProb d) -
        C * (∫ x, v x * Q x ∂cubeProb d) ≤ ∫ x, v x * W x ∂cubeProb d := by
    have hiSub : Integrable (fun x => c * (v x * G x) - η * (v x * P x))
        (cubeProb d) :=
      (hiU.const_mul c).sub (hiP.const_mul η)
    have hiAll : Integrable
        (fun x => c * (v x * G x) - η * (v x * P x) - C * (v x * Q x))
        (cubeProb d) :=
      hiSub.sub (hiQ.const_mul C)
    have hi : (∫ x, c * (v x * G x) - η * (v x * P x) - C * (v x * Q x)
        ∂cubeProb d) ≤ ∫ x, v x * W x ∂cubeProb d := by
      apply integral_mono_ae hiAll hiW
      filter_upwards [skewMain_ae d] with x hx
      have hx' := skewMain_open_subset hu.one_lt hx
      have hh := Finset.sum_le_sum (s := Finset.univ)
        (fun i _ => hplane (F i x) ((hF i).body x hx'))
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
      have hh' : c * G x - η * P x - C * Q x ≤ W x := hh
      have hv : 0 ≤ v x := (Real.exp_pos _).le
      linarith only [mul_le_mul_of_nonneg_left hh' hv]
    rw [integral_sub hiSub (hiQ.const_mul C),
      integral_sub (hiU.const_mul c) (hiP.const_mul η),
      integral_const_mul, integral_const_mul, integral_const_mul] at hi
    exact hi
  have heq : (∫ x, bodyGap (fiberSet K x) ∂baseLaw (weighted K V)) =
      b * (∫ x, v x * W x ∂cubeProb d) + R := by
    calc
      _ = b * ∫ x, v x * bodyGap (fiberSet K x) ∂cubeProb d := hbase _
      _ = b * ∫ x, (v x * W x + v x * R) ∂cubeProb d := by
        congr 1
        apply integral_congr_ae
        filter_upwards [skewMain_ae d] with x hx
        rw [hgap x hx, mul_add]
      _ = _ := by
        rw [integral_add hiW (hiv.mul_const R), integral_mul_const, mul_add,
          ← mul_assoc b _ R]
        change _ + b * (∫ x, Real.exp (u x) ∂cubeProb d) * R = _
        rw [hbZ, one_mul]
  rw [heq] at hJ
  have hηS : η * S ≤ 1 / 8 := by
    unfold η
    apply le_of_eq
    field_simp
  have hCS : C * S * ε ≤ 1 / 8 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 8 * C * S)).mp hεs
    linarith only [hh]
  have hsum : (∫ x, G x ∂cubeProb d) = ∑ i, ∫ x, boxDist (F i x) ∂cubeProb d := by
    unfold G
    exact integral_finsetSum _ (fun i _ => skewMain_integrable hu.one_lt (hcg i))
  rw [← hsum]
  exact skewMain_arith hc hC hη hM hηS hCS hb hbZ hZ hZM hD hG hU hP hQ hW hJ

private lemma skewMain_rest {d N m : ℕ} {l : Fin m → ℕ} {r : ℝ}
    {u : Vec d → ℝ}
    {F : (i : Fin N ⊕ Fin m) → Vec d → Set (Vec (Sum.elim (fun _ : Fin N => 2) l i))}
    (hr : 1 < r) (hF : ∀ i, MovingBody r (F i))
    (h : ConcaveOn ℝ (box d r) (fun x => u x - ∑ i, volLog (F i) x)) :
    ConcaveOn ℝ (box d r) (fun x => u x - ∑ i, volLog (F (.inl i)) x) := by
  refine ⟨h.1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h₁ := h.2 hx hy ha hb hab
  have h₂ := Finset.sum_le_sum (s := Finset.univ)
    (fun j _ => (moving_facts hr (hF (.inr j))).1.2 hx hy ha hb hab)
  simp only [Fintype.sum_sum_type, smul_eq_mul] at h₁
  simp only [smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at h₂
  simp only [smul_eq_mul]
  linarith only [h₁, h₂]

private lemma skewMain_sections {d k N m : ℕ} {K : Set (Vec d × Vec k)}
    {l : Fin m → ℕ}
    {A : Sum' (Sum.elim (fun _ : Fin N => 2) l) ≃ₗ[ℝ] Vec k}
    {F : (i : Fin N ⊕ Fin m) → Vec d → Set (Vec (Sum.elim (fun _ : Fin N => 2) l i))}
    (hP : ProductSections K (Sum.elim (fun _ : Fin N => 2) l) A F)
    (hF : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x))
    (hE : ∀ x ∈ openCube d, ∀ j, Ellipsoid (F (.inr j) x)) :
    ∀ x ∈ openCube d, bodyGap (fiberSet K x) =
      (∑ i, bodyGap (F (.inl i) x)) + ∑ j, bodyGap (ball (l j)) := by
  intro x hx
  rw [hP x hx, bodyGap_sections A (B := fun i => F i x) (hF x hx),
    Fintype.sum_sum_type]
  congr 1
  exact Finset.sum_congr rfl fun j _ => bodyGap_ellipsoid (hE x hx j)

private lemma skewMain_level (h : Theorem12) :
    ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧
    ∀ (d k : ℕ), 1 ≤ d → 1 ≤ k →
    ∀ (K : Set (Vec d × Vec k)) (V : Vec d → ℝ), BodyData K V →
    ∀ (N m : ℕ) (l : Fin m → ℕ)
      (A : Sum' (Sum.elim (fun _ : Fin N => 2) l) ≃ₗ[ℝ] Vec k)
      (F : (i : Fin N ⊕ Fin m) → Vec d → Set (Vec (Sum.elim (fun _ : Fin N => 2) l i)))
      (r ε : ℝ) (u : Vec d → ℝ),
      ProductSections K (Sum.elim (fun _ : Fin N => 2) l) A F →
      (∀ i, MovingBody r (F i)) →
      (∀ j, ∀ x ∈ box d r, Ellipsoid (F (.inr j) x)) →
      EvenProfile u ε r →
      ConcaveOn ℝ (box d r) (fun x => u x - ∑ i, volLog (F i) x) →
      (∀ x ∈ openCube d, u x = logRatio (weighted K V) x) →
      deltaOf u = Delta (weighted K V) → ε ≤ ε₀ →
      Delta (weighted K V) / 4 ≤ jointGap (weighted K V) - ∑ j, bodyGap (ball (l j)) ∧
      c * distImages (weighted K V) (Sum.elim (fun _ : Fin N => 2) l)
        (reference (fun _ : Fin N => 2) l) ≤
          jointGap (weighted K V) - ∑ j, bodyGap (ball (l j)) := by
  obtain ⟨ε₁, C₁, hε₁, _, _, ht⟩ := h
  obtain ⟨ε₂, a, hε₂, ha, hp⟩ := skewMain_planar
  obtain ⟨ε₃, hε₃, hal⟩ := align_level 2
  obtain ⟨C, hC, halign⟩ := hal 1 zero_lt_one
  let q := min (1 / 4 : ℝ) a
  have hq : 0 < q := by unfold q; positivity
  refine ⟨min ε₁ (min ε₂ ε₃), q / C, by positivity, by positivity, ?_⟩
  intro d k hd hk K V hK N m l A F r ε u hP hF hE hu hrest hlog hdelta hε
  simp only [le_min_iff] at hε
  have hnear : nearness (weighted K V) ≤ (ε₁ : EReal) := by
    unfold nearness
    apply iSup_le
    intro x
    apply iSup_le
    intro hx
    have hlow := hu.lower x (skewMain_open_subset hu.one_lt hx)
    rw [hlog x hx] at hlow
    exact EReal.coe_le_coe_iff.mpr (by linarith [hε.1])
  have htr := ht d k hd hk K V hK hnear
  have hD : 0 ≤ deltaOf u := hdelta.symm ▸ htr.delta_nonneg
  have hT : (∫ x, bodyGap (fiberSet K x) ∂baseLaw (weighted K V)) +
      deltaOf u / 2 ≤ jointGap (weighted K V) := by
    rw [hdelta]
    exact htr.transfer
  have hbody : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x) :=
    fun x hx i => (hF i).body x (skewMain_open_subset hu.one_lt hx)
  have hell : ∀ x ∈ openCube d, ∀ j, Ellipsoid (F (.inr j) x) :=
    fun x hx j => hE j x (skewMain_open_subset hu.one_lt hx)
  have hgap := skewMain_sections hP hbody hell
  let g : Fin N → Vec d → ℝ := fun i x => boxDist (F (.inl i) x)
  have hig : ∀ i, Integrable (g i) (cubeProb d) := fun i =>
    skewMain_integrable hu.one_lt (box_continuous hu.one_lt (hF (.inl i))).1
  have hgn : 0 ≤ ∑ i, ∫ x, g i x ∂cubeProb d := by
    apply Finset.sum_nonneg
    intro i _
    exact integral_nonneg fun x => boxDist_nonneg _
  have hplan := hp d k N hd hk K V hK (fun i => F (.inl i)) r ε u
    (∑ j, bodyGap (ball (l j))) (fun i => hF (.inl i)) hu
    (skewMain_rest hu.one_lt hF hrest) hlog hgap hε.2.1 hD hT
  have hbound : deltaOf u / 4 + a * (∑ i, ∫ x, g i x ∂cubeProb d) ≤
      jointGap (weighted K V) - ∑ j, bodyGap (ball (l j)) := hplan
  have hdist := halign d k hd hk K V hK N m (fun _ => 2) l A F r ε u g
    (fun _ => le_rfl) hP hF hE hu hrest hlog hε.2.2 hig
    (Eventually.of_forall fun x i => by simp [g])
  constructor
  · rw [← hdelta]
    exact le_trans (le_add_of_nonneg_right (mul_nonneg ha.le hgn)) hbound
  · calc
      _ ≤ q / C * (C * (deltaOf u + ∑ i, ∫ x, g i x ∂cubeProb d)) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
      _ = q * (deltaOf u + ∑ i, ∫ x, g i x ∂cubeProb d) := by
        field_simp
      _ ≤ deltaOf u / 4 + a * (∑ i, ∫ x, g i x ∂cubeProb d) := by
        have hq₁ : q ≤ 1 / 4 := min_le_left _ _
        have hq₂ : q ≤ a := min_le_right _ _
        linarith only [mul_le_mul_of_nonneg_right hq₁ hD,
          mul_le_mul_of_nonneg_right hq₂ hgn]
      _ ≤ _ := hbound

lemma skewMain_pass {D J Y : ℝ → ℝ} {d j y R c : ℝ} (hc : 0 < c)
    (hD : Tendsto D (𝓝[<] 1) (𝓝 d)) (hJ : Tendsto J (𝓝[<] 1) (𝓝 j))
    (hY : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[<] (1 : ℝ), y ≤ Y t + δ)
    (h : ∀ᶠ t in 𝓝[<] (1 : ℝ), D t / 4 ≤ J t - R ∧ c * Y t ≤ J t - R) :
    d / 4 ≤ j - R ∧ c * y ≤ j - R := by
  constructor
  · exact le_of_tendsto_of_tendsto (hD.div_const 4) (hJ.sub_const R)
      (h.mono fun _ ht => ht.1)
  · by_contra! hn
    let δ := (c * y - (j - R)) / (2 * c)
    have hδ : 0 < δ := div_pos (sub_pos.mpr hn) (by positivity)
    have he : ∀ᶠ t in 𝓝[<] (1 : ℝ), c * y ≤ J t - R + c * δ := by
      filter_upwards [h, hY δ hδ] with t ht hyt
      linarith only [ht.2, mul_le_mul_of_nonneg_left hyt hc.le]
    have hl : c * y ≤ j - R + c * δ :=
      le_of_tendsto_of_tendsto tendsto_const_nhds
        ((hJ.sub_const R).add_const (c * δ)) he
    have heq : c * δ = (c * y - (j - R)) / 2 := by
      unfold δ
      field_simp
    linarith

private lemma skewMain_shear {d k N m : ℕ} {K : Set (Vec d × Vec k)}
    {V : Vec d → ℝ} {l : Fin m → ℕ}
    {A : Sum' (Sum.elim (fun _ : Fin N => 2) l) ≃ₗ[ℝ] Vec k}
    {F : (i : Fin N ⊕ Fin m) → Vec d → Set (Vec (Sum.elim (fun _ : Fin N => 2) l i))}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hK : BodyData K V)
    (hP : ProductSections K (Sum.elim (fun _ : Fin N => 2) l) A F)
    (hF : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x))
    (hE : ∀ x ∈ openCube d, ∀ j, Ellipsoid (F (.inr j) x))
    (hs : ∀ i : Fin N, ∀ y ∈ F (.inl i) 0, -y ∈ F (.inl i) 0)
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
    obtain ⟨c, hc, hsym⟩ := planar_symmetric
    have hle : ∀ i : Fin N, c * boxDist (F (.inl i) 0) ≤ bodyGap (F (.inl i) 0) :=
      fun i => hsym _ (hF 0 hz (.inl i)) (hs i)
    have hn : ∀ i : Fin N, 0 ≤ bodyGap (F (.inl i) 0) :=
      fun i => le_trans (mul_nonneg hc.le (boxDist_nonneg _)) (hle i)
    have hsum : (∑ i, bodyGap (F (.inl i) 0)) = 0 := by
      linarith only [hjoint, hgap]
    have hzero : ∀ i : Fin N, boxDist (F (.inl i) 0) = 0 := by
      intro i
      have hi : bodyGap (F (.inl i) 0) ≤ ∑ j, bodyGap (F (.inl j) 0) :=
        Finset.single_le_sum (fun j _ => hn j) (Finset.mem_univ i)
      rw [hsum] at hi
      apply le_antisymm _ (boxDist_nonneg _)
      exact nonpos_of_mul_nonpos_right ((hle i).trans hi) hc
    intro x hx i
    apply (boxDist_eq_zero_iff (hF x hx (.inl i))).mp
    obtain ⟨b, hb⟩ := htrans x hx (.inl i)
    rw [hb]
    exact (boxDist_image (LinearEquiv.refl ℝ (Vec 2)) b
      (hF 0 hz (.inl i))).trans (hzero i)
  · intro hpar
    have hzero : (∑ i, bodyGap (F (.inl i) 0)) = 0 :=
      Finset.sum_eq_zero fun i _ => bodyGap_parallelepiped (hpar 0 hz i)
    rw [hjoint, hzero, zero_add]

lemma skewMain_near {d k : ℕ} {p : Vec d × Vec k → ℝ} {ε : ℝ}
    (h : nearness p ≤ (ε : EReal)) :
    nearness p ≠ ⊤ ∧ (nearness p).toReal ≤ ε := by
  have hf : nearness p ≠ ⊤ := by
    exact ne_of_lt (lt_of_le_of_lt h (by simp))
  have hb : nearness p ≠ ⊥ := by
    have hl : ((-logRatio p 0 : ℝ) : EReal) ≤ nearness p := by
      unfold nearness
      exact le_iSup_of_le 0 (le_iSup_of_le (skewMain_zero d) le_rfl)
    have hbot : ∀ a : ℝ, (⊥ : EReal) < (a : EReal) := by
      intro a
      simp
    exact ne_of_gt (lt_of_lt_of_le (hbot _) hl)
  refine ⟨hf, ?_⟩
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_toReal hf hb]
  exact h

/-- Theorem 1.3 from Theorem 1.2. -/
theorem skew_of_transfer (h : Theorem12) : Theorem13 := by
  obtain ⟨ε₁, c, hε₁, hc, hlevel⟩ := skewMain_level h
  obtain ⟨ε₂, C, hε₂, _, _, htransfer⟩ := h
  let ε₀ := min (ε₁ / 2) ε₂
  have hε₀ : 0 < ε₀ := by unfold ε₀; positivity
  refine ⟨ε₀, c, hε₀, hc, ?_⟩
  intro d k hd hk K V hK hnear N m l A F _ hP hF
  obtain ⟨hf, hnear'⟩ := skewMain_near hnear
  have hbody : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x) := by
    intro x hx i
    cases i with
    | inl i => exact (hF x hx).1 i
    | inr j => exact skewMain_ellipsoid ((hF x hx).2 j)
  have hell : ∀ x ∈ openCube d, ∀ j, Ellipsoid (F (.inr j) x) :=
    fun x hx => (hF x hx).2
  have hnear₂ : nearness (weighted K V) ≤ (ε₂ : EReal) :=
    hnear.trans (EReal.coe_le_coe_iff.mpr (min_le_right _ _))
  have htr := htransfer d k hd hk K V hK hnear₂
  obtain ⟨e, he, hdata⟩ := level_data hd hk hK hf hP hbody
  obtain ⟨hD, hJ, hdist⟩ := level_limit hd hk hK hf
  let p : ℝ → Vec d × Vec k → ℝ :=
    fun t => weighted (shrink t K) (fun x => V (t • x))
  let s := Sum.elim (fun _ : Fin N => 2) l
  let R := reference (fun _ : Fin N => 2) l
  let B := ∑ j, bodyGap (ball (l j))
  have hsmall : (nearness (weighted K V)).toReal < ε₁ := by
    have hle : ε₀ ≤ ε₁ / 2 := min_le_left _ _
    linarith
  have hpos : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  have hlt : ∀ᶠ t : ℝ in 𝓝[<] 1, t < 1 := self_mem_nhdsWithin
  have hε : ∀ᶠ t : ℝ in 𝓝[<] 1, e t < ε₁ :=
    he.eventually (Iio_mem_nhds hsmall)
  have hev : ∀ᶠ t : ℝ in 𝓝[<] 1,
      Delta (p t) / 4 ≤ jointGap (p t) - B ∧
      c * distImages (p t) s R ≤ jointGap (p t) - B := by
    filter_upwards [hpos, hlt, hε] with t ht ht' het
    obtain ⟨hKt, hPt, hFt, u, hu, hrest, hlog, hdelta⟩ := hdata t ht ht'
    have hEt : ∀ j, ∀ x ∈ box d t⁻¹, Ellipsoid (F (.inr j) (t • x)) :=
      fun j x hx => hell (t • x) (skewMain_smul ht hx) j
    exact hlevel d k hd hk (shrink t K) (fun x => V (t • x)) hKt
      N m l A (fun i x => F i (t • x)) t⁻¹ (e t) u
      hPt hFt hEt hu hrest hlog hdelta het.le
  have hlim : Delta (weighted K V) / 4 ≤ jointGap (weighted K V) - B ∧
      c * distImages (weighted K V) s R ≤ jointGap (weighted K V) - B :=
    skewMain_pass (D := fun t => Delta (p t)) (J := fun t => jointGap (p t))
      (Y := fun t => distImages (p t) s R) (R := B) hc hD hJ
      (hdist (Fin N ⊕ Fin m) s R (skewMain_reference l)) hev
  refine ⟨hlim.2, ?_⟩
  have hsym : ∀ i : Fin N, ∀ y ∈ F (.inl i) 0, -y ∈ F (.inl i) 0 := by
    obtain ⟨_, _, hmove, _⟩ := hdata (1 / 2) (by norm_num) (by norm_num)
    have hz : (0 : Vec d) ∈ box d (1 / 2 : ℝ)⁻¹ := by
      intro i
      norm_num
    intro i y hy
    have heq := (hmove (.inl i)).symm 0 hz y
    simp only [smul_zero, neg_zero] at heq
    exact heq.mp hy
  constructor
  · intro heq
    have hzero : Delta (weighted K V) = 0 := by
      have hj : jointGap (weighted K V) = B := heq
      linarith only [htr.delta_nonneg, hlim.1, hj]
    obtain ⟨hV, hS⟩ := htr.delta_zero.mp hzero
    exact ⟨hV, hS,
      (skewMain_shear hd hk hK hP hbody hell hsym hV hS).mp heq⟩
  · rintro ⟨hV, hS, hpar⟩
    exact (skewMain_shear hd hk hK hP hbody hell hsym hV hS).mpr hpar

end CubeMarginal
