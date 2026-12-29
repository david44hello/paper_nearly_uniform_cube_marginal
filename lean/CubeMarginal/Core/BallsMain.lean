-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.FamilyBound
public import CubeMarginal.Core.TvBall
public import CubeMarginal.Core.DistSum
public import CubeMarginal.Core.BaseTv
public import CubeMarginal.Core.LevelLimit
public import CubeMarginal.Core.ShearGap

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

private lemma ballsMain_cube (d : ℕ) :
    cube d = Metric.closedBall (0 : Vec d) 1 := by
  ext x
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg zero_le_one]
  simp only [cube, mem_setOf_eq, Real.norm_eq_abs]

private lemma ballsMain_compact (d : ℕ) : IsCompact (cube d) := by
  rw [ballsMain_cube]
  exact isCompact_closedBall _ _

private lemma ballsMain_open (d : ℕ) : IsOpen (openCube d) := by
  have he : openCube d = ⋂ i : Fin d, {x : Vec d | |x i| < 1} := by
    ext x
    simp [openCube]
  rw [he]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_apply i).abs continuous_const

private lemma ballsMain_zero (d : ℕ) : (0 : Vec d) ∈ openCube d := by
  intro i
  simp

private lemma ballsMain_open_subset {d : ℕ} : openCube d ⊆ cube d := by
  intro x hx i
  exact (hx i).le

private lemma ballsMain_cube_subset {d : ℕ} {r : ℝ} (hr : 1 < r) :
    cube d ⊆ box d r := by
  intro x hx i
  exact (hx i).trans_lt hr

private lemma ballsMain_ae_open {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ x ∂cubeProb d, x ∈ openCube d := by
  letI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hs : (volume : Measure (Vec d)) (Metric.sphere 0 1) = 0 := by
    apply Measure.addHaar_sphere
  have ha : ∀ᵐ x ∂(volume : Measure (Vec d)),
      x ∉ Metric.sphere (0 : Vec d) 1 := by
    rw [ae_iff]
    simpa only [not_not, Set.setOf_mem_eq] using hs
  have hb : ∀ᵐ x ∂volume.restrict (cube d), x ∈ openCube d := by
    filter_upwards [ae_restrict_mem (ballsMain_compact d).measurableSet,
      ae_restrict_of_ae ha] with x hx hxs
    have hx' : ‖x‖ ≤ 1 := by
      rw [ballsMain_cube, Metric.mem_closedBall, dist_zero_right] at hx
      exact hx
    have hne : ‖x‖ ≠ 1 := by
      intro he
      apply hxs
      rw [Metric.mem_sphere, dist_zero_right, he]
    have hlt := lt_of_le_of_ne hx' hne
    intro i
    have hi : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at hi
    exact hi.trans_lt hlt
  unfold cubeProb
  rw [ae_iff, Measure.smul_apply, ae_iff.mp hb, smul_zero]

private lemma ballsMain_integrable {d : ℕ} {f : Vec d → ℝ}
    (hf : ContinuousOn f (cube d)) : Integrable f (cubeProb d) := by
  have hi : Integrable f (volume.restrict (cube d)) :=
    hf.integrableOn_compact (ballsMain_compact d)
  unfold cubeProb
  apply hi.smul_measure
  simp

private lemma ballsMain_sq_cont (m : ℕ) :
    Continuous (sqNorm (n := m)) := by
  unfold sqNorm
  fun_prop

private lemma ballsMain_len_cont (m : ℕ) :
    Continuous (eLen (m := m)) := by
  exact Real.continuous_sqrt.comp (ballsMain_sq_cont m)

private lemma ballsMain_ball (m : ℕ) : ConvexBody (ball m) := by
  have hc := ballsMain_sq_cont m
  refine ⟨?_, ?_, ?_⟩
  · apply (ballsMain_compact m).of_isClosed_subset
      (show IsClosed (ball m) from isClosed_le hc continuous_const)
    intro x hx i
    have hi : x i ^ 2 ≤ sqNorm x := by
      unfold sqNorm
      exact Finset.single_le_sum (f := fun j => x j ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    have hs : x i ^ 2 ≤ 1 := hi.trans hx
    nlinarith [sq_abs (x i)]
  · intro x hx y hy a b ha hb hab
    change sqNorm x ≤ 1 at hx
    change sqNorm y ≤ 1 at hy
    change sqNorm (a • x + b • y) ≤ 1
    calc
      sqNorm (a • x + b • y) ≤ a * sqNorm x + b * sqNorm y := by
        unfold sqNorm
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun i _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc
          (a * x i + b * y i) ^ 2 =
              a * x i ^ 2 + b * y i ^ 2 - a * b * (x i - y i) ^ 2 := by
            rw [show b = 1 - a by linarith]
            ring
          _ ≤ a * x i ^ 2 + b * y i ^ 2 :=
            sub_le_self _ (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
      _ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha)
          (mul_le_mul_of_nonneg_left hy hb)
      _ = 1 := by simpa using hab
  · have ho : IsOpen {x : Vec m | sqNorm x < 1} :=
      isOpen_lt hc continuous_const
    have hsub : {x : Vec m | sqNorm x < 1} ⊆ ball m := by
      intro x hx
      change sqNorm x < 1 at hx
      change sqNorm x ≤ 1
      exact hx.le
    refine ⟨0, interior_maximal hsub ho ?_⟩
    simp [sqNorm]

private lemma ballsMain_affine {m : ℕ} {S : Set (Vec m)}
    (hS : ConvexBody S) (T : Vec m ≃ₗ[ℝ] Vec m) (c : Vec m) :
    ConvexBody ((fun y => T y + c) '' S) := by
  let e : Vec m ≃ₜ Vec m :=
    T.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight c)
  refine ⟨?_, ?_, ?_⟩
  · change IsCompact (e '' S)
    exact hS.compact.image e.continuous
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hS.convex hx hy ha hb hab, ?_⟩
    change T (a • x + b • y) + c = a • (T x + c) + b • (T y + c)
    rw [map_add, map_smul, map_smul, smul_add, smul_add,
      add_add_add_comm (a • T x) (a • c) (b • T y) (b • c),
      ← add_smul, hab, one_smul]
  · change (interior (e '' S)).Nonempty
    obtain ⟨x, hx⟩ := hS.interior_nonempty
    have hs : e '' interior S ⊆ interior (e '' S) :=
      interior_maximal (image_mono interior_subset) (e.isOpenMap _ isOpen_interior)
    exact ⟨e x, hs ⟨x, hx, rfl⟩⟩

private lemma ballsMain_ellipsoid {m : ℕ} {S : Set (Vec m)}
    (hS : Ellipsoid S) : ConvexBody S := by
  obtain ⟨T, c, rfl⟩ := hS
  exact ballsMain_affine (ballsMain_ball m) T c

private lemma ballsMain_adjust_ellipsoid {d m : ℕ}
    (A : Vec m ≃ₗ[ℝ] Vec m) (L : Vec d →ₗ[ℝ] Vec m)
    {F : Vec d → Set (Vec m)} {x : Vec d} (h : Ellipsoid (F x)) :
    Ellipsoid (adjust A L F x) := by
  obtain ⟨T, c, hc⟩ := h
  refine ⟨T.trans A, A c - L x, ?_⟩
  unfold adjust
  rw [hc, Set.image_image]
  apply congrArg (fun f : Vec m → Vec m => f '' ball m)
  funext y
  change A (T y + c) - L x = A (T y) + (A c - L x)
  rw [map_add, add_sub_assoc]

private lemma ballsMain_adjust_moving {d m : ℕ} {r : ℝ}
    {F : Vec d → Set (Vec m)} (h : MovingBody r F)
    (A : Vec m ≃ₗ[ℝ] Vec m) (L : Vec d →ₗ[ℝ] Vec m) :
    MovingBody r (adjust A L F) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    simpa only [adjust, sub_eq_add_neg] using
      ballsMain_affine (h.body x hx) A (-(L x))
  · rintro a ha b hb t ht _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    refine ⟨(1 - t) • y + t • z, h.moving a ha b hb t ht y hy z hz, ?_⟩
    simp only [map_add, map_smul, smul_sub]
    abel
  · have hneg : ∀ x ∈ box d r, ∀ y ∈ adjust A L F x,
        -y ∈ adjust A L F (-x) := by
      rintro x hx _ ⟨y, hy, rfl⟩
      refine ⟨-y, (h.symm x hx y).mp hy, ?_⟩
      change A (-y) - L (-x) = -(A y - L x)
      rw [map_neg, map_neg]
      abel
    intro x hx y
    constructor
    · exact hneg x hx y
    · intro hy
      have hx' : -x ∈ box d r := by
        intro i
        simpa using hx i
      simpa using hneg (-x) hx' (-y) hy

private lemma ballsMain_scale (m : ℕ) :
    ∃ B : Vec m ≃ₗ[ℝ] Vec m, B '' ball m = stdBall m := by
  let a := Real.sqrt ((m : ℝ) + 2)
  have hm : 0 < (m : ℝ) + 2 := by positivity
  have ha : 0 < a := Real.sqrt_pos.2 hm
  have ha2 : a ^ 2 = (m : ℝ) + 2 := Real.sq_sqrt hm.le
  let B : Vec m ≃ₗ[ℝ] Vec m :=
    { toFun := fun x => a • x
      invFun := fun x => a⁻¹ • x
      left_inv := by
        intro x
        simp only [smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
      right_inv := by
        intro x
        simp only [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
      map_add' := fun x y => smul_add a x y
      map_smul' := fun t x => smul_comm a t x }
  have hmem : ∀ x : Vec m, B x ∈ stdBall m ↔ x ∈ ball m := by
    intro x
    have hs : sqNorm (a • x) = ((m : ℝ) + 2) * sqNorm x := by
      unfold sqNorm
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ha2, Finset.mul_sum]
    change sqNorm (a • x) ≤ (m : ℝ) + 2 ↔ sqNorm x ≤ 1
    rw [hs]
    constructor
    · intro h
      by_contra! h'
      have hlt := mul_lt_mul_of_pos_left h' hm
      rw [mul_one] at hlt
      exact (not_lt.mpr h) hlt
    · intro h
      simpa using mul_le_mul_of_nonneg_left h hm.le
  refine ⟨B, ?_⟩
  ext y
  obtain ⟨x, rfl⟩ := B.surjective y
  constructor
  · rintro ⟨z, hz, he⟩
    have hzx := B.injective he
    subst z
    exact (hmem x).mpr hz
  · intro hx
    exact ⟨x, (hmem x).mp hx, rfl⟩

private lemma ballsMain_flat {m : ℕ} (M : Mat m) :
    eLen (flat M) = Real.sqrt (frobSq M) := by
  unfold eLen
  apply congrArg Real.sqrt
  unfold sqNorm flat frobSq
  calc
    (∑ p : Fin (m * m),
        M (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2 ^ 2) =
        ∑ p : Fin m × Fin m, M p.1 p.2 ^ 2 :=
      Equiv.sum_comp finProdFinEquiv.symm
        (fun p : Fin m × Fin m => M p.1 p.2 ^ 2)
    _ = _ := Fintype.sum_prod_type (fun p : Fin m × Fin m => M p.1 p.2 ^ 2)

private lemma ballsMain_mass {d k : ℕ} {p : Vec d × Vec k → ℝ}
    (hp : EvenLogConcaveDensity p) :
    (∫ x, marginal p x) = 1 := by
  have hi : Integrable p (volume.prod volume) := by
    by_contra hn
    have hm : (∫ z, p z ∂volume.prod volume) = 1 := hp.mass
    rw [integral_undef hn] at hm
    exact zero_ne_one hm
  exact (integral_prod p hi).symm.trans hp.mass

private lemma ballsMain_marginal_zero {d k : ℕ}
    (K : Set (Vec d × Vec k)) (V : Vec d → ℝ)
    {x : Vec d} (hx : x ∉ openCube d) :
    marginal (weighted K V) x = 0 := by
  have hz : ∀ y : Vec k, weighted K V (x, y) = 0 := by
    intro y
    have ho : (x, y) ∉ {z | z ∈ K ∧ z.1 ∈ openCube d} :=
      fun h => hx h.2
    unfold weighted rawWeight
    rw [Set.indicator_of_notMem ho, zero_div]
  simp [marginal, hz]

private lemma ballsMain_base_prob {d k : ℕ}
    {K : Set (Vec d × Vec k)} {V : Vec d → ℝ}
    (hp : EvenLogConcaveDensity (weighted K V)) :
    IsProbabilityMeasure (baseLaw (weighted K V)) := by
  have hm := ballsMain_mass hp
  have hi : Integrable (marginal (weighted K V)) := by
    by_contra hn
    rw [integral_undef hn] at hm
    exact zero_ne_one hm
  have hn : 0 ≤ᵐ[(volume : Measure (Vec d))] marginal (weighted K V) := by
    refine Eventually.of_forall fun x => ?_
    exact integral_nonneg fun y => hp.nonneg (x, y)
  refine ⟨?_⟩
  unfold baseLaw densityLaw
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi hn, hm, ENNReal.ofReal_one]

private lemma ballsMain_base_open {d k : ℕ}
    (K : Set (Vec d × Vec k)) (V : Vec d → ℝ) :
    ∀ᵐ x ∂baseLaw (weighted K V), x ∈ openCube d := by
  have hs := (ballsMain_open d).measurableSet.compl
  have hz : (fun x => ENNReal.ofReal (marginal (weighted K V) x))
      =ᵐ[volume.restrict (openCube d)ᶜ] (fun _ => (0 : ℝ≥0∞)) := by
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [ballsMain_marginal_zero K V hx, ENNReal.ofReal_zero]
  rw [ae_iff]
  change (volume.withDensity
    (fun x => ENNReal.ofReal (marginal (weighted K V) x))) (openCube d)ᶜ = 0
  rw [withDensity_apply _ hs, lintegral_congr_ae hz, lintegral_zero]

private lemma ballsMain_rel_mass {d k : ℕ}
    {K : Set (Vec d × Vec k)} {V : Vec d → ℝ}
    (hp : EvenLogConcaveDensity (weighted K V)) :
    (∫ x, relDensity (weighted K V) x ∂cubeProb d) = 1 := by
  have hi : (cube d).indicator (marginal (weighted K V)) =
      marginal (weighted K V) := by
    funext x
    by_cases hx : x ∈ cube d
    · exact Set.indicator_of_mem hx _
    · have ho : x ∉ openCube d := fun h => hx (ballsMain_open_subset h)
      rw [Set.indicator_of_notMem hx, ballsMain_marginal_zero K V ho]
  have hm : (∫ x in cube d, marginal (weighted K V) x) = 1 := by
    rw [← integral_indicator (ballsMain_compact d).measurableSet, hi]
    exact ballsMain_mass hp
  unfold cubeProb relDensity
  rw [integral_smul_measure, integral_const_mul, hm]
  simp [ENNReal.toReal_inv, ENNReal.toReal_pow, smul_eq_mul]

private lemma ballsMain_rel_exp {d k : ℕ}
    {K : Set (Vec d × Vec k)} {V : Vec d → ℝ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (h : BodyData K V)
    {u : Vec d → ℝ}
    (hu : ∀ x ∈ openCube d, u x = logRatio (weighted K V) x) :
    (∫ x, |relDensity (weighted K V) x - 1| ∂cubeProb d) =
      ∫ x, |Real.exp (u x) / (∫ y, Real.exp (u y) ∂cubeProb d) - 1| ∂cubeProb d := by
  obtain ⟨hp, hb, _⟩ := weighted_spec hd hk h
  let c := Real.exp (-(∫ z, Real.log (relDensity (weighted K V) z) ∂cubeProb d))
  have hc : 0 < c := Real.exp_pos _
  have he : (fun x => Real.exp (u x)) =ᵐ[cubeProb d]
      (fun x => relDensity (weighted K V) x * c) := by
    filter_upwards [ballsMain_ae_open hd] with x hx
    have hpos : 0 < relDensity (weighted K V) x := by
      unfold relDensity
      exact mul_pos (by positivity) (hb.positive x hx)
    rw [hu x hx, logRatio, sub_eq_add_neg, Real.exp_add, Real.exp_log hpos]
  have hm : (∫ x, Real.exp (u x) ∂cubeProb d) = c := by
    rw [integral_congr_ae he, integral_mul_const, ballsMain_rel_mass hp, one_mul]
  rw [hm]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx, mul_div_cancel_right₀ _ hc.ne']

private lemma ballsMain_gap_integral {d k n : ℕ}
    {K : Set (Vec d × Vec k)} {V : Vec d → ℝ}
    (hp : EvenLogConcaveDensity (weighted K V))
    {s : Fin n → ℕ} {P : Sum' s ≃ₗ[ℝ] Vec k}
    {F : (i : Fin n) → Vec d → Set (Vec (s i))}
    (hP : ProductSections K s P F)
    (hF : ∀ x ∈ openCube d, ∀ i, Ellipsoid (F i x)) :
    (∫ x, bodyGap (fiberSet K x) ∂baseLaw (weighted K V)) =
      ∑ i, bodyGap (ball (s i)) := by
  letI : IsProbabilityMeasure (baseLaw (weighted K V)) := ballsMain_base_prob hp
  calc
    (∫ x, bodyGap (fiberSet K x) ∂baseLaw (weighted K V)) =
        ∫ _x, (∑ i, bodyGap (ball (s i))) ∂baseLaw (weighted K V) := by
      apply integral_congr_ae
      filter_upwards [ballsMain_base_open K V] with x hx
      rw [hP x hx, bodyGap_sections P (B := fun i => F i x)
        (fun i => ballsMain_ellipsoid (hF x hx i))]
      exact Finset.sum_congr rfl fun i _ => bodyGap_ellipsoid (hF x hx i)
    _ = _ := by simp

private lemma ballsMain_gap {d k n : ℕ}
    {K : Set (Vec d × Vec k)} {V : Vec d → ℝ}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (h : BodyData K V)
    {C : ℝ} (ht : TransferConclusion C K V (weighted K V))
    {s : Fin n → ℕ} {P : Sum' s ≃ₗ[ℝ] Vec k}
    {F : (i : Fin n) → Vec d → Set (Vec (s i))}
    (hP : ProductSections K s P F)
    (hF : ∀ x ∈ openCube d, ∀ i, Ellipsoid (F i x)) :
    Delta (weighted K V) / 2 ≤ jointGap (weighted K V) -
        ∑ i, bodyGap (ball (s i)) ∧
      (jointGap (weighted K V) = ∑ i, bodyGap (ball (s i)) ↔
        (∃ c : ℝ, ∀ x ∈ openCube d, V x = c) ∧ ShearProduct K) := by
  have hp := (weighted_spec hd hk h).1
  have hi := ballsMain_gap_integral hp hP hF
  have htrans := ht.transfer
  rw [hi] at htrans
  have hl : Delta (weighted K V) / 2 ≤ jointGap (weighted K V) -
      ∑ i, bodyGap (ball (s i)) := by
    rw [le_sub_iff_add_le, add_comm]
    exact htrans
  refine ⟨hl, ?_⟩
  constructor
  · intro he
    apply ht.delta_zero.mp
    exact le_antisymm (by linarith only [hl, he]) ht.delta_nonneg
  · rintro ⟨hV, hK⟩
    have hb : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x) :=
      fun x hx i => ballsMain_ellipsoid (hF x hx i)
    rw [(shear_gap hd hk h hP hb hV hK).1]
    exact Finset.sum_congr rfl fun i _ =>
      bodyGap_ellipsoid (hF 0 (ballsMain_zero d) i)

private lemma ballsMain_trace_cont {d m : ℕ}
    {F : Vec d → Set (Vec m)}
    (hc : ContinuousOn (secLog F) (cube d)) :
    ContinuousOn (fun x => |(matLog (cov (unif (F x)))).trace|) (cube d) := by
  let D : Vec (m * m) → ℝ :=
    fun v => |∑ i : Fin m, v (finProdFinEquiv (i, i))|
  have hD : Continuous D := by
    unfold D
    fun_prop
  have hh := hD.comp_continuousOn hc
  change ContinuousOn
    (fun x => |∑ i : Fin m, matLog (cov (unif (F x))) i i|) (cube d)
  simpa only [Function.comp_def, D, secLog, flat, Equiv.symm_apply_apply] using hh

private lemma ballsMain_tv {d m : ℕ} {r C : ℝ}
    (hd : 1 ≤ d) (hr : 1 < r)
    {F : Vec d → Set (Vec m)} (hF : MovingBody r F)
    (he : ∀ x ∈ box d r, Ellipsoid (F x))
    (htv : ∀ E : Set (Vec m), Ellipsoid E →
      tv (unif E) (unif (stdBall m)) ≤ C * (eLen (mean (unif E)) +
        Real.sqrt (frobSq (matLog (cov (unif E)))) +
          |(matLog (cov (unif E))).trace|)) :
    (∫ x, tv (unif (F x)) (unif (stdBall m)) ∂cubeProb d) ≤
      C * ((∫ x, eLen (secMean F x) ∂cubeProb d) +
        (∫ x, eLen (secLog F x) ∂cubeProb d) +
        (∫ x, |(matLog (cov (unif (F x)))).trace| ∂cubeProb d)) := by
  obtain ⟨_, _, hm, hl, _⟩ := moving_facts hr hF
  have hsub : cube d ⊆ box d r := ballsMain_cube_subset hr
  have hmc := hm.mono hsub
  have hlc := hl.mono hsub
  let M : Vec d → ℝ := fun x => eLen (secMean F x)
  let S : Vec d → ℝ := fun x => eLen (secLog F x)
  let T : Vec d → ℝ := fun x => |(matLog (cov (unif (F x)))).trace|
  have hM : Integrable M (cubeProb d) :=
    ballsMain_integrable ((ballsMain_len_cont m).comp_continuousOn hmc)
  have hS : Integrable S (cubeProb d) :=
    ballsMain_integrable ((ballsMain_len_cont (m * m)).comp_continuousOn hlc)
  have hT : Integrable T (cubeProb d) :=
    ballsMain_integrable (ballsMain_trace_cont hlc)
  have hMS : Integrable (fun x => M x + S x) (cubeProb d) :=
    hM.add hS
  calc
    (∫ x, tv (unif (F x)) (unif (stdBall m)) ∂cubeProb d) ≤
        ∫ x, C * (M x + S x + T x) ∂cubeProb d := by
      refine integral_mono_of_nonneg
        (Eventually.of_forall fun x => tv_nonneg _ _)
        (((hM.add hS).add hT).const_mul C) ?_
      filter_upwards [ballsMain_ae_open hd] with x hx
      have hb := hsub (ballsMain_open_subset hx)
      have h := htv (F x) (he x hb)
      rw [← ballsMain_flat] at h
      exact h
    _ = _ := by
      rw [integral_const_mul, integral_add hMS hT, integral_add hM hS]

set_option maxHeartbeats 1000000 in
private lemma ballsMain_level :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ (d k n : ℕ) (K : Set (Vec d × Vec k)) (V : Vec d → ℝ)
        (s : Fin n → ℕ) (P : Sum' s ≃ₗ[ℝ] Vec k)
        (F : (i : Fin n) → Vec d → Set (Vec (s i)))
        (u : Vec d → ℝ) (ε r : ℝ),
        1 ≤ d → 1 ≤ k → BodyData K V → ProductSections K s P F →
        (∀ i, MovingBody r (F i)) →
        (∀ i, ∀ x ∈ box d r, Ellipsoid (F i x)) →
        EvenProfile u ε r →
        ConcaveOn ℝ (box d r) (fun x => u x - ∑ i, volLog (F i) x) →
        (∀ x ∈ openCube d, u x = logRatio (weighted K V) x) →
        deltaOf u = Delta (weighted K V) → ε ≤ ε₀ →
        distImages (weighted K V) s (fun i => ball (s i)) ≤
          C * Delta (weighted K V) := by
  obtain ⟨εf, Cf, hεf, hCf, hfam⟩ := family_bound 1
  obtain ⟨εb, Cb, hεb, hCb, hbase⟩ := base_tv
  obtain ⟨Ct, hCt, htv⟩ := tv_ellipsoid_ball
  refine ⟨min εf εb, Cb + Ct * (Cf + Cf + Cf), lt_min hεf hεb,
    by positivity, ?_⟩
  intro d k n K V s P F u ε r hd hk hK hP hF he hu hc hlog hdelta hε
  have hε₁ := hε.trans (min_le_left εf εb)
  have hε₂ := hε.trans (min_le_right εf εb)
  obtain ⟨A, L, htrace, hshape, hmean, _⟩ :=
    hfam d (Fin n) s r ε u F hF (fun i => Or.inl (he i)) hu hc hε₁
  choose B hB using (fun i : Fin n => ballsMain_scale (s i))
  have hbody : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x) := by
    intro x hx i
    exact (hF i).body x (ballsMain_cube_subset hu.one_lt (ballsMain_open_subset hx))
  have hdist := dist_le_sum hd hk hK hP hbody A B L
    (R := fun i => ball (s i)) (fun i => ballsMain_ball (s i))
  have hb : (∫ x, |relDensity (weighted K V) x - 1| ∂cubeProb d) ≤
      Cb * deltaOf u := by
    rw [ballsMain_rel_exp hd hk hK hlog]
    exact (hbase d u ε r hu hε₂).2
  let G := fun i => adjust (A i) (L i) (F i)
  have hsum :
      (∑ i, ∫ x, tv (unif (adjust (A i) (L i) (F i) x))
        (unif (B i '' ball (s i))) ∂cubeProb d) ≤
      Ct * (Cf * deltaOf u + Cf * deltaOf u + Cf * deltaOf u) := by
    calc
      _ ≤ ∑ i, Ct * ((∫ x, eLen (secMean (G i) x) ∂cubeProb d) +
          (∫ x, eLen (secLog (G i) x) ∂cubeProb d) +
          (∫ x, |(matLog (cov (unif (G i x)))).trace| ∂cubeProb d)) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [hB i]
        exact ballsMain_tv hd hu.one_lt
          (ballsMain_adjust_moving (hF i) (A i) (L i))
          (fun x hx => ballsMain_adjust_ellipsoid (A i) (L i) (he i x hx))
          (htv (s i))
      _ ≤ _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add hmean hshape) htrace) hCt.le
  calc
    _ ≤ _ := hdist
    _ ≤ Cb * deltaOf u +
        Ct * (Cf * deltaOf u + Cf * deltaOf u + Cf * deltaOf u) :=
      add_le_add hb hsum
    _ = (Cb + Ct * (Cf + Cf + Cf)) * Delta (weighted K V) := by
      rw [hdelta]
      ring

private lemma ballsMain_limit {f g : ℝ → ℝ} {D Δ C : ℝ}
    (hf : Tendsto f (𝓝[<] 1) (𝓝 Δ))
    (hg : ∀ᶠ t in 𝓝[<] (1 : ℝ), g t ≤ C * f t)
    (hD : ∀ δ : ℝ, 0 < δ → ∀ᶠ t in 𝓝[<] (1 : ℝ), D ≤ g t + δ) :
    D ≤ C * Δ := by
  by_contra! h
  obtain ⟨z, hz, hz'⟩ := exists_between h
  have hlt : ∀ᶠ t in 𝓝[<] (1 : ℝ), C * f t < z :=
    (hf.const_mul C).eventually (Iio_mem_nhds hz)
  obtain ⟨t, ht, ht', ht''⟩ :=
    (hg.and (hlt.and (hD (D - z) (sub_pos.mpr hz')))).exists
  linarith only [ht, ht', ht'']

private lemma ballsMain_near_real {d k : ℕ} {p : Vec d × Vec k → ℝ}
    {ε : ℝ} (h : nearness p ≤ (ε : EReal)) :
    nearness p ≠ ⊤ ∧ (nearness p).toReal ≤ ε := by
  have htop : nearness p ≠ ⊤ := ne_of_lt (h.trans_lt (EReal.coe_lt_top _))
  have hlow : ((-logRatio p 0 : ℝ) : EReal) ≤ nearness p := by
    unfold nearness
    exact le_iSup_of_le 0 (le_iSup_of_le (ballsMain_zero d) le_rfl)
  have hbot : nearness p ≠ ⊥ :=
    ne_of_gt ((EReal.bot_lt_coe _).trans_le hlow)
  refine ⟨htop, ?_⟩
  apply EReal.coe_le_coe_iff.mp
  rw [EReal.coe_toReal htop hbot]
  exact h

private lemma ballsMain_smul_mem {d : ℕ} {t : ℝ} (ht : 0 < t)
    {x : Vec d} (hx : x ∈ box d t⁻¹) : t • x ∈ openCube d := by
  intro i
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht]
  exact (mul_lt_mul_of_pos_left (hx i) ht).trans_eq (mul_inv_cancel₀ ht.ne')

set_option maxHeartbeats 1000000 in
private lemma ballsMain_distance :
    ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
      ∀ (d k : ℕ), 1 ≤ d → 1 ≤ k →
      ∀ (K : Set (Vec d × Vec k)) (V : Vec d → ℝ),
      BodyData K V → nearness (weighted K V) ≤ (ε₀ : EReal) →
      ∀ (n : ℕ) (s : Fin n → ℕ) (P : Sum' s ≃ₗ[ℝ] Vec k)
        (F : (i : Fin n) → Vec d → Set (Vec (s i))),
        ProductSections K s P F →
        (∀ x ∈ openCube d, ∀ i, Ellipsoid (F i x)) →
        distImages (weighted K V) s (fun i => ball (s i)) ≤
          C * Delta (weighted K V) := by
  obtain ⟨ε₀, C, hε₀, hC, hlevel⟩ := ballsMain_level
  refine ⟨ε₀ / 2, C, half_pos hε₀, hC, ?_⟩
  intro d k hd hk K V hK hnear n s P F hP hF
  obtain ⟨hf, hreal⟩ := ballsMain_near_real hnear
  have hbody : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x) :=
    fun x hx i => ballsMain_ellipsoid (hF x hx i)
  obtain ⟨e, he, hdata⟩ := level_data hd hk hK hf hP hbody
  obtain ⟨hlim, _, happrox⟩ := level_limit hd hk hK hf
  have hsmall : ∀ᶠ t in 𝓝[<] (1 : ℝ), e t < ε₀ :=
    he.eventually (Iio_mem_nhds (hreal.trans_lt (half_lt_self hε₀)))
  have ht₀ : ∀ᶠ t in 𝓝[<] (1 : ℝ), 0 < t :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  have ht₁ : ∀ᶠ t in 𝓝[<] (1 : ℝ), t < 1 :=
    self_mem_nhdsWithin
  have hbound : ∀ᶠ t in 𝓝[<] (1 : ℝ),
      distImages (weighted (shrink t K) fun x => V (t • x)) s
        (fun i => ball (s i)) ≤
      C * Delta (weighted (shrink t K) fun x => V (t • x)) := by
    filter_upwards [ht₀, ht₁, hsmall] with t ht ht' het
    obtain ⟨hKt, hPt, hMt, u, hu, hc, hl, hδ⟩ := hdata t ht ht'
    exact hlevel d k n (shrink t K) (fun x => V (t • x)) s P
      (fun i x => F i (t • x)) u (e t) t⁻¹ hd hk hKt hPt hMt
      (fun i x hx => hF (t • x) (ballsMain_smul_mem ht hx) i)
      hu hc hl hδ het.le
  exact ballsMain_limit hlim hbound
    (happrox (Fin n) s (fun i => ball (s i)) (fun i => ballsMain_ball (s i)))

/-- Theorem 8.1 from Theorem 1.2. -/
theorem balls_of_transfer (h : Theorem12) : Theorem81 := by
  obtain ⟨εt, Ct, hεt, _, _, htransfer⟩ := h
  obtain ⟨εd, C, hεd, hC, hdist⟩ := ballsMain_distance
  refine ⟨min εt εd, C, lt_min hεt hεd, hC, ?_⟩
  intro d k hd hk K V hK hnear n s A E _hs hP hE
  have ht : nearness (weighted K V) ≤ (εt : EReal) :=
    hnear.trans (EReal.coe_le_coe_iff.mpr (min_le_left εt εd))
  have hd' : nearness (weighted K V) ≤ (εd : EReal) :=
    hnear.trans (EReal.coe_le_coe_iff.mpr (min_le_right εt εd))
  have htr := htransfer d k hd hk K V hK ht
  obtain ⟨hgap, heq⟩ := ballsMain_gap hd hk hK htr hP hE
  exact ⟨hgap, hdist d k hd hk K V hK hd' n s A E hP hE, heq⟩

end CubeMarginal
