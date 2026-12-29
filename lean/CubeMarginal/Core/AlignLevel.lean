-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.FamilyBound
public import CubeMarginal.Core.TvBall
public import CubeMarginal.Core.DistSum
public import CubeMarginal.Core.BaseTv
public import CubeMarginal.Core.LevelData
public import CubeMarginal.Core.CubeAxes
public import CubeMarginal.Core.BoxAlign
public import CubeMarginal.Core.BoxContinuous

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

set_option maxHeartbeats 1600000

private lemma alignLevel_cube_eq (d : ℕ) :
    cube d = Metric.closedBall (0 : Vec d) 1 := by
  ext x
  rw [Metric.mem_closedBall, dist_zero_right,
    pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 1)]
  simp [cube, Real.norm_eq_abs]

private lemma alignLevel_closedBall {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] :
    ConvexBody (Metric.closedBall (0 : E) 1) := by
  refine ⟨isCompact_closedBall _ _, convex_closedBall _ _, ?_⟩
  exact ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
    (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1))⟩

private lemma alignLevel_cube_body (d : ℕ) : ConvexBody (cube d) := by
  rw [alignLevel_cube_eq]
  exact alignLevel_closedBall

private lemma alignLevel_image {E G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    {S : Set E} (hS : ConvexBody S) (A : E ≃ₗ[ℝ] G) (c : G) :
    ConvexBody ((fun x => A x + c) '' S) := by
  let e := A.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight c)
  refine ⟨hS.compact.image e.continuous, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨a • x + b • y, hS.convex hx hy ha hb hab, ?_⟩
    change A (a • x + b • y) + c = a • (A x + c) + b • (A y + c)
    rw [map_add, map_smul, map_smul, smul_add, smul_add]
    have hc : a • c + b • c = c := by rw [← add_smul, hab, one_smul]
    calc
      a • A x + b • A y + c =
          a • A x + b • A y + (a • c + b • c) := by rw [hc]
      _ = _ := by abel
  · obtain ⟨x, hx⟩ := hS.interior_nonempty
    have ho : IsOpen (e '' interior S) := e.isOpenMap _ isOpen_interior
    have hs : e '' interior S ⊆ e '' S := image_mono interior_subset
    exact ⟨e x, interior_maximal hs ho ⟨x, hx, rfl⟩⟩

private lemma alignLevel_len_norm {m : ℕ} (x : Vec m) :
    eLen x = ‖(WithLp.linearEquiv 2 ℝ (Vec m)).symm x‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [eLen, sqNorm, Real.norm_eq_abs]

private lemma alignLevel_len_nonneg {m : ℕ} (x : Vec m) : 0 ≤ eLen x :=
  Real.sqrt_nonneg _

private lemma alignLevel_len_triangle {m : ℕ} (x y z : Vec m) :
    eLen (x - y) ≤ eLen (x - z) + eLen (y - z) := by
  let T := (WithLp.linearEquiv 2 ℝ (Vec m)).symm
  have h := norm_sub_le (T (x - z)) (T (y - z))
  rw [← map_sub, sub_sub_sub_cancel_right] at h
  simpa only [alignLevel_len_norm, T] using h

private lemma alignLevel_len_continuous (m : ℕ) :
    Continuous (fun x : Vec m => eLen x) := by
  unfold eLen sqNorm
  fun_prop

private lemma alignLevel_mem_image {α β : Type} {f : α → β}
    (hf : Function.Injective f) {s : Set α} {x : α} :
    f x ∈ f '' s ↔ x ∈ s := by
  constructor
  · rintro ⟨y, hy, he⟩
    rw [← hf he]
    exact hy
  · exact fun hx => ⟨x, hx, rfl⟩

private lemma alignLevel_ball_body (m : ℕ) : ConvexBody (ball m) := by
  let T := WithLp.linearEquiv 2 ℝ (Vec m)
  have he : ball m =
      (fun y => T y + (0 : Vec m)) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) 1 := by
    simp only [add_zero]
    ext x
    obtain ⟨y, rfl⟩ := T.surjective x
    rw [alignLevel_mem_image T.injective, Metric.mem_closedBall,
      dist_zero_right]
    have hn : eLen (T y) = ‖y‖ := by
      rw [alignLevel_len_norm]
      change ‖T.symm (T y)‖ = _
      rw [T.symm_apply_apply]
    rw [← hn]
    change sqNorm (T y) ≤ 1 ↔ Real.sqrt (sqNorm (T y)) ≤ 1
    rw [Real.sqrt_le_iff]
    norm_num
  rw [he]
  exact alignLevel_image alignLevel_closedBall T 0

private def alignLevel_scale (m : ℕ) (s : ℝ) (hs : 0 < s) :
    Vec m ≃ₗ[ℝ] Vec m where
  toFun x := s • x
  invFun x := s⁻¹ • x
  left_inv x := by
    change s⁻¹ • s • x = x
    rw [inv_smul_smul₀ hs.ne']
  right_inv x := by
    change s • s⁻¹ • x = x
    rw [smul_inv_smul₀ hs.ne']
  map_add' x y := smul_add _ _ _
  map_smul' c x := by
    change s • c • x = c • s • x
    exact smul_comm _ _ _

private lemma alignLevel_ball_image (m : ℕ) :
    ∃ B : Vec m ≃ₗ[ℝ] Vec m, B '' ball m = stdBall m := by
  let s := Real.sqrt ((m : ℝ) + 2)
  have hs : 0 < s := by unfold s; positivity
  have hs2 : s ^ 2 = (m : ℝ) + 2 :=
    Real.sq_sqrt (by positivity)
  let B := alignLevel_scale m s hs
  refine ⟨B, ?_⟩
  ext x
  obtain ⟨y, rfl⟩ := B.surjective x
  rw [alignLevel_mem_image B.injective]
  have hy : sqNorm (B y) = s ^ 2 * sqNorm y := by
    change sqNorm (s • y) = _
    simp [sqNorm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  change sqNorm y ≤ 1 ↔ sqNorm (B y) ≤ (m : ℝ) + 2
  rw [hy, ← hs2]
  constructor
  · intro h
    simpa using mul_le_mul_of_nonneg_left h (sq_nonneg s)
  · intro h
    by_contra! h'
    have hh := mul_lt_mul_of_pos_left h' (pow_pos hs 2)
    rw [mul_one] at hh
    exact hh.not_ge h

private lemma alignLevel_cube_image {m : ℕ} (O : Mat m)
    (hO : O ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    ∃ B : Vec m ≃ₗ[ℝ] Vec m, B '' cube m = stdCube O := by
  have h₁ : star O * O = 1 := hO.1
  have h₂ : O * star O = 1 := hO.2
  let T : Vec m ≃ₗ[ℝ] Vec m :=
    { toFun := O.mulVec
      invFun := (star O).mulVec
      left_inv := by
        intro x
        rw [Matrix.mulVec_mulVec, h₁, Matrix.one_mulVec]
      right_inv := by
        intro x
        rw [Matrix.mulVec_mulVec, h₂, Matrix.one_mulVec]
      map_add' := by
        intro x y
        exact Matrix.mulVec_add _ _ _
      map_smul' := by
        intro c x
        change O.mulVec (c • x) = c • O.mulVec x
        rw [Matrix.mulVec_smul] }
  let s := Real.sqrt 3
  have hs : 0 < s := by unfold s; positivity
  let D := alignLevel_scale m s hs
  have he : D '' cube m = {x : Vec m | ∀ i, |x i| ≤ Real.sqrt 3} := by
    ext x
    obtain ⟨y, rfl⟩ := D.surjective x
    rw [alignLevel_mem_image D.injective]
    change (∀ i, |y i| ≤ 1) ↔ ∀ i, |(s • y) i| ≤ s
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs]
    constructor
    · intro h i
      simpa using mul_le_mul_of_nonneg_left (h i) hs.le
    · intro h i
      by_contra! hi
      have hh := mul_lt_mul_of_pos_left hi hs
      rw [mul_one] at hh
      exact hh.not_ge (h i)
  refine ⟨D.trans T, ?_⟩
  unfold stdCube
  rw [← he, Set.image_image] <;> rfl

private lemma alignLevel_stdCube_body {m : ℕ} (O : Mat m)
    (hO : O ∈ Matrix.orthogonalGroup (Fin m) ℝ) :
    ConvexBody (stdCube O) := by
  obtain ⟨B, hB⟩ := alignLevel_cube_image O hO
  rw [← hB]
  simpa only [add_zero] using alignLevel_image (alignLevel_cube_body m) B 0

private lemma alignLevel_volumes (d : ℕ) :
    volume (cube d) = (2 : ℝ≥0∞) ^ d ∧
      volume (openCube d) = (2 : ℝ≥0∞) ^ d := by
  have hc : cube d = Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1) := by
    ext x
    constructor
    · intro hx i _
      exact abs_le.mp (hx i)
    · intro hx i
      exact abs_le.mpr (hx i (Set.mem_univ i))
  have ho : openCube d = Set.univ.pi (fun _ : Fin d => Ioo (-1 : ℝ) 1) := by
    ext x
    simp [openCube, Set.mem_pi, abs_lt]
  constructor
  · rw [hc]
    change Measure.pi (fun _ : Fin d => (volume : Measure ℝ))
      (Set.univ.pi (fun _ : Fin d => Icc (-1 : ℝ) 1)) = _
    rw [Measure.pi_pi]
    norm_num [Real.volume_Icc]
  · rw [ho]
    change Measure.pi (fun _ : Fin d => (volume : Measure ℝ))
      (Set.univ.pi (fun _ : Fin d => Ioo (-1 : ℝ) 1)) = _
    rw [Measure.pi_pi]
    norm_num [Real.volume_Ioo]

private lemma alignLevel_prob (d : ℕ) : IsProbabilityMeasure (cubeProb d) := by
  constructor
  rw [cubeProb, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter, (alignLevel_volumes d).1, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

private lemma alignLevel_ae_open (d : ℕ) : ∀ᵐ x ∂cubeProb d, x ∈ openCube d := by
  have hm : MeasurableSet (openCube d) := by
    have he : openCube d = ⋂ i : Fin d, {x : Vec d | |x i| < 1} := by
      ext x
      simp [openCube]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      (isOpen_lt (continuous_apply i).abs continuous_const).measurableSet
  have hs : openCube d ⊆ cube d := fun _ hx i => (hx i).le
  obtain ⟨hc, ho⟩ := alignLevel_volumes d
  have hz : volume (cube d \ openCube d) = 0 := by
    rw [measure_diff hs hm.nullMeasurableSet (by rw [ho]; finiteness),
      hc, ho, tsub_self]
  rw [ae_iff]
  change cubeProb d (openCube d)ᶜ = 0
  rw [cubeProb, Measure.smul_apply, Measure.restrict_apply hm.compl, inter_comm]
  change ((2 : ℝ≥0∞) ^ d)⁻¹ • volume (cube d \ openCube d) = 0
  rw [hz, smul_zero]

private lemma alignLevel_ae_box {d : ℕ} {r : ℝ} (hr : 1 < r) :
    ∀ᵐ x ∂cubeProb d, x ∈ box d r := by
  filter_upwards [alignLevel_ae_open d] with x hx
  exact fun i => (hx i).trans hr

private lemma alignLevel_integrable {d : ℕ} {r : ℝ} (hr : 1 < r)
    {f : Vec d → ℝ} (hf : ContinuousOn f (box d r)) :
    Integrable f (cubeProb d) := by
  have hs : cube d ⊆ box d r := fun _ hx i => lt_of_le_of_lt (hx i) hr
  have hi : IntegrableOn f (cube d) :=
    (hf.mono hs).integrableOn_compact (alignLevel_cube_body d).compact
  unfold cubeProb
  exact hi.smul_measure (by finiteness)

private lemma alignLevel_integral_le {d : ℕ} {f g : Vec d → ℝ}
    (hg : Integrable g (cubeProb d)) (hf : ∀ x, 0 ≤ f x)
    (h : ∀ᵐ x ∂cubeProb d, f x ≤ g x) :
    (∫ x, f x ∂cubeProb d) ≤ ∫ x, g x ∂cubeProb d := by
  by_cases hi : Integrable f (cubeProb d)
  · exact integral_mono_ae hi hg h
  · rw [integral_undef hi]
    apply integral_nonneg_of_ae
    filter_upwards [h] with x hx
    exact (hf x).trans hx

private lemma alignLevel_choose {d : ℕ} {f : Vec d → ℝ}
    (hf : Integrable f (cubeProb d)) {P : Vec d → Prop}
    (hP : ∀ᵐ x ∂cubeProb d, P x) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y, P y ∧ f y ≤ (∫ x, f x ∂cubeProb d) + δ := by
  letI := alignLevel_prob d
  by_contra! h
  let c := (∫ x, f x ∂cubeProb d) + δ
  have hc : ∀ᵐ x ∂cubeProb d, c ≤ f x := by
    filter_upwards [hP] with x hx
    exact (h x hx).le
  have hh := integral_mono_ae (integrable_const c) hf hc
  have he : (∫ _ : Vec d, c ∂cubeProb d) = c := by simp
  rw [he] at hh
  unfold c at hh
  linarith

private lemma alignLevel_mass {d k : ℕ} {p : Vec d × Vec k → ℝ}
    (hp : EvenLogConcaveDensity p) (hb : CubeBase p) :
    (∫ x, relDensity p x ∂cubeProb d) = 1 := by
  have hi : Integrable p (volume.prod volume) := by
    by_contra h
    have h0 : (∫ z, p z) = 0 := integral_undef h
    linarith [hp.mass]
  have hm : (∫ x, marginal p x) = 1 := by
    unfold marginal
    rw [← integral_prod p hi]
    exact hp.mass
  have hmc : MeasurableSet (cube d) := (alignLevel_cube_body d).compact.measurableSet
  have hr : (∫ x in cube d, marginal p x) = 1 := by
    rw [← integral_indicator hmc]
    refine Eq.trans (integral_congr_ae ?_) hm
    filter_upwards [hb.supported] with x hx
    by_cases h : x ∈ cube d
    · simp [h]
    · simp [h, hx h]
  unfold cubeProb relDensity
  rw [integral_smul_measure, integral_const_mul, hr]
  simp [ENNReal.toReal_inv, ENNReal.toReal_pow]

private lemma alignLevel_density {d k : ℕ} {p : Vec d × Vec k → ℝ}
    (hp : EvenLogConcaveDensity p) (hb : CubeBase p)
    {u : Vec d → ℝ} (hu : ∀ x ∈ openCube d, u x = logRatio p x) :
    (∫ x, |relDensity p x - 1| ∂cubeProb d) =
      ∫ x, |Real.exp (u x) / (∫ y, Real.exp (u y) ∂cubeProb d) - 1| ∂cubeProb d := by
  let b := ∫ z, Real.log (relDensity p z) ∂cubeProb d
  have he : (fun x => Real.exp (u x)) =ᵐ[cubeProb d]
      (fun x => relDensity p x * Real.exp (-b)) := by
    filter_upwards [alignLevel_ae_open d] with x hx
    have hpos : 0 < relDensity p x := by
      unfold relDensity
      exact mul_pos (by positivity) (hb.positive x hx)
    rw [hu x hx]
    change Real.exp (Real.log (relDensity p x) - b) = _
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hpos]
  have hZ : (∫ x, Real.exp (u x) ∂cubeProb d) = Real.exp (-b) := by
    rw [integral_congr_ae he, integral_mul_const, alignLevel_mass hp hb, one_mul]
  rw [hZ]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx, mul_div_cancel_right₀ _ (Real.exp_pos _).ne']

private lemma alignLevel_adjust_moving {d m : ℕ} {r : ℝ}
    {F : Vec d → Set (Vec m)} (h : MovingBody r F)
    (A : Vec m ≃ₗ[ℝ] Vec m) (L : Vec d →ₗ[ℝ] Vec m) :
    MovingBody r (adjust A L F) := by
  constructor
  · intro x hx
    simpa only [adjust, sub_eq_add_neg] using alignLevel_image (h.body x hx) A (-L x)
  · rintro a ha b hb t ht _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    refine ⟨(1 - t) • y + t • z, h.moving a ha b hb t ht y hy z hz, ?_⟩
    simp only [map_add, map_smul, smul_sub]
    abel
  · intro x hx y
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨-z, (h.symm x hx z).mp hz, ?_⟩
      change A (-z) - L (-x) = -(A z - L x)
      rw [map_neg, map_neg]
      abel
    · rintro ⟨z, hz, he⟩
      refine ⟨-z, (h.symm x hx (-z)).mpr (by simpa using hz), ?_⟩
      change A z - L (-x) = -y at he
      change A (-z) - L x = y
      rw [map_neg] at he
      rw [map_neg]
      calc
        -A z - L x = -(A z - -L x) := by abel
        _ = y := by rw [he, neg_neg]

private lemma alignLevel_adjust_ellipsoid {d m : ℕ}
    {F : Vec d → Set (Vec m)} (A : Vec m ≃ₗ[ℝ] Vec m)
    (L : Vec d →ₗ[ℝ] Vec m) {x : Vec d} (h : Ellipsoid (F x)) :
    Ellipsoid (adjust A L F x) := by
  obtain ⟨T, c, hc⟩ := h
  refine ⟨T.trans A, A c - L x, ?_⟩
  rw [adjust, hc, Set.image_image]
  apply congrArg (fun f : Vec m → Vec m => f '' ball m)
  funext y
  simp only [Function.comp_apply, map_add, LinearEquiv.trans_apply]
  abel

private lemma alignLevel_adjust_box {d m : ℕ}
    {F : Vec d → Set (Vec m)} (A : Vec m ≃ₗ[ℝ] Vec m)
    (L : Vec d →ₗ[ℝ] Vec m) {x : Vec d} (h : ConvexBody (F x)) :
    boxDist (adjust A L F x) = boxDist (F x) := by
  simpa only [adjust, sub_eq_add_neg] using boxDist_image A (-L x) h

private lemma alignLevel_flat {m : ℕ} (A : Mat m) :
    eLen (flat A) = Real.sqrt (frobSq A) := by
  unfold eLen sqNorm flat frobSq
  congr 1
  have hh := Equiv.sum_comp
    (finProdFinEquiv : Fin m × Fin m ≃ Fin (m * m)).symm
    (fun p : Fin m × Fin m => A p.1 p.2 ^ 2)
  rw [Fintype.sum_prod_type] at hh
  exact hh

private def alignLevel_center {d m : ℕ} (H : Vec d → Set (Vec m)) : Vec (m ^ 4) :=
  fun p => ∫ y, fourth (H y) p ∂cubeProb d

private def alignLevel_trace {d m : ℕ} (H : Vec d → Set (Vec m)) (x : Vec d) : ℝ :=
  |(matLog (cov (unif (H x)))).trace|

private def alignLevel_cost {d m : ℕ} (r₀ : ℕ) (H : Vec d → Set (Vec m)) : ℝ :=
  (∫ x, alignLevel_trace H x ∂cubeProb d) +
  (∫ x, eLen (secLog H x) ∂cubeProb d) +
  (∫ x, eLen (secMean H x) ∂cubeProb d) +
  (if m ≤ r₀ then
    ∫ x, eLen (fourth (H x) - alignLevel_center H) ∂cubeProb d
   else 0)

private lemma alignLevel_cost_nonneg {d m : ℕ} (r₀ : ℕ)
    (H : Vec d → Set (Vec m)) : 0 ≤ alignLevel_cost r₀ H := by
  unfold alignLevel_cost
  refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
  · exact integral_nonneg fun x => abs_nonneg _
  · exact integral_nonneg fun x => alignLevel_len_nonneg _
  · exact integral_nonneg fun x => alignLevel_len_nonneg _
  · split
    · exact integral_nonneg fun x => alignLevel_len_nonneg _
    · exact le_rfl

private lemma alignLevel_int_facts {d m : ℕ} {r : ℝ} (hr : 1 < r)
    {H : Vec d → Set (Vec m)} (hH : MovingBody r H) :
    Integrable (alignLevel_trace H) (cubeProb d) ∧
    Integrable (fun x => eLen (secLog H x)) (cubeProb d) ∧
    Integrable (fun x => eLen (secMean H x)) (cubeProb d) ∧
    Integrable (fun x => eLen (fourth (H x) - alignLevel_center H)) (cubeProb d) := by
  obtain ⟨_, _, hm, hl, hf, _⟩ := moving_facts hr hH
  have ht : Continuous (fun v : Vec (m * m) =>
      |∑ i : Fin m, v (finProdFinEquiv (i, i))|) := by
    fun_prop
  refine ⟨alignLevel_integrable hr ?_, alignLevel_integrable hr ?_,
    alignLevel_integrable hr ?_, alignLevel_integrable hr ?_⟩
  · have he : alignLevel_trace H = fun x =>
        |∑ i : Fin m, secLog H x (finProdFinEquiv (i, i))| := by
      funext x
      simp [alignLevel_trace, Matrix.trace, secLog, flat]
    rw [he]
    exact ht.comp_continuousOn hl
  · exact (alignLevel_len_continuous _).comp_continuousOn hl
  · exact (alignLevel_len_continuous _).comp_continuousOn hm
  · exact (alignLevel_len_continuous _).comp_continuousOn
      (hf.sub continuousOn_const)

private def alignLevel_weight {m : ℕ} (X : Set (Vec m)) (g : ℝ)
    (z : Vec (m ^ 4)) : ℝ :=
  g + eLen (flat (matLog (cov (unif X)))) + eLen (mean (unif X)) +
    eLen (fourth X - z)

private lemma alignLevel_g_nonneg {m : ℕ} {a g : ℝ} (ha : 0 < a)
    {X : Set (Vec m)} (h : boxDist X ≤ a * g) : 0 ≤ g := by
  by_contra! hg
  exact (mul_neg_of_pos_of_neg ha hg).not_ge ((boxDist_nonneg X).trans h)

private lemma alignLevel_arith {t u v p q s w b C : ℝ}
    (ht : t ≤ 1) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hs : 0 ≤ s) (hw : 0 ≤ w)
    (hC : 0 < C) (h₁ : t ≤ u + C * b)
    (h₂ : b ≤ p + s + (q + w)) :
    t ≤ (1 + C) * ((u + min 1 p + s) + (v + min 1 q + w)) := by
  have hp' : 0 ≤ min 1 p := le_min zero_le_one hp
  have hq' : 0 ≤ min 1 q := le_min zero_le_one hq
  have hbig : 1 ≤ (u + min 1 p + s) + (v + min 1 q + w) →
      t ≤ (1 + C) * ((u + min 1 p + s) + (v + min 1 q + w)) := by
    intro h
    exact ht.trans (h.trans (le_mul_of_one_le_left
      (zero_le_one.trans h) (by linarith)))
  by_cases h : 1 ≤ p
  · apply hbig
    rw [min_eq_left h]
    linarith
  by_cases h' : 1 ≤ q
  · apply hbig
    rw [min_eq_left h']
    linarith
  rw [min_eq_right (le_of_not_ge h), min_eq_right (le_of_not_ge h')]
  have hh := mul_le_mul_of_nonneg_left h₂ hC.le
  nlinarith only [h₁, hh, hu, hv, hp, hq, hs, hw,
    mul_nonneg hC.le hu, mul_nonneg hC.le hv]

private lemma alignLevel_compare {m : ℕ} {C : ℝ} (hC : 0 < C)
    (haxes : ∀ O₁ O₂ : Mat m,
      O₁ ∈ Matrix.orthogonalGroup (Fin m) ℝ →
      O₂ ∈ Matrix.orthogonalGroup (Fin m) ℝ →
      tv (unif (stdCube O₁)) (unif (stdCube O₂)) ≤
        C * eLen (fourth (stdCube O₁) - fourth (stdCube O₂)))
    {X Y : Set (Vec m)} (hX : ConvexBody X)
    {O P : Mat m} (hO : O ∈ Matrix.orthogonalGroup (Fin m) ℝ)
    (hP : P ∈ Matrix.orthogonalGroup (Fin m) ℝ) (z : Vec (m ^ 4)) :
    tv (unif X) (unif (stdCube P)) ≤ (1 + C) *
      ((tv (unif X) (unif (stdCube O)) +
          min 1 (eLen (fourth (stdCube O) - fourth X)) + eLen (fourth X - z)) +
        (tv (unif Y) (unif (stdCube P)) +
          min 1 (eLen (fourth (stdCube P) - fourth Y)) + eLen (fourth Y - z))) := by
  have hO' := alignLevel_stdCube_body O hO
  have hP' := alignLevel_stdCube_body P hP
  have htri := tv_triangle (unif_facts hX).2.2.1 (unif_facts hO').2.2.1
    (unif_facts hP').2.2.1
  have h₁ := htri.trans (add_le_add_right (haxes O P hO hP)
    (tv (unif X) (unif (stdCube O))))
  have h₂ : eLen (fourth (stdCube O) - fourth (stdCube P)) ≤
      eLen (fourth (stdCube O) - fourth X) + eLen (fourth X - z) +
      (eLen (fourth (stdCube P) - fourth Y) + eLen (fourth Y - z)) := by
    have h₃ := alignLevel_len_triangle (fourth (stdCube O)) (fourth (stdCube P)) z
    have h₄ := alignLevel_len_triangle (fourth (stdCube O)) z (fourth X)
    have h₅ := alignLevel_len_triangle (fourth (stdCube P)) z (fourth Y)
    have hrev (v : Vec (m ^ 4)) : eLen (z - v) = eLen (v - z) := by
      rw [← neg_sub v z]
      simp only [alignLevel_len_norm, map_neg, norm_neg]
    rw [hrev (fourth X)] at h₄
    rw [hrev (fourth Y)] at h₅
    exact h₃.trans (add_le_add h₄ h₅)
  exact alignLevel_arith (tv_unif_le_one hX hP') (tv_nonneg _ _)
    (tv_nonneg _ _) (alignLevel_len_nonneg _) (alignLevel_len_nonneg _)
    (alignLevel_len_nonneg _) (alignLevel_len_nonneg _) hC h₁ h₂

private lemma alignLevel_point (m : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ D : ℝ, 0 < D ∧ ∀ (z : Vec (m ^ 4)) (δ : ℝ), 0 < δ →
      ∀ (Y : Set (Vec m)) (g : ℝ), ConvexBody Y → boxDist Y ≤ a * g →
      ∃ B : Vec m ≃ₗ[ℝ] Vec m, ∀ (X : Set (Vec m)) (f : ℝ),
        ConvexBody X → boxDist X ≤ a * f →
        tv (unif X) (unif (B '' cube m)) ≤
          D * ((alignLevel_weight X f z + δ) + (alignLevel_weight Y g z + δ)) := by
  obtain ⟨P, hP, hbox⟩ := box_align m a ha
  obtain ⟨Q, hQ, haxes⟩ := cube_axes m
  refine ⟨(1 + Q) * (1 + P), by positivity, ?_⟩
  intro z δ hδ
  have aux : ∀ (X : Set (Vec m)) (f : ℝ), ConvexBody X → boxDist X ≤ a * f →
      ∃ O ∈ Matrix.orthogonalGroup (Fin m) ℝ,
        tv (unif X) (unif (stdCube O)) +
          min 1 (eLen (fourth (stdCube O) - fourth X)) + eLen (fourth X - z) ≤
          (1 + P) * (alignLevel_weight X f z + δ) := by
    intro X f hX hf
    obtain ⟨O, hO, ho⟩ := hbox X f hX hf δ hδ
    refine ⟨O, hO, ?_⟩
    unfold alignLevel_weight
    rw [alignLevel_flat]
    have hf' := alignLevel_g_nonneg ha hf
    have hm := alignLevel_len_nonneg (mean (unif X))
    have hl := Real.sqrt_nonneg (frobSq (matLog (cov (unif X))))
    have hd := alignLevel_len_nonneg (fourth X - z)
    nlinarith only [ho, hf', hm, hl, mul_nonneg hP.le hd, mul_nonneg hP.le hδ.le]
  intro Y g hY hg
  obtain ⟨O₂, hO₂, hy⟩ := aux Y g hY hg
  obtain ⟨B, hB⟩ := alignLevel_cube_image O₂ hO₂
  refine ⟨B, ?_⟩
  intro X f hX hf
  obtain ⟨O₁, hO₁, hx⟩ := aux X f hX hf
  rw [hB]
  have hcomp := alignLevel_compare hQ haxes (Y := Y) hX hO₁ hO₂ z
  refine hcomp.trans ?_
  rw [mul_assoc, mul_add (1 + P)]
  exact mul_le_mul_of_nonneg_left (add_le_add hx hy) (by positivity)

private lemma alignLevel_cube_bound (m : ℕ) (a : ℝ) (ha : 0 < a) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d r₀ : ℕ) (r : ℝ) (H : Vec d → Set (Vec m))
      (g : Vec d → ℝ) (δ : ℝ), m ≤ r₀ → 1 < r → MovingBody r H →
      Integrable g (cubeProb d) → (∀ᵐ x ∂cubeProb d, boxDist (H x) ≤ a * g x) →
      0 < δ → ∃ B : Vec m ≃ₗ[ℝ] Vec m,
        (∫ x, tv (unif (H x)) (unif (B '' cube m)) ∂cubeProb d) ≤
          D * (alignLevel_cost r₀ H + (∫ x, g x ∂cubeProb d) + δ) := by
  obtain ⟨D, hD, hp⟩ := alignLevel_point m a ha
  refine ⟨3 * D, by positivity, ?_⟩
  intro d r₀ r H g δ hm hr hH hg hbox hδ
  letI := alignLevel_prob d
  let z := alignLevel_center H
  let w := fun x => alignLevel_weight (H x) (g x) z
  obtain ⟨ht, hl, hu, hf⟩ := alignLevel_int_facts hr hH
  have hw : Integrable w (cubeProb d) :=
    ((hg.add hl).add hu).add hf
  have hgood : ∀ᵐ x ∂cubeProb d, ConvexBody (H x) ∧ boxDist (H x) ≤ a * g x := by
    filter_upwards [alignLevel_ae_box (d := d) hr, hbox] with x hx hb
    exact ⟨hH.body x hx, hb⟩
  obtain ⟨y, ⟨hy, hby⟩, hwy⟩ := alignLevel_choose hw hgood hδ
  obtain ⟨B, hB⟩ := hp z δ hδ (H y) (g y) hy hby
  refine ⟨B, ?_⟩
  have hi : Integrable (fun x => D * ((w x + δ) + (w y + δ))) (cubeProb d) :=
    ((hw.add (integrable_const δ)).add (integrable_const (w y + δ))).const_mul D
  have hle : ∀ᵐ x ∂cubeProb d, tv (unif (H x)) (unif (B '' cube m)) ≤
      D * ((w x + δ) + (w y + δ)) := by
    filter_upwards [hgood] with x hx
    exact hB (H x) (g x) hx.1 hx.2
  refine (alignLevel_integral_le hi (fun x => tv_nonneg _ _) hle).trans ?_
  have hwint : (∫ x, w x ∂cubeProb d) ≤
      alignLevel_cost r₀ H + (∫ x, g x ∂cubeProb d) := by
    change (∫ x, g x + eLen (secLog H x) + eLen (secMean H x) +
      eLen (fourth (H x) - alignLevel_center H) ∂cubeProb d) ≤ _
    have hgl : Integrable (fun x => g x + eLen (secLog H x)) (cubeProb d) :=
      hg.add hl
    have hglu : Integrable
        (fun x => g x + eLen (secLog H x) + eLen (secMean H x)) (cubeProb d) :=
      hgl.add hu
    rw [integral_add hglu hf, integral_add hgl hu, integral_add hg hl]
    unfold alignLevel_cost
    rw [if_pos hm]
    have hn : 0 ≤ ∫ x, alignLevel_trace H x ∂cubeProb d :=
      integral_nonneg fun x => abs_nonneg _
    linarith
  have hgn : 0 ≤ ∫ x, g x ∂cubeProb d := by
    apply integral_nonneg_of_ae
    filter_upwards [hbox] with x hx
    exact alignLevel_g_nonneg ha hx
  have hcn := alignLevel_cost_nonneg r₀ H
  have hwδ : Integrable (fun x => w x + δ) (cubeProb d) :=
    hw.add (integrable_const δ)
  rw [integral_const_mul, integral_add hwδ (integrable_const (w y + δ)),
    integral_add hw (integrable_const δ)]
  simp only [integral_const, probReal_univ, one_smul]
  calc
    D * ((∫ x, w x ∂cubeProb d) + δ + (w y + δ)) ≤
        D * (3 * (alignLevel_cost r₀ H + (∫ x, g x ∂cubeProb d) + δ)) := by
      apply mul_le_mul_of_nonneg_left _ hD.le
      linarith
    _ = _ := by ring

private lemma alignLevel_ball_bound :
    ∃ D : ℝ, 0 < D ∧ ∀ (d m r₀ : ℕ) (r : ℝ) (H : Vec d → Set (Vec m)),
      1 < r → MovingBody r H → (∀ x ∈ box d r, Ellipsoid (H x)) →
      ∃ B : Vec m ≃ₗ[ℝ] Vec m,
        (∫ x, tv (unif (H x)) (unif (B '' ball m)) ∂cubeProb d) ≤
          D * alignLevel_cost r₀ H := by
  obtain ⟨D, hD, hball⟩ := tv_ellipsoid_ball
  refine ⟨D, hD, ?_⟩
  intro d m r₀ r H hr hH he
  obtain ⟨B, hB⟩ := alignLevel_ball_image m
  refine ⟨B, ?_⟩
  rw [hB]
  obtain ⟨ht, hl, hm, _⟩ := alignLevel_int_facts hr hH
  have hi : Integrable (fun x => D * (eLen (secMean H x) +
      eLen (secLog H x) + alignLevel_trace H x)) (cubeProb d) :=
    ((hm.add hl).add ht).const_mul D
  have hle : ∀ᵐ x ∂cubeProb d, tv (unif (H x)) (unif (stdBall m)) ≤
      D * (eLen (secMean H x) + eLen (secLog H x) + alignLevel_trace H x) := by
    filter_upwards [alignLevel_ae_box (d := d) hr] with x hx
    unfold secMean secLog alignLevel_trace
    rw [alignLevel_flat]
    exact hball m (H x) (he x hx)
  refine (alignLevel_integral_le hi (fun x => tv_nonneg _ _) hle).trans ?_
  have hml : Integrable
      (fun x => eLen (secMean H x) + eLen (secLog H x)) (cubeProb d) :=
    hm.add hl
  rw [integral_const_mul, integral_add hml ht, integral_add hm hl]
  apply mul_le_mul_of_nonneg_left _ hD.le
  unfold alignLevel_cost
  split
  · have hn : 0 ≤ ∫ x, eLen (fourth (H x) - alignLevel_center H) ∂cubeProb d :=
      integral_nonneg fun x => alignLevel_len_nonneg _
    linarith
  · linarith

private lemma alignLevel_sum_bound {d : ℕ} {ι : Type} [Fintype ι]
    {s : ι → ℕ} (r₀ : ℕ) (H : (i : ι) → Vec d → Set (Vec (s i))) (b : ℝ)
    (ht : ∑ i, (∫ x, |(matLog (cov (unif (H i x)))).trace| ∂cubeProb d) ≤ b)
    (hl : ∑ i, (∫ x, eLen (secLog (H i) x) ∂cubeProb d) ≤ b)
    (hm : ∑ i, (∫ x, eLen (secMean (H i) x) ∂cubeProb d) ≤ b)
    (hf : ∑ i, (if s i ≤ r₀ then ∫ x, eLen (fourth (H i x) -
        fun p => ∫ y, fourth (H i y) p ∂cubeProb d) ∂cubeProb d else 0) ≤ b) :
    ∑ i, alignLevel_cost r₀ (H i) ≤ 4 * b := by
  unfold alignLevel_cost alignLevel_trace alignLevel_center
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith only [ht, hl, hm, hf]

private lemma alignLevel_limit {x b D t : ℝ} (hD : 0 < D) (ht : 0 ≤ t)
    (h : ∀ δ : ℝ, 0 < δ → x ≤ b + D * (t * δ)) : x ≤ b := by
  by_contra! hx
  let δ := (x - b) / (D * t + 1)
  have hden : 0 < D * t + 1 := by positivity
  have hδ : 0 < δ := div_pos (sub_pos.mpr hx) hden
  have he : δ * (D * t + 1) = x - b := div_mul_cancel₀ _ hden.ne'
  have hh := h δ hδ
  nlinarith only [he, hh, hδ]

/-- One fixed reference for every factor. The cost `g i` bounds the distance of the section
from the parallelepipeds. The threshold does not depend on the constant `a`. -/
theorem align_level (r₀ : ℕ) : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧
    ∀ (d k : ℕ), 1 ≤ d → 1 ≤ k → ∀ (K : Set (Vec d × Vec k)) (V : Vec d → ℝ), BodyData K V →
    ∀ (N m : ℕ) (n : Fin N → ℕ) (l : Fin m → ℕ) (E : Sum' (Sum.elim n l) ≃ₗ[ℝ] Vec k)
      (F : (i : Fin N ⊕ Fin m) → Vec d → Set (Vec (Sum.elim n l i))) (r ε : ℝ) (u : Vec d → ℝ)
      (g : Fin N → Vec d → ℝ),
      (∀ i, n i ≤ r₀) → ProductSections K (Sum.elim n l) E F → (∀ i, MovingBody r (F i)) →
      (∀ j, ∀ x ∈ box d r, Ellipsoid (F (.inr j) x)) → EvenProfile u ε r →
      ConcaveOn ℝ (box d r) (fun x => u x - ∑ i, volLog (F i) x) →
      (∀ x ∈ openCube d, u x = logRatio (weighted K V) x) → ε ≤ ε₀ →
      (∀ i, Integrable (g i) (cubeProb d)) →
      (∀ᵐ x ∂cubeProb d, ∀ i, boxDist (F (.inl i) x) ≤ a * g i x) →
        distImages (weighted K V) (Sum.elim n l) (reference n l) ≤
          C * (deltaOf u + ∑ i, ∫ x, g i x ∂cubeProb d) := by
  classical
  obtain ⟨ε₁, C₁, hε₁, hC₁, hfamily⟩ := family_bound r₀
  obtain ⟨ε₂, C₂, hε₂, hC₂, hbase⟩ := base_tv
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro a ha
  choose D hD hcube using fun q => alignLevel_cube_bound q a ha
  obtain ⟨Db, hDb, hball⟩ := alignLevel_ball_bound
  let M := Db + ∑ q ∈ Finset.range (r₀ + 1), D q
  have hsumD : 0 ≤ ∑ q ∈ Finset.range (r₀ + 1), D q :=
    Finset.sum_nonneg fun q _ => (hD q).le
  have hM : 0 < M := add_pos_of_pos_of_nonneg hDb hsumD
  have hMb : Db ≤ M := le_add_of_nonneg_right hsumD
  have hMc : ∀ q ≤ r₀, D q ≤ M := by
    intro q hq
    have hmem : q ∈ Finset.range (r₀ + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le hq)
    have hle : D q ≤ ∑ j ∈ Finset.range (r₀ + 1), D j :=
      Finset.single_le_sum (fun j _ => (hD j).le) hmem
    exact hle.trans (le_add_of_nonneg_left hDb.le)
  refine ⟨C₂ + M * (4 * C₁ + 1), by positivity, ?_⟩
  intro d k hd hk K V hK N m n l E F r ε u g hn hP hF hell hu hconc hlog hε hg hbox
  have hr := hu.one_lt
  have hkind : ∀ i : Fin N ⊕ Fin m,
      (∀ x ∈ box d r, Ellipsoid (F i x)) ∨ Sum.elim n l i ≤ r₀ := by
    rintro (i | j)
    · exact Or.inr (hn i)
    · exact Or.inl (hell j)
  obtain ⟨A, L, ht, hl, hm, hf, _⟩ :=
    hfamily d (Fin N ⊕ Fin m) (Sum.elim n l) r ε u F hF hkind hu hconc
      (hε.trans (min_le_left _ _))
  let H : (i : Fin N ⊕ Fin m) → Vec d → Set (Vec (Sum.elim n l i)) :=
    fun i => adjust (A i) (L i) (F i)
  have hH : ∀ i, MovingBody r (H i) :=
    fun i => alignLevel_adjust_moving (hF i) (A i) (L i)
  have hcost : ∑ i, alignLevel_cost r₀ (H i) ≤ 4 * (C₁ * deltaOf u) :=
    alignLevel_sum_bound r₀ H (C₁ * deltaOf u) ht hl hm hf
  have hbody : ∀ x ∈ openCube d, ∀ i, ConvexBody (F i x) := by
    intro x hx i
    exact (hF i).body x (fun j => (hx j).trans hr)
  have hR : ∀ i, ConvexBody (reference n l i) := by
    rintro (i | j)
    · exact alignLevel_cube_body (n i)
    · exact alignLevel_ball_body (l j)
  have hbox' : ∀ i : Fin N, ∀ᵐ x ∂cubeProb d,
      boxDist (H (.inl i) x) ≤ a * g i x := by
    intro i
    filter_upwards [hbox, alignLevel_ae_box (d := d) hr] with x hx hx'
    change boxDist (adjust (A (.inl i)) (L (.inl i)) (F (.inl i)) x) ≤ _
    rw [alignLevel_adjust_box _ _ ((hF (.inl i)).body x hx')]
    exact hx i
  let G : Fin N ⊕ Fin m → ℝ :=
    Sum.elim (fun i => ∫ x, g i x ∂cubeProb d) (fun _ => 0)
  have hG : ∀ i, 0 ≤ G i := by
    rintro (i | j)
    · change 0 ≤ ∫ x, g i x ∂cubeProb d
      apply integral_nonneg_of_ae
      filter_upwards [hbox' i] with x hx
      exact alignLevel_g_nonneg ha hx
    · exact le_rfl
  have hGsum : ∑ i, G i = ∑ i, ∫ x, g i x ∂cubeProb d := by
    simp [G, Fintype.sum_sum_type]
  have hgn : 0 ≤ ∑ i, ∫ x, g i x ∂cubeProb d := by
    rw [← hGsum]
    exact Finset.sum_nonneg fun i _ => hG i
  obtain ⟨hp, hb, _, _⟩ := weighted_spec hd hk hK
  have hbase' : (∫ x, |relDensity (weighted K V) x - 1| ∂cubeProb d) ≤
      C₂ * deltaOf u := by
    rw [alignLevel_density hp hb hlog]
    exact (hbase d u ε r hu (hε.trans (min_le_right _ _))).2
  have hΔ : 0 ≤ deltaOf u := by
    have hn' : 0 ≤ C₂ * deltaOf u :=
      (integral_nonneg fun x => abs_nonneg _).trans hbase'
    by_contra! hneg
    exact (mul_neg_of_pos_of_neg hC₂ hneg).not_ge hn'
  have hmain : distImages (weighted K V) (Sum.elim n l) (reference n l) ≤
      C₂ * deltaOf u +
        M * (4 * (C₁ * deltaOf u) + ∑ i, ∫ x, g i x ∂cubeProb d) := by
    apply alignLevel_limit hM
      (show 0 ≤ (Fintype.card (Fin N ⊕ Fin m) : ℝ) by positivity)
    intro δ hδ
    have hfactor : ∀ i : Fin N ⊕ Fin m,
        ∃ B : Vec (Sum.elim n l i) ≃ₗ[ℝ] Vec (Sum.elim n l i),
          (∫ x, tv (unif (H i x)) (unif (B '' reference n l i)) ∂cubeProb d) ≤
            M * (alignLevel_cost r₀ (H i) + G i + δ) := by
      rintro (i | j)
      · obtain ⟨B, hB⟩ := hcube (n i) d r₀ r (H (.inl i)) (g i) δ
          (hn i) hr (hH (.inl i)) (hg i) (hbox' i) hδ
        refine ⟨B, hB.trans ?_⟩
        exact mul_le_mul_of_nonneg_right (hMc (n i) (hn i))
          (add_nonneg (add_nonneg (alignLevel_cost_nonneg r₀ (H (.inl i)))
            (hG (.inl i))) hδ.le)
      · have he : ∀ x ∈ box d r, Ellipsoid (H (.inr j) x) := by
          intro x hx
          exact alignLevel_adjust_ellipsoid (A (.inr j)) (L (.inr j)) (hell j x hx)
        obtain ⟨B, hB⟩ := hball d (l j) r₀ r (H (.inr j)) hr (hH (.inr j)) he
        refine ⟨B, hB.trans ?_⟩
        have hc := alignLevel_cost_nonneg r₀ (H (.inr j))
        exact (mul_le_mul_of_nonneg_right hMb hc).trans
          (mul_le_mul_of_nonneg_left
            ((le_add_of_nonneg_right (hG (.inr j))).trans
              (le_add_of_nonneg_right hδ.le)) hM.le)
    choose B hB using hfactor
    have htotal : ∑ i, (∫ x, tv (unif (H i x))
          (unif (B i '' reference n l i)) ∂cubeProb d) ≤
        M * (4 * (C₁ * deltaOf u) + (∑ i, ∫ x, g i x ∂cubeProb d) +
          (Fintype.card (Fin N ⊕ Fin m) : ℝ) * δ) := by
      refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hB i)).trans ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
        hGsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_left
        (add_le_add (add_le_add hcost le_rfl) le_rfl) hM.le
    have hdist := dist_le_sum hd hk hK hP hbody A B L hR
    refine hdist.trans ?_
    refine (add_le_add hbase' htotal).trans ?_
    exact le_of_eq (by ring)
  refine hmain.trans ?_
  have hn₁ := mul_nonneg hC₂.le hgn
  have hn₂ := mul_nonneg hM.le hΔ
  have hn₃ := mul_nonneg (mul_nonneg hM.le hC₁.le) hgn
  nlinarith only [hn₁, hn₂, hn₃]

end CubeMarginal
