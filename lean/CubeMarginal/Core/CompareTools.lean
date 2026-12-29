-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.SetupTools
public import CubeMarginal.Core.MainTools
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.MatrixLogContinuous

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace CubeMarginal

/-! # Tools for the comparison on the random chord -/

/-- The Cauchy–Schwarz inequality with given bounds. -/
theorem integral_mul_le_of_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g : X → ℝ}
    (hf : Integrable (fun x => f x ^ 2) μ) (hg : Integrable (fun x => g x ^ 2) μ)
    (hfg : Integrable (fun x => f x * g x) μ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : (∫ x, f x ^ 2 ∂μ) ≤ a ^ 2) (h2 : (∫ x, g x ^ 2 ∂μ) ≤ b ^ 2) :
    (∫ x, f x * g x ∂μ) ≤ a * b := by
  have key {s : ℝ} (hs : 0 < s) : (∫ x, f x * g x ∂μ) ≤ (a + s) * (b + s) := by
    have ha' : 0 < a + s := by linarith
    have hb' : 0 < b + s := by linarith
    set l : ℝ := (b + s) / (a + s) with hl
    have hl0 : 0 < l := by positivity
    have hpt (x : X) : f x * g x ≤ l / 2 * f x ^ 2 + l⁻¹ / 2 * g x ^ 2 := by
      have h4 : 0 ≤ l⁻¹ / 2 * (l * f x - g x) ^ 2 := by positivity
      have h5 : l⁻¹ / 2 * (l * f x - g x) ^ 2 =
          l / 2 * f x ^ 2 - f x * g x + l⁻¹ / 2 * g x ^ 2 := by field_simp; ring
      linarith
    have i1 := hf.const_mul (l / 2)
    have i2 := hg.const_mul (l⁻¹ / 2)
    have i3 : Integrable (fun x => l / 2 * f x ^ 2 + l⁻¹ / 2 * g x ^ 2) μ := i1.add i2
    have hi := integral_mono hfg i3 hpt
    rw [integral_add i1 i2, integral_const_mul, integral_const_mul] at hi
    have h3 : a ^ 2 ≤ (a + s) ^ 2 := pow_le_pow_left₀ ha (by linarith) 2
    have h4 : b ^ 2 ≤ (b + s) ^ 2 := pow_le_pow_left₀ hb (by linarith) 2
    calc _ ≤ l / 2 * (a + s) ^ 2 + l⁻¹ / 2 * (b + s) ^ 2 := by
          refine hi.trans (add_le_add ?_ ?_)
          · exact mul_le_mul_of_nonneg_left (h1.trans h3) (by positivity)
          · exact mul_le_mul_of_nonneg_left (h2.trans h4) (by positivity)
      _ = _ := by rw [hl]; field_simp; ring
  have ht : Tendsto (fun s : ℝ => (a + s) * (b + s)) (𝓝[>] 0) (𝓝 (a * b)) := by
    have : ContinuousAt (fun s : ℝ => (a + s) * (b + s)) 0 := by fun_prop
    have h0 := this.tendsto
    simp only [add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun s hs => key hs)

theorem integral_add_three {X : Type*} [MeasurableSpace X] {μ : Measure X} {f g h : X → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hh : Integrable h μ) :
    (∫ x, (f x + (g x + h x)) ∂μ) = (∫ x, f x ∂μ) + ((∫ x, g x ∂μ) + ∫ x, h x ∂μ) := by
  have hgh : Integrable (fun x => g x + h x) μ := hg.add hh
  rw [integral_add hf hgh, integral_add hg hh]

section Eig

variable {k : ℕ}

theorem frobSq_nonneg (A : Mat k) : 0 ≤ frobSq A :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

theorem sqNorm_flat (A : Mat k) : sqNorm (flat A) = frobSq A := by
  unfold sqNorm flat frobSq
  rw [Equiv.sum_comp finProdFinEquiv.symm (fun q : Fin k × Fin k => A q.1 q.2 ^ 2),
    Fintype.sum_prod_type]

theorem quad_dot (A : Mat k) (v : Vec k) : quad A v = v ⬝ᵥ (A.mulVec v) := by
  simp only [quad, dotProduct, Matrix.mulVec_apply_eq_sum, Finset.mul_sum, mul_assoc]

theorem quad_smul (A : Mat k) (c : ℝ) (v : Vec k) : quad A (c • v) = c ^ 2 * quad A v := by
  simp only [quad, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem sqNorm_smul {m : ℕ} (c : ℝ) (v : Vec m) : sqNorm (c • v) = c ^ 2 * sqNorm v := by
  simp only [sqNorm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_pow]

theorem quad_nonneg {A : Mat k} (hA : A.PosDef) (v : Vec k) : 0 ≤ quad A v := by
  rw [quad_dot]
  have := hA.posSemidef.dotProduct_mulVec_nonneg v
  simpa using this

theorem abs_le_one_of_unit {v : Vec k} (hv : sqNorm v = 1) (i : Fin k) : |v i| ≤ 1 := by
  rw [← sq_le_one_iff_abs_le_one, ← hv]
  exact Finset.single_le_sum (f := fun i => v i ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ i)

theorem quad_le_add (M N : Mat k) {v : Vec k} (hv : sqNorm v = 1) :
    quad M v ≤ quad N v + ∑ i, ∑ j, |M i j - N i j| := by
  simp only [quad, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  have h : v i * (M i j - N i j) * v j ≤ |M i j - N i j| := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := abs_le_one_of_unit hv i
    have h2 := abs_le_one_of_unit hv j
    calc |v i| * |M i j - N i j| * |v j| ≤ 1 * |M i j - N i j| * 1 := by gcongr
      _ = _ := by ring
  linarith

/-- The largest value of the quadratic form on unit vectors. -/
def topEig (M : Mat k) : ℝ := ⨆ v : {v : Vec k // sqNorm v = 1}, quad M v

theorem topEig_bdd (M : Mat k) :
    BddAbove (range fun v : {v : Vec k // sqNorm v = 1} => quad M v) := by
  refine ⟨∑ i, ∑ j, |M i j - (0 : Mat k) i j|, ?_⟩
  rintro _ ⟨v, rfl⟩
  have := quad_le_add M 0 v.2
  have h0 : quad (0 : Mat k) v = 0 := by simp [quad]
  simpa [h0] using this

theorem quad_le_topEig (M : Mat k) {v : Vec k} (hv : sqNorm v = 1) : quad M v ≤ topEig M :=
  le_ciSup (topEig_bdd M) ⟨v, hv⟩

theorem quad_le_topEig_mul (M : Mat k) (v : Vec k) : quad M v ≤ topEig M * sqNorm v := by
  rcases (sqNorm_nonneg v).eq_or_lt with h | h
  · have hv : v = 0 := by
      funext i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (v i))).mp h.symm i
        (Finset.mem_univ i)
      exact pow_eq_zero_iff two_ne_zero |>.mp this
    rw [← h, hv]; simp [quad]
  · have hs : (Real.sqrt (sqNorm v))⁻¹ ^ 2 = (sqNorm v)⁻¹ := by
      rw [inv_pow, Real.sq_sqrt h.le]
    have h1 := quad_le_topEig M (v := (Real.sqrt (sqNorm v))⁻¹ • v)
      (by rw [sqNorm_smul, hs, inv_mul_cancel₀ h.ne'])
    rw [quad_smul, hs, inv_mul_le_iff₀ h] at h1
    linarith

theorem topEig_le {M : Mat k} {R : ℝ} (hR : 0 ≤ R) (h : ∀ v, sqNorm v = 1 → quad M v ≤ R) :
    topEig M ≤ R := Real.iSup_le (fun v => h v v.2) hR

theorem topEig_nonneg {M : Mat k} (hM : M.PosDef) : 0 ≤ topEig M :=
  Real.iSup_nonneg fun v => quad_nonneg hM v

theorem topEig_le_add (M N : Mat k) : topEig M ≤ topEig N + ∑ i, ∑ j, |M i j - N i j| := by
  have h0 : 0 ≤ ∑ i, ∑ j, |M i j - N i j| :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _
  rcases isEmpty_or_nonempty {v : Vec k // sqNorm v = 1} with h | h
  · simp only [topEig, Real.iSup_of_isEmpty, zero_add]; exact h0
  · exact ciSup_le fun v => (quad_le_add M N v.2).trans
      (add_le_add (quad_le_topEig N v.2) le_rfl)

theorem topEig_continuousOn {X : Type*} [TopologicalSpace X] {S : X → Mat k} {s : Set X}
    (h : ContinuousOn S s) : ContinuousOn (fun x => topEig (S x)) s := by
  intro x hx
  have hsum : Tendsto (fun y => ∑ i, ∑ j, |S y i j - S x i j|) (𝓝[s] x) (𝓝 0) := by
    have he (i j : Fin k) : Tendsto (fun y => |S y i j - S x i j|) (𝓝[s] x) (𝓝 0) := by
      have h1 : Tendsto (fun y => S y i j) (𝓝[s] x) (𝓝 (S x i j)) :=
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (h x hx) i) j
      have h2 := (h1.sub_const (S x i j)).abs
      rwa [sub_self, abs_zero] at h2
    have := tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun i _ =>
      tendsto_finsetSum (Finset.univ : Finset (Fin k)) fun j _ => he i j
    simpa using this
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun y => norm_nonneg _) (fun y => ?_)
    hsum)
  have h1 := topEig_le_add (S y) (S x)
  have h2 := topEig_le_add (S x) (S y)
  simp only [abs_sub_comm (S x _ _)] at h2
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith

end Eig

section Defect

theorem measurable_defect : Measurable defect := by
  unfold defect
  exact measurable_id.mul (((measurable_const.add (measurable_const.div measurable_id)).log).pow_const 2)

theorem defect_le {v : ℝ} (hv : 0 ≤ v) : defect v ≤ 4 * (Real.exp 1 * v + 1) := by
  rcases hv.eq_or_lt with rfl | hv
  · simp [defect]
  · have hx : 0 < Real.exp 1 + 1 / v := by positivity
    have h1 : 0 ≤ Real.log (Real.exp 1 + 1 / v) := Real.log_nonneg (by
      have := Real.add_one_le_exp 1
      have : 0 ≤ 1 / v := by positivity
      linarith)
    have h2 : Real.log (Real.exp 1 + 1 / v) ≤ 2 * Real.sqrt (Real.exp 1 + 1 / v) := by
      have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
      rw [Real.log_sqrt hx.le] at this
      linarith
    have h3 : Real.log (Real.exp 1 + 1 / v) ^ 2 ≤ 4 * (Real.exp 1 + 1 / v) := by
      calc _ ≤ (2 * Real.sqrt (Real.exp 1 + 1 / v)) ^ 2 := pow_le_pow_left₀ h1 h2 2
        _ = _ := by rw [mul_pow, Real.sq_sqrt hx.le]; norm_num
    calc defect v ≤ v * (4 * (Real.exp 1 + 1 / v)) := mul_le_mul_of_nonneg_left h3 hv.le
      _ = _ := by field_simp

end Defect

section Setup

variable {d k : ℕ} {p₀ C₀ r ε : ℝ} {p : Vec d × Vec k → ℝ} {π : Measure (Vec d × Vec d)}

/-- The midpoint defect of a pair. -/
def gam (p : Vec d × Vec k → ℝ) (z : Vec d × Vec d) : ℝ :=
  logRatio p (mid z) - (logRatio p z.1 + logRatio p z.2) / 2

theorem Setup.profile (h : Setup p₀ C₀ p r ε π) : EvenProfile (logRatio p) ε r :=
  h.regular.profile h.nonneg h.lower

theorem Setup.cube_box (h : Setup p₀ C₀ p r ε π) : cube d ⊆ box d r :=
  cube_subset_box h.regular.one_lt

theorem Setup.posDef (h : Setup p₀ C₀ p r ε π) {x : Vec d} (hx : x ∈ box d r) :
    (cov (fiber p x)).PosDef := (h.regular.fiber_law hx).2.2.2.2.2.2

theorem mid_eq {d : ℕ} (z : Vec d × Vec d) : z.1 + (1 / 2 : ℝ) • (z.2 - z.1) = mid z := by
  ext i; simp only [mid, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring

/-- The two points and the midpoint lie in the open cube. -/
theorem chord_points {d : ℕ} {z : Vec d × Vec d}
    (h : ∀ s ∈ Icc (-2 : ℝ) 2, z.1 + s • (z.2 - z.1) ∈ openCube d) :
    z.1 ∈ openCube d ∧ z.2 ∈ openCube d ∧ mid z ∈ openCube d := by
  refine ⟨by simpa using h 0 (by constructor <;> norm_num),
    by simpa using h 1 (by constructor <;> norm_num), ?_⟩
  rw [← mid_eq]; exact h _ (by constructor <;> norm_num)

theorem Setup.points (h : Setup p₀ C₀ p r ε π) :
    ∀ᵐ z ∂π, z.1 ∈ openCube d ∧ z.2 ∈ openCube d ∧ mid z ∈ openCube d :=
  h.chord.chord.mono fun _ hz => chord_points hz

theorem Setup.gam_bounds (h : Setup p₀ C₀ p r ε π) {z : Vec d × Vec d}
    (hz : ∀ s ∈ Icc (-2 : ℝ) 2, z.1 + s • (z.2 - z.1) ∈ openCube d) :
    0 ≤ gam p z ∧ gam p z ≤ 2 * (logRatio p z.1 + ε) ∧
      logRatio p z.2 + ε ≤ 2 * (logRatio p z.1 + ε) := by
  have hsub : openCube d ⊆ box d r := fun x hx => h.cube_box (openCube_subset_cube d hx)
  obtain ⟨h1, h2, h3⟩ := chord_points hz
  have hw := hsub (hz (-1) (by constructor <;> norm_num))
  have hc := h.regular.logRatio_concave
  have a1 := hc.2 (hsub h1) (hsub h2) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have a2 := hc.2 (hsub h3) hw (show (0 : ℝ) ≤ 2 / 3 by norm_num)
    (show (0 : ℝ) ≤ 1 / 3 by norm_num) (by norm_num)
  have a3 := hc.2 (hsub h2) hw (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have e1 : (1 / 2 : ℝ) • z.1 + (1 / 2 : ℝ) • z.2 = mid z := by unfold mid; rw [smul_add]
  have e2 : (2 / 3 : ℝ) • mid z + (1 / 3 : ℝ) • (z.1 + (-1 : ℝ) • (z.2 - z.1)) = z.1 := by
    ext i
    simp only [mid, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e3 : (1 / 2 : ℝ) • z.2 + (1 / 2 : ℝ) • (z.1 + (-1 : ℝ) • (z.2 - z.1)) = z.1 := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [e1] at a1; rw [e2] at a2; rw [e3] at a3
  simp only [smul_eq_mul] at a1 a2 a3
  have b0 := h.lower _ hw
  have b1 := h.lower _ (hsub h1)
  have b2 := h.lower _ (hsub h2)
  unfold gam
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Integrals of a function of the first point. -/
theorem Setup.integral_fst (h : Setup p₀ C₀ p r ε π) {f : Vec d → ℝ}
    (hf : Integrable f (cubeProb d)) :
    Integrable (fun z => f z.1) π ∧ (∫ z, f z.1 ∂π) = ∫ x, f x ∂cubeProb d := by
  have hf' : Integrable f (π.map Prod.fst) := by rw [h.chord.fst]; exact hf
  refine ⟨hf'.comp_measurable measurable_fst, ?_⟩
  rw [← h.chord.fst, integral_map measurable_fst.aemeasurable hf'.aestronglyMeasurable]

theorem Setup.snd (h : Setup p₀ C₀ p r ε π) : π.map Prod.snd = cubeProb d := by
  rw [← h.chord.fst]
  conv_rhs => rw [← h.chord.symm]
  rw [Measure.map_map measurable_fst measurable_swap]
  rfl

theorem Setup.integral_snd (h : Setup p₀ C₀ p r ε π) {f : Vec d → ℝ}
    (hf : Integrable f (cubeProb d)) :
    Integrable (fun z => f z.2) π ∧ (∫ z, f z.2 ∂π) = ∫ x, f x ∂cubeProb d := by
  have hf' : Integrable f (π.map Prod.snd) := by rw [h.snd]; exact hf
  refine ⟨hf'.comp_measurable measurable_snd, ?_⟩
  rw [← h.snd, integral_map measurable_snd.aemeasurable hf'.aestronglyMeasurable]

/-- The reversed chord has the same property. -/
theorem Setup.chord_swap (h : Setup p₀ C₀ p r ε π) :
    ∀ᵐ z ∂π, ∀ s ∈ Icc (-2 : ℝ) 2, z.2 + s • (z.1 - z.2) ∈ openCube d := by
  have := h.chord.chord
  rw [← h.chord.symm] at this
  exact ae_of_ae_map measurable_swap.aemeasurable this

/-- A function that is continuous on the closed cube, read at the three points. -/
theorem Setup.aemeasurable_comp (h : Setup p₀ C₀ p r ε π) {f : Vec d → ℝ}
    (hf : ContinuousOn f (cube d)) :
    AEMeasurable (fun z => f z.1) π ∧ AEMeasurable (fun z => f z.2) π ∧
      AEMeasurable (fun z => f (mid z)) π := by
  classical
  have hg : Measurable ((cube d).indicator f) := by
    have : (cube d).indicator f = (cube d).piecewise f 0 := (piecewise_eq_indicator).symm
    rw [this]
    exact hf.measurable_piecewise continuousOn_const (measurableSet_cube d)
  have hm : Measurable (mid (d := d)) := by unfold mid; fun_prop
  have hi {x : Vec d} (hx : x ∈ openCube d) : (cube d).indicator f x = f x :=
    indicator_of_mem (openCube_subset_cube d hx) _
  exact ⟨⟨_, hg.comp measurable_fst, h.points.mono fun z hz => (hi hz.1).symm⟩,
    ⟨_, hg.comp measurable_snd, h.points.mono fun z hz => (hi hz.2.1).symm⟩,
    ⟨_, hg.comp hm, h.points.mono fun z hz => (hi hz.2.2).symm⟩⟩

theorem Setup.gam_aemeasurable (h : Setup p₀ C₀ p r ε π) : AEMeasurable (gam p) π := by
  obtain ⟨h1, h2, h3⟩ := h.aemeasurable_comp h.profile.continuousOn_cube
  exact h3.sub ((h1.add h2).div_const 2)

/-- Bounded measurable functions are integrable for the law of the chord. -/
theorem Setup.integrable_of_bound (h : Setup p₀ C₀ p r ε π) {F : Vec d × Vec d → ℝ}
    (hF : AEMeasurable F π) {B : ℝ} (hB : ∀ᵐ z ∂π, |F z| ≤ B) : Integrable F π := by
  haveI := h.chord.prob
  exact Integrable.of_bound hF.aestronglyMeasurable B hB

/-- The products of powers of the defect and of functions of the first point are integrable. -/
theorem Setup.cost_integrable (h : Setup p₀ C₀ p r ε π) {j : ℝ} (hj : 0 ≤ j) {f : Vec d → ℝ}
    (hf : ContinuousOn f (cube d)) : Integrable (fun z => f z.1 * defect (gam p z) ^ j) π := by
  obtain ⟨M, hM⟩ := (isCompact_cube d).exists_bound_of_continuousOn hf
  obtain ⟨U, hU⟩ := (isCompact_cube d).exists_bound_of_continuousOn h.profile.continuousOn_cube
  refine h.integrable_of_bound ((h.aemeasurable_comp hf).1.mul
    ((measurable_defect.comp_aemeasurable h.gam_aemeasurable).pow_const j))
    (B := |M| * (4 * (Real.exp 1 * (2 * (|U| + ε)) + 1)) ^ j) ?_
  filter_upwards [h.chord.chord] with z hz
  obtain ⟨g0, g1, -⟩ := h.gam_bounds hz
  have h1 := openCube_subset_cube d (chord_points hz).1
  have hu : logRatio p z.1 ≤ |U| := (le_abs_self _).trans ((hU _ h1).trans (le_abs_self _))
  have hd := defect_nonneg g0
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hd j)]
  refine mul_le_mul ((hM _ h1).trans (le_abs_self _)) (Real.rpow_le_rpow hd ((defect_le g0).trans ?_)
    hj) (Real.rpow_nonneg hd _) (abs_nonneg _)
  have := Real.exp_pos 1
  have : gam p z ≤ 2 * (|U| + ε) := by linarith
  gcongr

/-- The inequality off affine functions for a function that is continuous on the larger cube. -/
theorem Setup.affine_bound (h : Setup p₀ C₀ p r ε π) {m : ℕ} {f : Vec d → Vec m}
    (hf : ContinuousOn f (cube d)) {j : ℝ} (hj : j = 2 ∨ j = p₀) :
    (∫ x, sqNorm (f x - affProj f x) ^ (j / 2) ∂cubeProb d) ≤
      C₀ * ∫ z, sqNorm (f z.1 + f z.2 - (2 : ℝ) • f (mid z)) ^ (j / 2) ∂π := by
  classical
  set g : Vec d → Vec m := (cube d).piecewise f 0 with hg
  have hgm : Measurable g := hf.measurable_piecewise continuousOn_const (measurableSet_cube d)
  have hfg {x : Vec d} (hx : x ∈ cube d) : g x = f x := piecewise_eq_of_mem _ _ _ hx
  have hb (j : Fin m) : BoundedOnCube fun x => g x j := by
    obtain ⟨M, hM⟩ := (isCompact_cube d).exists_bound_of_continuousOn (continuousOn_pi.mp hf j)
    refine ⟨M, fun x hx => ?_⟩
    change |g x j| ≤ M
    rw [hfg (openCube_subset_cube d hx)]
    exact hM x (openCube_subset_cube d hx)
  have ha : affProj g = affProj f := by
    funext x j
    have e1 : (∫ y, g y j ∂cubeProb d) = ∫ y, f y j ∂cubeProb d :=
      integral_congr_ae ((ae_mem_cube d).mono fun y hy => by simp only [hfg hy])
    have e2 (i : Fin d) : (∫ y, y i * g y j ∂cubeProb d) = ∫ y, y i * f y j ∂cubeProb d :=
      integral_congr_ae ((ae_mem_cube d).mono fun y hy => by simp only [hfg hy])
    simp only [affProj, e1, e2]
  have hmain := h.chord.affine m g hgm hb j hj
  have l1 : (∫ x, sqNorm (g x - affProj g x) ^ (j / 2) ∂cubeProb d) =
      ∫ x, sqNorm (f x - affProj f x) ^ (j / 2) ∂cubeProb d :=
    integral_congr_ae ((ae_mem_cube d).mono fun x hx => by simp only [hfg hx, ha])
  have l2 : (∫ z, sqNorm (g z.1 + g z.2 - (2 : ℝ) • g (mid z)) ^ (j / 2) ∂π) =
      ∫ z, sqNorm (f z.1 + f z.2 - (2 : ℝ) • f (mid z)) ^ (j / 2) ∂π :=
    integral_congr_ae (h.points.mono fun z hz => by
      simp only [hfg (openCube_subset_cube d hz.1), hfg (openCube_subset_cube d hz.2.1),
        hfg (openCube_subset_cube d hz.2.2)])
  rwa [l1, l2] at hmain

/-- The Poincaré inequality for a function that is continuous on the closed cube. -/
theorem Setup.poincare_bound (h : Setup p₀ C₀ p r ε π) {f : Vec d → ℝ}
    (hf : ContinuousOn f (cube d)) :
    (∫ x, (f x - ∫ y, f y ∂cubeProb d) ^ 2 ∂cubeProb d) ≤ C₀ * ∫ z, (f z.1 - f z.2) ^ 2 ∂π := by
  classical
  set g : Vec d → ℝ := (cube d).piecewise f 0 with hg
  have hgm : Measurable g := hf.measurable_piecewise continuousOn_const (measurableSet_cube d)
  have hfg {x : Vec d} (hx : x ∈ cube d) : g x = f x := piecewise_eq_of_mem _ _ _ hx
  have hb : BoundedOnCube g := by
    obtain ⟨M, hM⟩ := (isCompact_cube d).exists_bound_of_continuousOn hf
    refine ⟨M, fun x hx => ?_⟩
    rw [hfg (openCube_subset_cube d hx)]
    exact hM x (openCube_subset_cube d hx)
  have hmain := h.chord.poincare g hgm hb
  have e1 : (∫ y, g y ∂cubeProb d) = ∫ y, f y ∂cubeProb d :=
    integral_congr_ae ((ae_mem_cube d).mono fun y hy => hfg hy)
  have l1 : (∫ x, (g x - ∫ y, g y ∂cubeProb d) ^ 2 ∂cubeProb d) =
      ∫ x, (f x - ∫ y, f y ∂cubeProb d) ^ 2 ∂cubeProb d :=
    integral_congr_ae ((ae_mem_cube d).mono fun x hx => by simp only [hfg hx, e1])
  have l2 : (∫ z, (g z.1 - g z.2) ^ 2 ∂π) = ∫ z, (f z.1 - f z.2) ^ 2 ∂π :=
    integral_congr_ae (h.points.mono fun z hz => by
      simp only [hfg (openCube_subset_cube d hz.1), hfg (openCube_subset_cube d hz.2.1)])
  rwa [l1, l2] at hmain

/-- Continuity of the data on the closed cube. -/
theorem Setup.log_continuous (h : Setup p₀ C₀ p r ε π) :
    ContinuousOn (fun x => matLog (cov (fiber p x))) (cube d) :=
  matLog_continuousOn.comp (h.regular.cov_continuous.mono h.cube_box)
    fun x hx => h.posDef (h.cube_box hx)

theorem Setup.topVar_continuous (h : Setup p₀ C₀ p r ε π) : ContinuousOn (topVar p) (cube d) :=
  topEig_continuousOn (h.regular.cov_continuous.mono h.cube_box)

theorem Setup.topVar_nonneg (h : Setup p₀ C₀ p r ε π) {x : Vec d} (hx : x ∈ cube d) :
    0 ≤ topVar p x := topEig_nonneg (h.posDef (h.cube_box hx))

theorem Setup.badSet_null (h : Setup p₀ C₀ p r ε π) : NullMeasurableSet (badSet p) (cubeProb d) :=
  (nullMeasurableSet_lt aemeasurable_const (integrable_cube h.topVar_continuous).aemeasurable).union
    (nullMeasurableSet_lt aemeasurable_const
      (integrable_cube h.profile.continuousOn_cube).aemeasurable)

theorem Setup.bad_indicator (h : Setup p₀ C₀ p r ε π) {g : Vec d → ℝ} (hg : ContinuousOn g (cube d)) :
    Integrable ((badSet p).indicator g) (cubeProb d) ∧
      (∫ x, (badSet p).indicator g x ∂cubeProb d) = ∫ x in badSet p, g x ∂cubeProb d :=
  ⟨(integrable_cube hg).indicator₀ h.badSet_null, integral_indicator₀ h.badSet_null⟩

theorem quad_le_topVar (p : Vec d × Vec k → ℝ) (x : Vec d) (v : Vec k) :
    quad (cov (fiber p x)) v ≤ topVar p x * sqNorm v := quad_le_topEig_mul _ v

end Setup

end CubeMarginal
