-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Core.SmoothMass
public import CubeMarginal.Core.PoincareCov

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ContinuousLinearMap
open scoped ContDiff Topology ENNReal Convolution

namespace CubeMarginal

variable {k : ℕ}

/-- Partial derivative. -/
def pder (i : Fin k) (q : Vec k → ℝ) (y : Vec k) : ℝ := fderiv ℝ q y (Pi.single i 1)

/-- The generator `-Δq + ∇U·∇q`. -/
def generator (U q : Vec k → ℝ) (y : Vec k) : ℝ :=
  -(∑ i, pder i (pder i q) y) + ∑ i, pder i U y * pder i q y

/-- A smooth potential on the section space with Hessian between two positive constants. -/
structure SectionPotential (U : Vec k → ℝ) (α β : ℝ) : Prop where
  alpha_pos : 0 < α
  smooth : ContDiff ℝ ∞ U
  lower : ∀ y v : Vec k, α * sqNorm v ≤ iteratedDeriv 2 (fun t : ℝ => U (y + t • v)) 0
  upper : ∀ y v : Vec k, iteratedDeriv 2 (fun t : ℝ => U (y + t • v)) 0 ≤ β * sqNorm v

/-! ### Partial derivatives of test functions -/

section Partial

variable {q a : Vec k → ℝ}

private theorem gen_pder_smooth (hq : ContDiff ℝ ∞ q) (i : Fin k) : ContDiff ℝ ∞ (pder i q) :=
  (hq.fderiv_right (by simp)).clm_apply contDiff_const

private theorem gen_pder_compact (hc : HasCompactSupport q) (i : Fin k) :
    HasCompactSupport (pder i q) :=
  (hc.fderiv ℝ).comp_left (g := fun L : Vec k →L[ℝ] ℝ => L (Pi.single i 1)) rfl

private theorem gen_pder_mul (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q) (i : Fin k) (y : Vec k) :
    pder i (fun x => a x * q x) y = a y * pder i q y + q y * pder i a y := by
  have h1 := (ha.differentiable (by simp)) y
  have h2 := (hq.differentiable (by simp)) y
  have h := (h1.hasFDerivAt.mul h2.hasFDerivAt).fderiv
  unfold pder
  have e : (fun x => a x * q x) = a * q := rfl
  rw [e, h]
  simp

private theorem gen_pder_add (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q) (i : Fin k) (y : Vec k) :
    pder i (fun x => a x + q x) y = pder i a y + pder i q y := by
  have h1 := (ha.differentiable (by simp)) y
  have h2 := (hq.differentiable (by simp)) y
  have h := (h1.hasFDerivAt.add h2.hasFDerivAt).fderiv
  unfold pder
  have e : (fun x => a x + q x) = a + q := rfl
  rw [e, h]
  simp

private theorem gen_pder_const_mul (c : ℝ) (hq : ContDiff ℝ ∞ q) (i : Fin k) (y : Vec k) :
    pder i (fun x => c * q x) y = c * pder i q y := by
  have h2 := (hq.differentiable (by simp)) y
  have h := (h2.hasFDerivAt.const_mul c).fderiv
  unfold pder
  rw [h]
  simp

private theorem gen_int (hq : Continuous q) (hc : HasCompactSupport q) : Integrable q :=
  hq.integrable_of_hasCompactSupport hc

private theorem gen_ibp (ha : ContDiff ℝ ∞ a) (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q)
    (i : Fin k) : (∫ y, a y * pder i q y) = -∫ y, pder i a y * q y := by
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := a) (g := q) (v := Pi.single i 1) ?_ ?_ ?_ (fun x _ => ha.differentiable (by simp) x)
    (fun x _ => hq.differentiable (by simp) x)
  · exact gen_int ((gen_pder_smooth ha i).continuous.mul hq.continuous) hc.mul_left
  · exact gen_int (ha.continuous.mul (gen_pder_smooth hq i).continuous)
      (gen_pder_compact hc i).mul_left
  · exact gen_int (ha.continuous.mul hq.continuous) hc.mul_left

private theorem gen_smooth {U : Vec k → ℝ} (hU : ContDiff ℝ ∞ U) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (generator U q) := by
  unfold generator
  exact (ContDiff.sum fun i _ => gen_pder_smooth (gen_pder_smooth hq i) i).neg.add
    (ContDiff.sum fun i _ => (gen_pder_smooth hU i).mul (gen_pder_smooth hq i))

private theorem gen_compact {U : Vec k → ℝ} (hc : HasCompactSupport q) :
    HasCompactSupport (generator U q) := by
  refine hc.mono' ?_
  intro y hy
  by_contra hn
  refine hy ?_
  have h1 (i : Fin k) (p : Vec k → ℝ) (hp : y ∉ tsupport p) : pder i p y = 0 := by
    have : fderiv ℝ p y = 0 := by
      by_contra h
      exact hp (support_fderiv_subset ℝ (Function.mem_support.mpr h))
    rw [pder, this]; rfl
  have h2 (i : Fin k) : y ∉ tsupport (pder i q) := by
    intro h
    refine hn ((closure_minimal ?_ (isClosed_tsupport q)) h)
    intro z hz
    by_contra hz'
    refine hz ?_
    have : fderiv ℝ q z = 0 := by
      by_contra h
      exact hz' (support_fderiv_subset ℝ (Function.mem_support.mpr h))
    rw [pder, this]; rfl
  simp only [generator, h1 _ _ (h2 _), h1 _ _ hn, Finset.sum_const_zero, mul_zero, neg_zero, add_zero]

end Partial

/-! ### Mollifiers -/

/-- A smooth even probability density with support in the ball of radius `ε`. -/
private structure Moll (ψ : Vec k → ℝ) (ε : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  nonneg : ∀ t, 0 ≤ ψ t
  even : ∀ t, ψ (-t) = ψ t
  mass : (∫ t, ψ t) = 1
  small : ∀ t, ψ t ≠ 0 → ‖t‖ ≤ ε
  compact : HasCompactSupport ψ

private theorem moll_bump (φ : ContDiffBump (0 : Vec k)) : Moll (φ.normed volume) φ.rOut where
  smooth := φ.contDiff_normed
  nonneg := φ.nonneg_normed
  even := φ.normed_neg
  mass := φ.integral_normed
  small t ht := by
    have : t ∈ Function.support (φ.normed (volume : Measure (Vec k))) := ht
    rw [φ.support_normed_eq] at this
    exact (mem_ball_zero_iff.mp this).le
  compact := φ.hasCompactSupport_normed

/-- Convolution with a mollifier. -/
private def mol (ψ u : Vec k → ℝ) : Vec k → ℝ := ψ ⋆[lsmul ℝ ℝ, volume] u

private theorem mol_apply (ψ u : Vec k → ℝ) (x : Vec k) : mol ψ u x = ∫ t, ψ t * u (x - t) := rfl

private theorem mol_eq {ψ : Vec k → ℝ} {ε : ℝ} (h : Moll ψ ε) (u : Vec k → ℝ) (y : Vec k) :
    mol ψ u y = ∫ x, ψ (x - y) * u x := by
  rw [mol_apply, ← integral_sub_left_eq_self (fun x => ψ (x - y) * u x) volume y]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  simp only [sub_sub_cancel_left, h.even]

private theorem mol_eq' (ψ p : Vec k → ℝ) (x : Vec k) : mol ψ p x = ∫ y, ψ (x - y) * p y := by
  rw [mol_apply, ← integral_sub_left_eq_self (fun y => ψ (x - y) * p y) volume x]
  simp only [sub_sub_cancel]

section Moll

variable {ψ : Vec k → ℝ} {ε : ℝ}

private theorem Moll.loc (h : Moll ψ ε) : LocallyIntegrable ψ := h.smooth.continuous.locallyIntegrable

private theorem Moll.int (h : Moll ψ ε) : Integrable ψ := gen_int h.smooth.continuous h.compact

private theorem mol_smooth (h : Moll ψ ε) {u : Vec k → ℝ} (hu : LocallyIntegrable u) :
    ContDiff ℝ ∞ (mol ψ u) :=
  h.compact.contDiff_convolution_left (lsmul ℝ ℝ) h.smooth hu

private theorem mol_compact (h : Moll ψ ε) {q : Vec k → ℝ} (hc : HasCompactSupport q) :
    HasCompactSupport (mol ψ q) := HasCompactSupport.convolution (lsmul ℝ ℝ) h.compact hc

private theorem mol_pder (h : Moll ψ ε) {q : Vec k → ℝ} (hq : ContDiff ℝ ∞ q)
    (hc : HasCompactSupport q) (i : Fin k) : pder i (mol ψ q) = mol ψ (pder i q) := by
  funext x
  have h1 := (hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) h.loc (hq.of_le (by simp)) x).fderiv
  unfold pder mol
  rw [h1]
  exact convolution_precompR_apply (lsmul ℝ ℝ) h.loc (hc.fderiv ℝ)
    (hq.continuous_fderiv (by simp)) x _

private theorem moll_bound (h : Moll ψ ε) : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, ψ t ≤ M := by
  obtain ⟨M, hM⟩ := h.smooth.continuous.bounded_above_of_compact_support h.compact
  exact ⟨M, (norm_nonneg _).trans (hM 0), fun t => (le_abs_self _).trans (hM t)⟩

/-- A mollifier is symmetric for the pairing with test functions. -/
private theorem mol_dual (h : Moll ψ ε) {u p : Vec k → ℝ} (hu : Measurable u)
    (hul : LocallyIntegrable u) (hp : Continuous p) (hpc : HasCompactSupport p) :
    (∫ x, u x * mol ψ p x) = ∫ y, mol ψ u y * p y := by
  obtain ⟨R, hR⟩ := hpc.isCompact.isBounded.subset_closedBall 0
  obtain ⟨M, hM0, hM⟩ := moll_bound h
  obtain ⟨K, hK⟩ : ∃ K, K = Metric.closedBall (0 : Vec k) (R + ε) := ⟨_, rfl⟩
  have hKm : MeasurableSet K := by rw [hK]; exact measurableSet_closedBall
  have hKc : IsCompact K := by rw [hK]; exact isCompact_closedBall _ _
  have i1 : Integrable (K.indicator u) :=
    (integrable_indicator_iff hKm).mpr (hul.integrableOn_isCompact hKc)
  have i2 : Integrable (fun y => M * p y) := (gen_int hp hpc).const_mul M
  have hF : Integrable (Function.uncurry fun x y => u x * (ψ (x - y) * p y))
      (volume.prod volume) := by
    refine (i1.norm.mul_prod i2.norm).mono' ?_ (Eventually.of_forall fun z => ?_)
    · refine Measurable.aestronglyMeasurable ?_
      exact (hu.comp measurable_fst).mul
        ((h.smooth.continuous.measurable.comp (measurable_fst.sub measurable_snd)).mul
          (hp.measurable.comp measurable_snd))
    · obtain ⟨x, y⟩ := z
      simp only [Function.uncurry_apply_pair]
      by_cases h0 : ψ (x - y) * p y = 0
      · rw [h0, mul_zero, norm_zero]; positivity
      · have hy : ‖y‖ ≤ R := by
          have : y ∈ tsupport p := subset_tsupport _ (right_ne_zero_of_mul h0)
          exact mem_closedBall_zero_iff.mp (hR this)
        have hxy := h.small _ (left_ne_zero_of_mul h0)
        have hx : x ∈ K := by
          rw [hK, mem_closedBall_zero_iff]
          calc ‖x‖ = ‖y + (x - y)‖ := by rw [add_sub_cancel]
            _ ≤ ‖y‖ + ‖x - y‖ := norm_add_le _ _
            _ ≤ _ := add_le_add hy hxy
        rw [indicator_of_mem hx, norm_mul, norm_mul, norm_mul]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          (norm_nonneg _)
        rw [Real.norm_of_nonneg (h.nonneg _), Real.norm_of_nonneg hM0]
        exact hM _
  have hs := integral_integral_swap hF
  have e1 (x : Vec k) : (∫ y, u x * (ψ (x - y) * p y)) = u x * mol ψ p x := by
    rw [integral_const_mul, mol_eq']
  have e2 (y : Vec k) : (∫ x, u x * (ψ (x - y) * p y)) = mol ψ u y * p y := by
    rw [mol_eq h, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  simp only [e1, e2] at hs
  exact hs

/-- The equation for the mollified function, in divergence form. -/
private theorem weak_identity (h : Moll ψ ε) {U w : Vec k → ℝ} (hU : ContDiff ℝ ∞ U)
    (hw : Measurable w) (hwi : Integrable w)
    (ho : ∀ q : Vec k → ℝ, ContDiff ℝ ∞ q → HasCompactSupport q →
      (∫ y, w y * generator U q y) = 0)
    {q : Vec k → ℝ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
    (∫ y, ∑ i, (pder i (mol ψ w) y + mol ψ (fun x => w x * pder i U x) y) * pder i q y) = 0 := by
  have hwl := hwi.locallyIntegrable
  have hUc (i : Fin k) := (gen_pder_smooth hU i).continuous
  have hul (i : Fin k) : LocallyIntegrable (fun x => w x * pder i U x) := by
    rw [locallyIntegrable_iff]
    exact fun K hK => (hwl.integrableOn_isCompact hK).mul_continuousOn (hUc i).continuousOn hK
  have hum (i : Fin k) : Measurable (fun x => w x * pder i U x) := hw.mul (hUc i).measurable
  have q1 (i : Fin k) := gen_pder_smooth hq i
  have c1 (i : Fin k) := gen_pder_compact hc i
  have q2 (i : Fin k) := gen_pder_smooth (q1 i) i
  have c2 (i : Fin k) := gen_pder_compact (c1 i) i
  -- a test function times an integrable one
  have hint {p : Vec k → ℝ} (hp : Continuous p) (hpc : HasCompactSupport p) :
      Integrable (fun y => w y * p y) := by
    obtain ⟨M, hM⟩ := hp.bounded_above_of_compact_support hpc
    exact hwi.mul_bdd (c := M) hp.aestronglyMeasurable (Eventually.of_forall hM)
  have j1 (i : Fin k) : Integrable (fun y => w y * mol ψ (pder i (pder i q)) y) :=
    hint (mol_smooth h (q2 i).continuous.locallyIntegrable).continuous (mol_compact h (c2 i))
  have j2 (i : Fin k) : Integrable (fun y => w y * pder i U y * mol ψ (pder i q) y) := by
    have := hint (p := fun y => pder i U y * mol ψ (pder i q) y)
      ((hUc i).mul (mol_smooth h (q1 i).continuous.locallyIntegrable).continuous)
      (mol_compact h (c1 i)).mul_left
    simpa only [mul_assoc] using this
  have e0 := ho _ (mol_smooth h hq.continuous.locallyIntegrable) (mol_compact h hc)
  have e1 : (fun y => w y * generator U (mol ψ q) y) = fun y =>
      ∑ i, (w y * pder i U y * mol ψ (pder i q) y - w y * mol ψ (pder i (pder i q)) y) := by
    funext y
    simp only [generator, mol_pder h hq hc, mol_pder h (q1 _) (c1 _)]
    rw [Finset.sum_sub_distrib, mul_add, mul_neg, Finset.mul_sum, Finset.mul_sum, neg_add_eq_sub]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have j3 (i : Fin k) : Integrable (fun y =>
      w y * pder i U y * mol ψ (pder i q) y - w y * mol ψ (pder i (pder i q)) y) :=
    (j2 i).sub (j1 i)
  rw [e1, integral_finsetSum _ fun i _ => j3 i] at e0
  have hws := mol_smooth h hwl
  have k1 (i : Fin k) : Integrable (fun y => pder i (mol ψ w) y * pder i q y) :=
    gen_int ((gen_pder_smooth hws i).continuous.mul (q1 i).continuous) (c1 i).mul_left
  have k2 (i : Fin k) : Integrable (fun y => mol ψ (fun x => w x * pder i U x) y * pder i q y) :=
    gen_int ((mol_smooth h (hul i)).continuous.mul (q1 i).continuous) (c1 i).mul_left
  have k3 (i : Fin k) : Integrable (fun y =>
      pder i (mol ψ w) y * pder i q y + mol ψ (fun x => w x * pder i U x) y * pder i q y) :=
    (k1 i).add (k2 i)
  simp only [add_mul]
  rw [integral_finsetSum _ fun i _ => k3 i, ← e0]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_add (k1 i) (k2 i), integral_sub (j2 i) (j1 i),
    mol_dual h (hum i) (hul i) (q1 i).continuous (c1 i),
    mol_dual h hw hwl (q2 i).continuous (c2 i), gen_ibp hws (q1 i) (c1 i) i]
  ring

/-- The square of a mean is at most the mean of the square. -/
private theorem mol_sq (h : Moll ψ ε) {u : Vec k → ℝ} (hu : Integrable u)
    (hu2 : Integrable fun x => u x ^ 2) (x : Vec k) :
    mol ψ u x ^ 2 ≤ mol ψ (fun x => u x ^ 2) x := by
  obtain ⟨M, hM0, hM⟩ := moll_bound h
  have hb : ∀ᵐ t : Vec k, ‖ψ t‖ ≤ M := Eventually.of_forall fun t => by
    rw [Real.norm_of_nonneg (h.nonneg t)]; exact hM t
  have i1 : Integrable (fun t => ψ t * u (x - t)) :=
    (hu.comp_sub_left x).bdd_mul h.smooth.continuous.aestronglyMeasurable hb
  have i2 : Integrable (fun t => ψ t * u (x - t) ^ 2) :=
    (hu2.comp_sub_left x).bdd_mul h.smooth.continuous.aestronglyMeasurable hb
  obtain ⟨m, hm⟩ : ∃ m, m = mol ψ u x := ⟨_, rfl⟩
  have i3 : Integrable (fun t => 2 * m * (ψ t * u (x - t))) := i1.const_mul _
  have i4 : Integrable (fun t => m ^ 2 * ψ t) := h.int.const_mul _
  have i5 : Integrable (fun t => ψ t * u (x - t) ^ 2 - 2 * m * (ψ t * u (x - t))) := i2.sub i3
  have h0 : 0 ≤ ∫ t, (ψ t * u (x - t) ^ 2 - 2 * m * (ψ t * u (x - t)) + m ^ 2 * ψ t) := by
    refine integral_nonneg fun t => ?_
    have : ψ t * u (x - t) ^ 2 - 2 * m * (ψ t * u (x - t)) + m ^ 2 * ψ t =
        ψ t * (u (x - t) - m) ^ 2 := by ring
    rw [this]
    exact mul_nonneg (h.nonneg t) (sq_nonneg _)
  rw [integral_add i5 i4, integral_sub i2 i3, integral_const_mul, integral_const_mul, h.mass] at h0
  have e1 : (∫ t, ψ t * u (x - t)) = m := by rw [hm]; rfl
  have e2 : (∫ t, ψ t * u (x - t) ^ 2) = mol ψ (fun x => u x ^ 2) x := rfl
  rw [e1, e2] at h0
  rw [← hm]
  nlinarith

private theorem mol_integral (h : Moll ψ ε) {u : Vec k → ℝ} (hu : Integrable u) :
    Integrable (mol ψ u) ∧ (∫ x, mol ψ u x) = ∫ x, u x := by
  refine ⟨h.int.integrable_convolution (lsmul ℝ ℝ) hu, ?_⟩
  have h1 := integral_convolution (lsmul ℝ ℝ) (μ := volume) (ν := volume) h.int hu
  unfold mol
  rw [h1, h.mass]
  simp

end Moll

/-! ### The energy estimate -/

/-- Caccioppoli's inequality for `div (W ∇H + c) = 0`. -/
private theorem energy {W H η : Vec k → ℝ} {c : Fin k → Vec k → ℝ} (hW : Continuous W)
    (hW0 : ∀ y, 0 < W y) (hH : ContDiff ℝ ∞ H) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hc : ∀ i, Continuous (c i))
    (h0 : (∫ y, ∑ i, (W y * pder i H y + c i y) * pder i (fun x => H x * η x ^ 2) y) = 0) :
    (∫ y, W y * Inputs.gradSq (fun x => H x * η x) y) ≤
      3 * (∫ y, W y * (H y ^ 2 * Inputs.gradSq η y)) +
        2 * ∫ y, (∑ i, c i y ^ 2) * η y ^ 2 / W y := by
  have hη2 : ContDiff ℝ ∞ (fun x => η x ^ 2) := hη.pow 2
  have hη2c : HasCompactSupport (fun x => η x ^ 2) :=
    hηc.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
  have hb : ContDiff ℝ ∞ (fun x => H x * η x) := hH.mul hη
  have hbc : HasCompactSupport (fun x => H x * η x) := hηc.mul_left
  have hq : ContDiff ℝ ∞ (fun x => H x * η x ^ 2) := hH.mul hη2
  have hqc : HasCompactSupport (fun x => H x * η x ^ 2) := hη2c.mul_left
  have hgc {p : Vec k → ℝ} (hp : ContDiff ℝ ∞ p) : Continuous (Inputs.gradSq p) :=
    continuous_finsetSum _ fun i _ => (gen_pder_smooth hp i).continuous.pow 2
  have hgs {p : Vec k → ℝ} (hp : HasCompactSupport p) : HasCompactSupport (Inputs.gradSq p) :=
    (hp.fderiv ℝ).comp_left (g := fun L : Vec k →L[ℝ] ℝ => ∑ i, L (Pi.single i 1) ^ 2) (by simp)
  have i1 : Integrable (fun y => W y * Inputs.gradSq (fun x => H x * η x) y) :=
    gen_int (hW.mul (hgc hb)) (hgs hbc).mul_left
  have i2 : Integrable (fun y => W y * (H y ^ 2 * Inputs.gradSq η y)) :=
    gen_int (hW.mul ((hH.continuous.pow 2).mul (hgc hη))) (hgs hηc).mul_left.mul_left
  have i3 : Integrable (fun y => (∑ i, c i y ^ 2) * η y ^ 2 / W y) := by
    have : HasCompactSupport (fun y => (∑ i, c i y ^ 2) * η y ^ 2 / W y) := by
      simp only [div_eq_mul_inv]
      exact (hη2c.mul_left (f := fun y => ∑ i, c i y ^ 2)).mul_right
    exact gen_int (((continuous_finsetSum _ fun i _ => (hc i).pow 2).mul
      (hη.continuous.pow 2)).div hW fun y => (hW0 y).ne') this
  have i4 : Integrable (fun y => ∑ i, (W y * pder i H y + c i y) *
      pder i (fun x => H x * η x ^ 2) y) :=
    integrable_finsetSum _ fun i _ => gen_int
      (((hW.mul (gen_pder_smooth hH i).continuous).add (hc i)).mul (gen_pder_smooth hq i).continuous)
      (gen_pder_compact hqc i).mul_left
  have hpt (y : Vec k) : W y * Inputs.gradSq (fun x => H x * η x) y ≤
      2 * (∑ i, (W y * pder i H y + c i y) * pder i (fun x => H x * η x ^ 2) y) +
        (3 * (W y * (H y ^ 2 * Inputs.gradSq η y)) +
          2 * ((∑ i, c i y ^ 2) * η y ^ 2 / W y)) := by
    have hw := hW0 y
    have e1 : Inputs.gradSq (fun x => H x * η x) y = ∑ i, pder i (fun x => H x * η x) y ^ 2 := rfl
    have e2 : Inputs.gradSq η y = ∑ i, pder i η y ^ 2 := rfl
    rw [e1, e2]
    have e3 : (∑ i, c i y ^ 2) * η y ^ 2 / W y = ∑ i, c i y ^ 2 * η y ^ 2 / W y := by
      rw [Finset.sum_mul, Finset.sum_div]
    rw [e3]
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have d2 : pder i (fun x => η x ^ 2) y = 2 * η y * pder i η y := by
      have h1 := gen_pder_mul hη hη i y
      have h2 : (fun x => η x ^ 2) = fun x => η x * η x := by funext x; ring
      rw [h2, h1]; ring
    rw [gen_pder_mul hH hη, gen_pder_mul hH hη2, d2]
    obtain ⟨D, hD⟩ : ∃ D, D = pder i H y := ⟨_, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E, E = pder i η y := ⟨_, rfl⟩
    obtain ⟨C, hC⟩ : ∃ C, C = c i y := ⟨_, rfl⟩
    rw [← hD, ← hE, ← hC]
    obtain ⟨r, hr⟩ : ∃ r, r = C * η y / W y := ⟨_, rfl⟩
    have hCr : C * η y = W y * r := by rw [hr]; field_simp
    have e4 : C ^ 2 * η y ^ 2 / W y = W y * r ^ 2 := by
      rw [hr]; field_simp
    rw [e4]
    have e5 : (W y * D + C) * (H y * (2 * η y * E) + η y ^ 2 * D) =
        W y * D * (H y * (2 * η y * E) + η y ^ 2 * D) + (C * η y) * (2 * H y * E + η y * D) := by
      ring
    rw [e5, hCr]
    have e6 : 0 ≤ W y * ((H y * E + η y * D) + 2 * r) ^ 2 / 2 + W y * (H y * E + 2 * r) ^ 2 / 2 := by
      positivity
    nlinarith [mul_nonneg hw.le (sq_nonneg (H y * E)), mul_nonneg hw.le (sq_nonneg (H y * E + r)),
      mul_nonneg hw.le (sq_nonneg (H y * E + η y * D + r)), mul_nonneg hw.le (sq_nonneg r)]
  have i5 : Integrable (fun y => 3 * (W y * (H y ^ 2 * Inputs.gradSq η y)) +
      2 * ((∑ i, c i y ^ 2) * η y ^ 2 / W y)) := (i2.const_mul 3).add (i3.const_mul 2)
  have h1 := integral_mono i1 ((i4.const_mul 2).add i5) hpt
  simp only [Pi.add_apply] at h1
  rw [integral_add (i4.const_mul 2) i5, integral_const_mul, h0,
    integral_add (i2.const_mul 3) (i3.const_mul 2), integral_const_mul, integral_const_mul] at h1
  linarith

/-! ### The weight -/

private theorem section_line {U : Vec k → ℝ} {α β : ℝ} (h : SectionPotential U α β) :
    SmoothPotential (fun z : ℝ × Vec k => U z.2 + α / 2 * z.1 ^ 2) α (max α β) := by
  have hsm : ContDiff ℝ ∞ (fun z : ℝ × Vec k => U z.2 + α / 2 * z.1 ^ 2) :=
    (h.smooth.comp contDiff_snd).add (contDiff_const.mul (contDiff_fst.pow 2))
  have key (z w : ℝ × Vec k) : iteratedDeriv 2 (fun t : ℝ =>
      U (z + t • w).2 + α / 2 * (z + t • w).1 ^ 2) 0 =
        iteratedDeriv 2 (fun t : ℝ => U (z.2 + t • w.2)) 0 + α * w.1 ^ 2 := by
    have hl : ContDiff ℝ ∞ (fun t : ℝ => U (z.2 + t • w.2)) :=
      h.smooth.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
    have hd1 : Differentiable ℝ (fun t : ℝ => U (z.2 + t • w.2)) := hl.differentiable (by simp)
    have hd2 : Differentiable ℝ (deriv fun t : ℝ => U (z.2 + t • w.2)) :=
      ((contDiff_infty_iff_deriv.mp hl).2).differentiable (by simp)
    have e1 : deriv (fun t : ℝ => U (z + t • w).2 + α / 2 * (z + t • w).1 ^ 2) =
        fun t => deriv (fun t : ℝ => U (z.2 + t • w.2)) t + α * (z.1 + t * w.1) * w.1 := by
      funext t
      have g1 := (hd1 t).hasDerivAt
      have g2 : HasDerivAt (fun t : ℝ => α / 2 * (z.1 + t * w.1) ^ 2)
          (α / 2 * (2 * (z.1 + t * w.1) * w.1)) t := by
        have g3 : HasDerivAt (fun t : ℝ => z.1 + t * w.1) w.1 t := by
          simpa using ((hasDerivAt_id t).mul_const w.1).const_add z.1
        simpa using (g3.pow 2).const_mul (α / 2)
      have g4 := (g1.add g2).deriv
      have g5 : (fun t : ℝ => U (z + t • w).2 + α / 2 * (z + t • w).1 ^ 2) =
          (fun t : ℝ => U (z.2 + t • w.2)) + fun t : ℝ => α / 2 * (z.1 + t * w.1) ^ 2 := by
        funext t; simp [Prod.snd_add, Prod.fst_add]
      rw [g5, g4]; ring
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one, e1]
    have g1 := (hd2 0).hasDerivAt
    have g2 : HasDerivAt (fun t : ℝ => α * (z.1 + t * w.1) * w.1) (α * w.1 * w.1) 0 := by
      have g3 : HasDerivAt (fun t : ℝ => z.1 + t * w.1) w.1 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.1).const_add z.1
      exact (g3.const_mul α).mul_const w.1
    have g4 := (g1.add g2).deriv
    have g5 : (fun t => deriv (fun t : ℝ => U (z.2 + t • w.2)) t + α * (z.1 + t * w.1) * w.1) =
        (deriv fun t : ℝ => U (z.2 + t • w.2)) + fun t : ℝ => α * (z.1 + t * w.1) * w.1 := rfl
    rw [g5, g4]; ring
  refine ⟨h.alpha_pos, le_max_left _ _, hsm, fun z w => ?_, fun z w => ?_⟩
  · rw [key]; linarith [h.lower z.2 w.2]
  · rw [key]
    have h1 := h.upper z.2 w.2
    have h2 := mul_le_mul_of_nonneg_right (le_max_right α β) (sqNorm_nonneg w.2)
    have h3 := mul_le_mul_of_nonneg_right (le_max_left α β) (sq_nonneg w.1)
    linarith

/-- The normalized weight is a log-concave density. -/
private theorem weight_density {U : Vec k → ℝ} {α β : ℝ} (h : SectionPotential U α β) :
    0 < (∫ y, Real.exp (-U y)) ∧ Integrable (fun y => Real.exp (-U y)) ∧
      FiberDensity (fun y => Real.exp (-U y) / ∫ x, Real.exp (-U x)) := by
  have hs := section_line h
  have hpos : 0 < ∫ y, Real.exp (-U y) := by
    have h1 := (lineLog_smooth hs).2.2 0
    have h2 : lineMass (expPot fun z : ℝ × Vec k => U z.2 + α / 2 * z.1 ^ 2) 0 =
        ∫ y, Real.exp (-U y) := by simp [lineMass, expPot]
    rwa [h2] at h1
  have hint : Integrable (fun y => Real.exp (-U y)) := by
    by_contra hn
    rw [integral_undef hn] at hpos
    exact lt_irrefl _ hpos
  refine ⟨hpos, hint, fun y => by positivity, ?_, fun x y t h0 h1 => ?_, ?_⟩
  · exact (h.smooth.continuous.measurable.neg.exp).div_const _
  · have h2 := smoothMass_logConcave hs ((0 : ℝ), x) ((0 : ℝ), y) t h0 h1
    have h3 : (1 - t) • ((0 : ℝ), x) + t • ((0 : ℝ), y) = ((0 : ℝ), (1 - t) • x + t • y) := by
      ext <;> simp
    rw [h3] at h2
    simp only [expPot, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero] at h2
    rw [Real.div_rpow (Real.exp_pos _).le hpos.le, Real.div_rpow (Real.exp_pos _).le hpos.le,
      div_mul_div_comm, ← Real.rpow_add hpos, show 1 - t + t = 1 by ring, Real.rpow_one]
    exact div_le_div_of_nonneg_right h2 hpos.le
  · rw [integral_div]; exact div_self hpos.ne'

/-- The Poincaré inequality for the weight, with some constant. -/
private theorem weight_poincare (hSZ : Inputs.SongZhang) {U : Vec k → ℝ} {α β : ℝ}
    (h : SectionPotential U α β) : ∃ C : ℝ, 0 ≤ C ∧ ∀ b : Vec k → ℝ, ContDiff ℝ ∞ b →
      HasCompactSupport b → ∃ m : ℝ,
        (∫ y, (b y - m) ^ 2 * Real.exp (-U y)) ≤
          C * ∫ y, Real.exp (-U y) * Inputs.gradSq b y := by
  obtain ⟨hZ, hi, hf⟩ := weight_density h
  obtain ⟨C, hC, hP⟩ := poincare_of_cov hSZ
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = ∫ y, Real.exp (-U y) := ⟨_, rfl⟩
  rw [← hZd] at hZ hf
  obtain ⟨R, hR⟩ : ∃ R, R = max (topEig (cov fun y => Real.exp (-U y) / Z)) 0 := ⟨_, rfl⟩
  have hR0 : 0 ≤ R := by rw [hR]; exact le_max_right _ _
  refine ⟨C * R, by positivity, fun b hb hbc => ?_⟩
  have hgc : Continuous (Inputs.gradSq b) :=
    continuous_finsetSum _ fun i _ => (gen_pder_smooth hb i).continuous.pow 2
  have hgs : HasCompactSupport (Inputs.gradSq b) :=
    (hbc.fderiv ℝ).comp_left (g := fun L : Vec k →L[ℝ] ℝ => ∑ i, L (Pi.single i 1) ^ 2) (by simp)
  obtain ⟨B1, hB1⟩ := hb.continuous.bounded_above_of_compact_support hbc
  obtain ⟨B2, hB2⟩ := hgc.bounded_above_of_compact_support hgs
  have h1 := hP k _ R hf hR0 (fun v => (quad_le_topEig_mul _ v).trans
    (mul_le_mul_of_nonneg_right (by rw [hR]; exact le_max_left _ _) (sqNorm_nonneg v))) b hb
    ⟨max B1 B2, fun x => ⟨(hB1 x).trans (le_max_left _ _),
      (le_abs_self _).trans ((hB2 x).trans (le_max_right _ _))⟩⟩
  refine ⟨∫ z, b z * (Real.exp (-U z) / Z), ?_⟩
  have e1 (g : Vec k → ℝ) : (∫ y, g y * (Real.exp (-U y) / Z)) =
      (∫ y, g y * Real.exp (-U y)) / Z := by
    rw [← integral_div]
    exact integral_congr_ae (Eventually.of_forall fun y => by simp only; ring)
  rw [e1 (fun y => (b y - ∫ z, b z * (Real.exp (-U z) / Z)) ^ 2), e1 (Inputs.gradSq b),
    ← mul_div_assoc, div_le_div_iff_of_pos_right hZ] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun y => mul_comm _ _)

/-! ### Cutoffs -/

private theorem exists_cutoff (k : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ N : ℕ, 1 ≤ N →
    ∃ η : Vec k → ℝ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ (∀ y, 0 ≤ η y ∧ η y ≤ 1) ∧
      (∀ y, ‖y‖ ≤ N → η y = 1) ∧ (∀ y, η y ≠ 0 → ‖y‖ ≤ 2 * N) ∧
      (∀ y, Inputs.gradSq η y ≤ K / N ^ 2) ∧ ∀ y, 2 * N < ‖y‖ → Inputs.gradSq η y = 0 := by
  let χ : ContDiffBump (0 : Vec k) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ ∞ (χ : Vec k → ℝ) := χ.contDiff
  have hgc : Continuous (Inputs.gradSq (χ : Vec k → ℝ)) :=
    continuous_finsetSum _ fun i _ => (gen_pder_smooth hχ i).continuous.pow 2
  have hgs : HasCompactSupport (Inputs.gradSq (χ : Vec k → ℝ)) :=
    (χ.hasCompactSupport.fderiv ℝ).comp_left
      (g := fun L : Vec k →L[ℝ] ℝ => ∑ i, L (Pi.single i 1) ^ 2) (by simp)
  obtain ⟨K, hK⟩ := hgc.bounded_above_of_compact_support hgs
  refine ⟨K, (norm_nonneg _).trans (hK 0), fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (N : ℝ)⁻¹ := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; positivity
  have hη : ContDiff ℝ ∞ (fun y : Vec k => χ (c • y)) :=
    hχ.comp (contDiff_const_smul c)
  have hnorm (y : Vec k) : ‖c • y‖ = ‖y‖ / N := by
    rw [norm_smul, Real.norm_of_nonneg hc0.le, hc, inv_mul_eq_div]
  have hout (y : Vec k) (hy : χ (c • y) ≠ 0) : ‖y‖ ≤ 2 * N := by
    have h1 : c • y ∈ Function.support (χ : Vec k → ℝ) := hy
    rw [χ.support_eq] at h1
    have h2 : ‖y‖ / N < 2 := by rw [← hnorm]; exact mem_ball_zero_iff.mp h1
    rw [div_lt_iff₀ hN0] at h2
    exact h2.le
  have hgrad (y : Vec k) : Inputs.gradSq (fun y : Vec k => χ (c • y)) y =
      c ^ 2 * Inputs.gradSq (χ : Vec k → ℝ) (c • y) := by
    have h1 : fderiv ℝ (fun y : Vec k => χ (c • y)) y = c • fderiv ℝ (χ : Vec k → ℝ) (c • y) := by
      have g1 := ((hχ.differentiable (by simp)) (c • y)).hasFDerivAt
      have g2 : HasFDerivAt (fun y : Vec k => c • y) (c • ContinuousLinearMap.id ℝ (Vec k)) y :=
        (hasFDerivAt_id y).const_smul c
      have g3 := (g1.comp y g2).fderiv
      have g4 : (fun y : Vec k => χ (c • y)) = (χ : Vec k → ℝ) ∘ fun y : Vec k => c • y := rfl
      rw [g4, g3]
      ext v; simp
    unfold Inputs.gradSq
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : (c • fderiv ℝ (χ : Vec k → ℝ) (c • y)) (Pi.single i 1) =
        c * fderiv ℝ (χ : Vec k → ℝ) (c • y) (Pi.single i 1) := rfl
    rw [h2, mul_pow]
  refine ⟨fun y => χ (c • y), hη, ?_, fun y => ⟨χ.nonneg, χ.le_one⟩, fun y hy => ?_, hout,
    fun y => ?_, fun y hy => ?_⟩
  · refine HasCompactSupport.intro (isCompact_closedBall (0 : Vec k) (2 * N)) fun y hy => ?_
    by_contra h
    exact hy (mem_closedBall_zero_iff.mpr (hout y h))
  · refine χ.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ?_)
    rw [hnorm, div_le_iff₀ hN0]
    change ‖y‖ ≤ 1 * N
    rw [one_mul]; exact hy
  · rw [hgrad, hc, inv_pow, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right ((le_abs_self _).trans (hK _)) (by positivity)
  · rw [hgrad]
    have h1 : fderiv ℝ (χ : Vec k → ℝ) (c • y) = 0 := by
      by_contra h
      have h2 := support_fderiv_subset ℝ (Function.mem_support.mpr h)
      rw [χ.tsupport_eq] at h2
      have h3 : ‖y‖ / N ≤ 2 := by rw [← hnorm]; exact mem_closedBall_zero_iff.mp h2
      rw [div_le_iff₀ hN0] at h3
      linarith
    simp [Inputs.gradSq, h1]

/-! ### Weakly harmonic functions -/

private theorem lipschitz_ball {f : Vec k → ℝ} (hf : ContDiff ℝ ∞ f) (r : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Metric.closedBall (0 : Vec k) r, ∀ y ∈ Metric.closedBall (0 : Vec k) r,
      |f x - f y| ≤ L * ‖x - y‖ := by
  have h0 : ContDiff ℝ 1 f := hf.of_le (by simp)
  have h1 : LocallyLipschitzOn (Metric.closedBall (0 : Vec k) r) f :=
    h0.locallyLipschitz.locallyLipschitzOn
  obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (isCompact_closedBall _ _) h1
  exact ⟨L, L.coe_nonneg, fun x hx y hy => by
    have := hL.dist_le_mul x hx y hy
    rwa [Real.dist_eq, dist_eq_norm] at this⟩

/-- The mollified and cut off function has small energy. -/
private theorem small_energy {U g : Vec k → ℝ} (hU : ContDiff ℝ ∞ U) (hg : Measurable g)
    (h2 : Integrable fun y => g y ^ 2 * Real.exp (-U y))
    (hwi : Integrable fun y => g y * Real.exp (-U y))
    (hw2 : Integrable fun y => (g y * Real.exp (-U y)) ^ 2)
    (ho : ∀ q : Vec k → ℝ, ContDiff ℝ ∞ q → HasCompactSupport q →
      (∫ y, g y * Real.exp (-U y) * generator U q y) = 0)
    {η : Vec k → ℝ} {K : ℝ} {N : ℕ} (hN : 1 ≤ N) (hK : 0 ≤ K) (hη : ContDiff ℝ ∞ η)
    (hηc : HasCompactSupport η) (hη1 : ∀ y, 0 ≤ η y ∧ η y ≤ 1)
    (hη2 : ∀ y, η y ≠ 0 → ‖y‖ ≤ 2 * N) (hη3 : ∀ y, Inputs.gradSq η y ≤ K / N ^ 2)
    (hη4 : ∀ y, 2 * N < ‖y‖ → Inputs.gradSq η y = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / N ∧ ∀ ψ : Vec k → ℝ, Moll ψ ε →
      (∫ y, Real.exp (-U y) * Inputs.gradSq (fun x =>
        Real.exp (U x) * mol ψ (fun y => g y * Real.exp (-U y)) x * η x) y) ≤
          (9 * K * (∫ y, g y ^ 2 * Real.exp (-U y)) + 2) / N ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  obtain ⟨w, hw⟩ : ∃ w : Vec k → ℝ, w = fun y => g y * Real.exp (-U y) := ⟨_, rfl⟩
  have hwm : Measurable w := by rw [hw]; exact hg.mul hU.continuous.measurable.neg.exp
  have hw2' : Integrable (fun x => w x ^ 2) := by rw [hw]; exact hw2
  have hwa : Integrable (fun x => |w x|) := by rw [hw]; exact hwi.abs
  have hwa2 : Integrable (fun x => |w x| ^ 2) := by simpa only [sq_abs] using hw2'
  have ho : ∀ q : Vec k → ℝ, ContDiff ℝ ∞ q → HasCompactSupport q →
      (∫ y, w y * generator U q y) = 0 := by rw [hw]; exact ho
  simp only [← hw]
  have hwi' : Integrable w := by rw [hw]; exact hwi
  obtain ⟨D, hD⟩ : ∃ D, D = Metric.closedBall (0 : Vec k) (2 * N + 1) := ⟨_, rfl⟩
  obtain ⟨L0, hL0, hLU⟩ := lipschitz_ball hU (2 * N + 1)
  have hLi (i : Fin k) := lipschitz_ball (gen_pder_smooth hU i) (2 * N + 1)
  choose Li hLi0 hLi using hLi
  obtain ⟨L, hL⟩ : ∃ L, L = 1 + L0 + ∑ i, Li i := ⟨_, rfl⟩
  have hsum0 : 0 ≤ ∑ i, Li i := Finset.sum_nonneg fun i _ => hLi0 i
  have hL1 : 1 ≤ L := by rw [hL]; linarith
  have hLL0 : L0 ≤ L := by rw [hL]; linarith
  have hLLi (i : Fin k) : Li i ≤ L := by
    have := Finset.single_le_sum (fun i _ => hLi0 i) (Finset.mem_univ i)
    rw [hL]; linarith
  obtain ⟨A, hA⟩ := (isCompact_closedBall (0 : Vec k) (2 * N + 1)).exists_bound_of_continuousOn
    hU.continuous.rexp.continuousOn
  have hA0 : 0 ≤ A := (norm_nonneg _).trans
    (hA 0 (mem_closedBall_zero_iff.mpr (by rw [norm_zero]; positivity)))
  obtain ⟨G2, hG2⟩ : ∃ G2, G2 = ∫ x, w x ^ 2 := ⟨_, rfl⟩
  have hG20 : 0 ≤ G2 := by rw [hG2]; exact integral_nonneg fun _ => sq_nonneg _
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = k * A * G2 := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (N * (1 + Q)) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθN : θ ≤ 1 / N := by
    rw [hθ]
    refine one_div_le_one_div_of_le hN0 ?_
    nlinarith
  have hθ1 : θ ≤ 1 := hθN.trans ((div_le_one hN0).mpr hN1)
  have hθQ : Q * θ ^ 2 ≤ 1 / N ^ 2 := by
    have e : Q * θ ^ 2 = Q / (1 + Q) ^ 2 * (1 / N ^ 2) := by rw [hθ]; field_simp
    rw [e]
    refine mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).mpr ?_)
    nlinarith
  have hεL : L * (θ / L) = θ := by field_simp
  have hεθ : θ / L ≤ θ := div_le_self hθ0.le hL1
  refine ⟨θ / L, by positivity, hεθ.trans hθN, fun ψ hψ => ?_⟩
  have hu := mol_smooth hψ hwi'.locallyIntegrable
  obtain ⟨H, hH⟩ : ∃ H : Vec k → ℝ, H = fun x => Real.exp (U x) * mol ψ w x := ⟨_, rfl⟩
  have hHs : ContDiff ℝ ∞ H := by rw [hH]; exact (Real.contDiff_exp.comp hU).mul hu
  have hWs : ContDiff ℝ ∞ (fun y => Real.exp (-U y)) := Real.contDiff_exp.comp hU.neg
  have hHW : mol ψ w = fun x => H x * Real.exp (-U x) := by
    funext x
    rw [hH]
    rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have hdW (i : Fin k) (y : Vec k) :
      pder i (fun y => Real.exp (-U y)) y = -pder i U y * Real.exp (-U y) := by
    have g1 := ((hU.differentiable (by simp)) y).hasFDerivAt.neg.exp.fderiv
    have g2 : (fun y => Real.exp (-U y)) = fun y => Real.exp ((-U) y) := rfl
    unfold pder
    rw [g2, g1]
    simp [mul_comm]
  obtain ⟨c, hc⟩ : ∃ c : Fin k → Vec k → ℝ, c = fun i y =>
      mol ψ (fun x => w x * pder i U x) y - pder i U y * mol ψ w y := ⟨_, rfl⟩
  have hul (i : Fin k) : LocallyIntegrable (fun x => w x * pder i U x) := by
    rw [locallyIntegrable_iff]
    exact fun K hK => (hwi'.locallyIntegrable.integrableOn_isCompact hK).mul_continuousOn
      (gen_pder_smooth hU i).continuous.continuousOn hK
  have hcc (i : Fin k) : Continuous (c i) := by
    rw [hc]
    exact (mol_smooth hψ (hul i)).continuous.sub
      ((gen_pder_smooth hU i).continuous.mul hu.continuous)
  have h0 := weak_identity hψ hU hwm hwi' ho (q := fun x => H x * η x ^ 2)
    (hHs.mul (hη.pow 2)) (hηc.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)).mul_left
  have he := energy (c := c) hWs.continuous (fun y => Real.exp_pos _) hHs hη hηc hcc (by
    rw [← h0]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    refine Finset.sum_congr rfl fun i _ => ?_
    have e1 : pder i (mol ψ w) y = H y * (-pder i U y * Real.exp (-U y)) +
        Real.exp (-U y) * pder i H y := by
      rw [hHW, gen_pder_mul hHs hWs, hdW]
    have e2 : c i y = mol ψ (fun x => w x * pder i U x) y -
        pder i U y * (H y * Real.exp (-U y)) := by rw [hc]; simp only; rw [hHW]
    rw [e1, e2]; ring)
  have hH' : (fun x => Real.exp (U x) * mol ψ w x * η x) = fun x => H x * η x := by rw [hH]
  rw [hH']
  refine he.trans ?_
  -- near points
  have hnear {y t : Vec k} (hy : ‖y‖ ≤ 2 * N) (ht : ψ t ≠ 0) :
      y ∈ Metric.closedBall (0 : Vec k) (2 * N + 1) ∧
        y - t ∈ Metric.closedBall (0 : Vec k) (2 * N + 1) ∧ ‖t‖ ≤ θ / L := by
    have h1 := hψ.small t ht
    refine ⟨mem_closedBall_zero_iff.mpr (by linarith), mem_closedBall_zero_iff.mpr ?_, h1⟩
    calc ‖y - t‖ ≤ ‖y‖ + ‖t‖ := norm_sub_le _ _
      _ ≤ _ := by linarith
  obtain ⟨M, hM0, hM⟩ := moll_bound hψ
  have hψi {u : Vec k → ℝ} (hu : Integrable u) (y : Vec k) : Integrable (fun t => ψ t * u (y - t)) :=
    (hu.comp_sub_left y).bdd_mul (c := M) hψ.smooth.continuous.aestronglyMeasurable
      (Eventually.of_forall fun t => by rw [Real.norm_of_nonneg (hψ.nonneg t)]; exact hM t)
  -- the first integral
  have a1 := mol_integral hψ h2
  have p1 (y : Vec k) : Real.exp (-U y) * (H y ^ 2 * Inputs.gradSq η y) ≤
      K / N ^ 2 * (3 * mol ψ (fun y => g y ^ 2 * Real.exp (-U y)) y) := by
    have hm0 : 0 ≤ mol ψ (fun y => g y ^ 2 * Real.exp (-U y)) y :=
      integral_nonneg fun t => mul_nonneg (hψ.nonneg t) (by positivity)
    rcases le_or_gt ‖y‖ (2 * N) with hy | hy
    · have e1 : Real.exp (-U y) * H y ^ 2 = Real.exp (U y) * mol ψ w y ^ 2 := by
        rw [hH]
        have : Real.exp (-U y) * Real.exp (U y) = 1 := by
          rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
        calc _ = (Real.exp (-U y) * Real.exp (U y)) * (Real.exp (U y) * mol ψ w y ^ 2) := by ring
          _ = _ := by rw [this, one_mul]
      have e2 : Real.exp (U y) * mol ψ w y ^ 2 ≤
          3 * mol ψ (fun y => g y ^ 2 * Real.exp (-U y)) y := by
        refine (mul_le_mul_of_nonneg_left (mol_sq hψ hwi' hw2' y) (Real.exp_pos _).le).trans ?_
        rw [mol_apply, mol_apply, ← integral_const_mul, ← integral_const_mul]
        refine integral_mono ((hψi hw2' y).const_mul _) ((hψi h2 y).const_mul _) fun t => ?_
        by_cases ht : ψ t = 0
        · simp [ht]
        · obtain ⟨d1, d2, d3⟩ := hnear hy ht
          have d4 := hLU y d1 (y - t) d2
          rw [sub_sub_cancel] at d4
          have d5 : U y - U (y - t) ≤ 1 := by
            have d6 : L0 * ‖t‖ ≤ L * (θ / L) := mul_le_mul hLL0 d3 (norm_nonneg _) (by linarith)
            rw [hεL] at d6
            linarith [le_abs_self (U y - U (y - t))]
          have d7 : Real.exp (U y) * Real.exp (-U (y - t)) ≤ 3 := by
            rw [← Real.exp_add]
            refine (Real.exp_le_exp.mpr (by linarith : U y + -U (y - t) ≤ 1)).trans ?_
            linarith [Real.exp_one_lt_d9]
          have d8 : 0 ≤ ψ t * (g (y - t) ^ 2 * Real.exp (-U (y - t))) :=
            mul_nonneg (hψ.nonneg t) (by positivity)
          have d9 := mul_le_mul_of_nonneg_right d7 d8
          rw [hw]
          simp only
          calc _ = Real.exp (U y) * Real.exp (-U (y - t)) *
                (ψ t * (g (y - t) ^ 2 * Real.exp (-U (y - t)))) := by ring
            _ ≤ _ := d9
      have hgr0 : 0 ≤ Inputs.gradSq η y := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc _ = (Real.exp (-U y) * H y ^ 2) * Inputs.gradSq η y := by ring
        _ ≤ (3 * mol ψ (fun y => g y ^ 2 * Real.exp (-U y)) y) * (K / N ^ 2) := by
            rw [e1]; exact mul_le_mul e2 (hη3 y) hgr0 (by positivity)
        _ = _ := by ring
    · rw [hη4 y hy, mul_zero, mul_zero]; positivity
  have b1 : (∫ y, Real.exp (-U y) * (H y ^ 2 * Inputs.gradSq η y)) ≤
      K / N ^ 2 * (3 * ∫ y, g y ^ 2 * Real.exp (-U y)) := by
    have h3 := integral_mono_of_nonneg (Eventually.of_forall fun y =>
      mul_nonneg (Real.exp_pos (-U y)).le (mul_nonneg (sq_nonneg (H y))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _))) ((a1.1.const_mul 3).const_mul (K / N ^ 2))
      (Eventually.of_forall p1)
    rwa [integral_const_mul, integral_const_mul, a1.2] at h3
  -- the second integral
  have a2 := mol_integral hψ hw2'
  have p2 (y : Vec k) : (∑ i, c i y ^ 2) * η y ^ 2 / Real.exp (-U y) ≤
      k * A * θ ^ 2 * mol ψ (fun x => w x ^ 2) y := by
    have hm0 : 0 ≤ mol ψ (fun x => w x ^ 2) y :=
      integral_nonneg fun t => mul_nonneg (hψ.nonneg t) (sq_nonneg _)
    by_cases hy0 : η y = 0
    · rw [hy0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div]
      positivity
    · have hy := hη2 y hy0
      have c1 (i : Fin k) : |c i y| ≤ θ * mol ψ (fun x => |w x|) y := by
        have e1 : c i y = ∫ t, ψ t * (w (y - t) * pder i U (y - t)) -
            pder i U y * (ψ t * w (y - t)) := by
          have j1 : Integrable (fun t => ψ t * (w (y - t) * pder i U (y - t))) := by
            have := (hψ.compact.convolutionExists_left (lsmul ℝ ℝ) hψ.smooth.continuous (hul i)) y
            exact this
          rw [integral_sub j1 ((hψi hwi' y).const_mul _), integral_const_mul, hc]
          rfl
        rw [e1, mol_apply, ← integral_const_mul]
        refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg
          (Eventually.of_forall fun t => abs_nonneg _) ((hψi hwa y).const_mul θ)
          (Eventually.of_forall fun t => ?_))
        by_cases ht : ψ t = 0
        · simp [ht]
        · obtain ⟨d1, d2, d3⟩ := hnear hy ht
          have d4 := hLi i (y - t) d2 y d1
          have d5 : ‖y - t - y‖ = ‖t‖ := by rw [sub_sub_cancel_left, norm_neg]
          rw [d5] at d4
          have d6 : Li i * ‖t‖ ≤ L * (θ / L) := mul_le_mul (hLLi i) d3 (norm_nonneg _) (by linarith)
          rw [hεL] at d6
          have d7 : ψ t * (w (y - t) * pder i U (y - t)) - pder i U y * (ψ t * w (y - t)) =
              (pder i U (y - t) - pder i U y) * (ψ t * w (y - t)) := by ring
          simp only
          rw [d7, abs_mul, abs_mul, abs_of_nonneg (hψ.nonneg t)]
          exact mul_le_mul_of_nonneg_right (d4.trans d6)
            (mul_nonneg (hψ.nonneg t) (abs_nonneg _))
      have c2 (i : Fin k) : c i y ^ 2 ≤ θ ^ 2 * mol ψ (fun x => w x ^ 2) y := by
        have d1 := pow_le_pow_left₀ (abs_nonneg _) (c1 i) 2
        have d2 := mol_sq hψ hwa hwa2 y
        simp only [sq_abs] at d1 d2
        rw [mul_pow] at d1
        exact d1.trans (mul_le_mul_of_nonneg_left d2 (sq_nonneg _))
      have c3 : (∑ i, c i y ^ 2) ≤ k * (θ ^ 2 * mol ψ (fun x => w x ^ 2) y) := by
        refine (Finset.sum_le_sum fun i _ => c2 i).trans (le_of_eq ?_)
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have c4 : η y ^ 2 ≤ 1 := pow_le_one₀ (hη1 y).1 (hη1 y).2
      have c5 : Real.exp (U y) ≤ A := by
        have := hA y (mem_closedBall_zero_iff.mpr (by linarith))
        rwa [Real.norm_of_nonneg (Real.exp_pos _).le] at this
      have c6 : 0 ≤ ∑ i, c i y ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [div_eq_mul_inv, ← Real.exp_neg, neg_neg]
      calc _ ≤ (∑ i, c i y ^ 2) * 1 * A :=
            mul_le_mul (mul_le_mul_of_nonneg_left c4 c6) c5 (Real.exp_pos _).le (by linarith)
        _ ≤ k * (θ ^ 2 * mol ψ (fun x => w x ^ 2) y) * 1 * A := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c3 zero_le_one) hA0
        _ = _ := by ring
  have b2 : (∫ y, (∑ i, c i y ^ 2) * η y ^ 2 / Real.exp (-U y)) ≤ 1 / N ^ 2 := by
    have h3 := integral_mono_of_nonneg (Eventually.of_forall fun y =>
      div_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg (c i y)) (sq_nonneg (η y)))
        (Real.exp_pos (-U y)).le) (a2.1.const_mul (k * A * θ ^ 2)) (Eventually.of_forall p2)
    rw [integral_const_mul, a2.2, ← hG2] at h3
    refine h3.trans (le_trans (le_of_eq ?_) hθQ)
    rw [hQ]; ring
  calc _ ≤ 3 * (K / N ^ 2 * (3 * ∫ y, g y ^ 2 * Real.exp (-U y))) + 2 * (1 / N ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left b1 (by norm_num))
          (mul_le_mul_of_nonneg_left b2 (by norm_num))
    _ = _ := by ring

/-- A square integrable function orthogonal to the range of the generator is constant. -/
theorem weak_harmonic_const (hSZ : Inputs.SongZhang) {U : Vec k → ℝ} {α β : ℝ}
    (h : SectionPotential U α β) {g : Vec k → ℝ} (hg : Measurable g)
    (h2 : Integrable fun y => g y ^ 2 * Real.exp (-U y))
    (ho : ∀ q : Vec k → ℝ, ContDiff ℝ ∞ q → HasCompactSupport q →
      (∫ y, g y * generator U q y * Real.exp (-U y)) = 0) :
    ∃ c : ℝ, ∀ᵐ y, g y = c := by
  obtain ⟨hZ, hWi, hf⟩ := weight_density h
  have hU := h.smooth
  have hWm : Measurable (fun y => Real.exp (-U y)) := hU.continuous.measurable.neg.exp
  -- the weight is bounded
  obtain ⟨B, hB0, hB⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, Real.exp (-U y) ≤ B := by
    obtain ⟨A, b, hb, hA⟩ := hf.envelope
    refine ⟨Real.exp A * ∫ x, Real.exp (-U x), by positivity, fun y => ?_⟩
    have h1 := hA y
    rw [div_le_iff₀ hZ] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hZ.le)
    linarith [mul_nonneg hb.le (norm_nonneg y)]
  have hwi : Integrable (fun y => g y * Real.exp (-U y)) := by
    refine (h2.add hWi).mono' (hg.mul hWm).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    have hp := Real.exp_pos (-U y)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
    have : |g y| ≤ g y ^ 2 + 1 := by nlinarith [sq_abs (g y), sq_nonneg (|g y| - 1), abs_nonneg (g y)]
    nlinarith
  have hw2 : Integrable (fun y => (g y * Real.exp (-U y)) ^ 2) := by
    refine (h2.mul_const B).mono' ((hg.mul hWm).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    have hp := Real.exp_pos (-U y)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    calc _ = g y ^ 2 * Real.exp (-U y) * Real.exp (-U y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB y) (by positivity)
  have ho' : ∀ q : Vec k → ℝ, ContDiff ℝ ∞ q → HasCompactSupport q →
      (∫ y, g y * Real.exp (-U y) * generator U q y) = 0 := fun q hq hc => by
    rw [← ho q hq hc]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  obtain ⟨K, hK, hcut⟩ := exists_cutoff k
  obtain ⟨CP, hCP, hpoin⟩ := weight_poincare hSZ h
  obtain ⟨E, hE⟩ : ∃ E, E = CP * (9 * K * (∫ y, g y ^ 2 * Real.exp (-U y)) + 2) := ⟨_, rfl⟩
  -- one approximation for every `n`
  have hstep (n : ℕ) : ∃ (φ : ContDiffBump (0 : Vec k)) (η : Vec k → ℝ) (m : ℝ),
      φ.rOut ≤ 1 / ((n + 1 : ℕ) : ℝ) ∧ φ.rOut ≤ 2 * φ.rIn ∧ (∀ y, ‖y‖ ≤ ((n + 1 : ℕ) : ℝ) → η y = 1) ∧
      Integrable (fun y => (Real.exp (U y) * mol (φ.normed volume)
        (fun y => g y * Real.exp (-U y)) y * η y - m) ^ 2 * Real.exp (-U y)) ∧
      (∫ y, (Real.exp (U y) * mol (φ.normed volume) (fun y => g y * Real.exp (-U y)) y * η y - m) ^ 2 *
        Real.exp (-U y)) ≤ E / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    obtain ⟨η, t1, t2, t3, t4, t5, t6, t7⟩ := hcut (n + 1) (by omega)
    obtain ⟨ε, hε, hε1, hen⟩ := small_energy hU hg h2 hwi hw2 ho' (by omega : 1 ≤ n + 1) hK t1 t2
      t3 t5 t6 t7
    let φ : ContDiffBump (0 : Vec k) := ⟨ε / 2, ε, by positivity, by linarith⟩
    have hφ : Moll (φ.normed volume) ε := moll_bump φ
    have hbs : ContDiff ℝ ∞ (fun y => Real.exp (U y) * mol (φ.normed volume)
        (fun y => g y * Real.exp (-U y)) y * η y) :=
      ((Real.contDiff_exp.comp hU).mul (mol_smooth hφ hwi.locallyIntegrable)).mul t1
    have hbc : HasCompactSupport (fun y => Real.exp (U y) * mol (φ.normed volume)
        (fun y => g y * Real.exp (-U y)) y * η y) := t2.mul_left
    obtain ⟨m, hm⟩ := hpoin _ hbs hbc
    refine ⟨φ, η, m, hε1, ?_, t4, ?_, hm.trans ?_⟩
    · change ε ≤ 2 * (ε / 2); linarith
    · have hWc : Continuous (fun y => Real.exp (-U y)) := hU.continuous.neg.rexp
      have j1 : Integrable (fun y => (Real.exp (U y) * mol (φ.normed volume)
          (fun y => g y * Real.exp (-U y)) y * η y) *
          ((Real.exp (U y) * mol (φ.normed volume) (fun y => g y * Real.exp (-U y)) y * η y -
            2 * m) * Real.exp (-U y))) :=
        gen_int (hbs.continuous.mul ((hbs.continuous.sub continuous_const).mul hWc)) hbc.mul_right
      refine (j1.add (hWi.const_mul (m ^ 2))).congr (Eventually.of_forall fun y => ?_)
      simp only [Pi.add_apply]
      ring
    · rw [hE, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (hen _ hφ) hCP
  choose φ η m r1 r2 r3 r4 r5 using hstep
  obtain ⟨b, hb⟩ : ∃ b : ℕ → Vec k → ℝ, b = fun n y => Real.exp (U y) *
    mol ((φ n).normed volume) (fun y => g y * Real.exp (-U y)) y * η n y := ⟨_, rfl⟩
  have hN0 (n : ℕ) : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hlimN : Tendsto (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  -- pointwise convergence
  have hr : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    squeeze_zero (fun n => (φ n).rOut_pos.le) r1 hlimN
  have hae1 : ∀ᵐ y, Tendsto (fun n => b n y) atTop (𝓝 (g y)) := by
    have h3 := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := volume)
      (φ := φ) (K := 2) hr (Eventually.of_forall r2) hwi.locallyIntegrable
    filter_upwards [h3] with y hy
    have h4 : Tendsto (fun n => Real.exp (U y) * mol ((φ n).normed volume)
        (fun y => g y * Real.exp (-U y)) y * 1) atTop
        (𝓝 (Real.exp (U y) * (g y * Real.exp (-U y)) * 1)) := (hy.const_mul _).mul_const 1
    have h5 : Real.exp (U y) * (g y * Real.exp (-U y)) * 1 = g y := by
      have : Real.exp (U y) * Real.exp (-U y) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc _ = g y * (Real.exp (U y) * Real.exp (-U y)) := by ring
        _ = _ := by rw [this, mul_one]
    rw [h5] at h4
    refine h4.congr' ?_
    obtain ⟨n₀, hn₀⟩ := exists_nat_ge ‖y‖
    filter_upwards [eventually_ge_atTop n₀] with n hn
    rw [hb]
    simp only
    rw [r3 n y (hn₀.trans (by exact_mod_cast (by omega : n₀ ≤ n + 1)))]
  -- summable errors
  have hE0 : 0 ≤ E := by
    have h3 := r5 0
    have h4 : 0 ≤ E / ((0 + 1 : ℕ) : ℝ) ^ 2 := le_trans (integral_nonneg fun y =>
      mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) h3
    simpa using h4
  have hae2 : ∀ᵐ y, Tendsto (fun n => b n y - m n) atTop (𝓝 0) := by
    have hsum : Summable (fun n : ℕ => E / ((n + 1 : ℕ) : ℝ) ^ 2) := by
      have h3 : Summable (fun n : ℕ => 1 / ((n : ℕ) : ℝ) ^ 2) :=
        Real.summable_one_div_nat_pow.mpr one_lt_two
      have h4 := ((summable_nat_add_iff 1).mpr h3).mul_left E
      refine h4.congr fun n => ?_
      ring
    have hmeas (n : ℕ) : AEMeasurable (fun y => ENNReal.ofReal ((b n y - m n) ^ 2 *
        Real.exp (-U y))) volume := by
      rw [hb]; exact (r4 n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hfin : (∫⁻ y, ∑' n, ENNReal.ofReal ((b n y - m n) ^ 2 * Real.exp (-U y))) ≠ ⊤ := by
      rw [lintegral_tsum hmeas]
      refine ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top (ENNReal.tsum_le_tsum fun n => ?_)
      have h3 := r4 n
      have h4 := r5 n
      rw [hb]
      rw [← ofReal_integral_eq_lintegral_ofReal h3 (Eventually.of_forall fun y =>
        mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)]
      exact ENNReal.ofReal_le_ofReal h4
    filter_upwards [ae_lt_top' (AEMeasurable.tsum hmeas) hfin] with y hy
    have h3 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hy.ne
    have hp := Real.exp_pos (-U y)
    have h4 : Tendsto (fun n => (b n y - m n) ^ 2 * Real.exp (-U y)) atTop (𝓝 0) := by
      have h5 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h3
      refine (h5.congr fun n => ?_)
      exact ENNReal.toReal_ofReal (mul_nonneg (sq_nonneg _) hp.le)
    have h5 : Tendsto (fun n => (b n y - m n) ^ 2) atTop (𝓝 0) := by
      have h6 := h4.mul_const (Real.exp (-U y))⁻¹
      rw [zero_mul] at h6
      refine h6.congr fun n => ?_
      rw [mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
    have h6 : Tendsto (fun n => Real.sqrt ((b n y - m n) ^ 2)) atTop (𝓝 0) := by
      simpa using h5.sqrt
    simp only [Real.sqrt_sq_eq_abs] at h6
    exact (tendsto_zero_iff_abs_tendsto_zero _).mpr h6
  have hae3 : ∀ᵐ y, Tendsto m atTop (𝓝 (g y)) := by
    filter_upwards [hae1, hae2] with y h3 h4
    have h5 := h3.sub h4
    simpa using h5
  obtain ⟨y₀, hy₀⟩ := hae3.exists
  exact ⟨g y₀, hae3.mono fun y hy => tendsto_nhds_unique hy hy₀⟩

/-! ### Density of the range -/

private theorem generator_add {U q p : Vec k → ℝ} (hq : ContDiff ℝ ∞ q) (hp : ContDiff ℝ ∞ p) :
    generator U (fun x => q x + p x) = fun y => generator U q y + generator U p y := by
  funext y
  have h1 (i : Fin k) : pder i (fun x => q x + p x) = fun y => pder i q y + pder i p y := by
    funext y; exact gen_pder_add hq hp i y
  simp only [generator, h1, gen_pder_add (gen_pder_smooth hq _) (gen_pder_smooth hp _), mul_add,
    Finset.sum_add_distrib]
  ring

private theorem generator_smul {U q : Vec k → ℝ} (c : ℝ) (hq : ContDiff ℝ ∞ q) :
    generator U (fun x => c * q x) = fun y => c * generator U q y := by
  funext y
  have h1 (i : Fin k) : pder i (fun x => c * q x) = fun y => c * pder i q y := by
    funext y; exact gen_pder_const_mul c hq i y
  simp only [generator, h1, gen_pder_const_mul c (gen_pder_smooth hq _)]
  rw [mul_add, mul_neg, Finset.mul_sum, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The range of the generator on test functions is dense in the functions of mean zero. -/
theorem generator_dense (hSZ : Inputs.SongZhang) {U : Vec k → ℝ} {α β : ℝ}
    (h : SectionPotential U α β) {f : Vec k → ℝ} (hf : Measurable f)
    (h2 : Integrable fun y => f y ^ 2 * Real.exp (-U y))
    (h0 : (∫ y, f y * Real.exp (-U y)) = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Vec k → ℝ, ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧
      (∫ y, (generator U q y - f y) ^ 2 * Real.exp (-U y)) ≤ δ := by
  obtain ⟨hZ, hWi, hdens⟩ := weight_density h
  obtain ⟨Z, hZd⟩ : ∃ Z, Z = ∫ y, Real.exp (-U y) := ⟨_, rfl⟩
  rw [← hZd] at hZ hdens
  have hl := hdens.props.1
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = densityLaw (fun y => Real.exp (-U y) / Z) := ⟨_, rfl⟩
  have hprob : IsProbabilityMeasure μ := by rw [hμ]; exact hl.prob
  have hI (b : Vec k → ℝ) : (∫ y, b y ∂μ) = (∫ y, b y * Real.exp (-U y)) / Z := by
    rw [hμ, ← integral_div]
    refine (hl.integral b).trans ?_
    simp only [mul_div_assoc]
  have hInt (b : Vec k → ℝ) : Integrable b μ ↔ Integrable (fun y => b y * Real.exp (-U y)) := by
    rw [hμ]
    refine hl.integrable_iff.trans ?_
    simp only [← mul_div_assoc]
    simp only [div_eq_mul_inv]
    exact integrable_mul_const_iff (inv_ne_zero hZ.ne').isUnit _
  have hac : volume ≪ μ := by
    rw [hμ, densityLaw]
    refine withDensity_absolutelyContinuous' ?_ (Eventually.of_forall fun y => ?_)
    · exact hdens.measurable.ennreal_ofReal.aemeasurable
    · exact (ENNReal.ofReal_pos.mpr (div_pos (Real.exp_pos _) hZ)).ne'
  have hac' : μ ≪ volume := by rw [hμ]; exact withDensity_absolutelyContinuous _ _
  have hgenL {q : Vec k → ℝ} (hq : ContDiff ℝ ∞ q) (hc : HasCompactSupport q) :
      MemLp (generator U q) 2 μ := by
    obtain ⟨M, hM⟩ := (gen_smooth h.smooth hq).continuous.bounded_above_of_compact_support
      (gen_compact (U := U) hc)
    exact MemLp.of_bound (gen_smooth h.smooth hq).continuous.aestronglyMeasurable M
      (Eventually.of_forall hM)
  have hfL : MemLp f 2 μ := by
    rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable, hInt]
    exact h2
  -- the range as a subspace
  let S : Submodule ℝ (Lp ℝ 2 μ) :=
    { carrier := {F | ∃ q : Vec k → ℝ, ContDiff ℝ ∞ q ∧ HasCompactSupport q ∧ F =ᵐ[μ] generator U q}
      add_mem' := by
        rintro F G ⟨q, q1, q2, q3⟩ ⟨p, p1, p2, p3⟩
        refine ⟨fun x => q x + p x, q1.add p1, q2.add p2, ?_⟩
        rw [generator_add q1 p1]
        filter_upwards [Lp.coeFn_add F G, q3, p3] with y a1 a2 a3
        rw [a1, Pi.add_apply, a2, a3]
      zero_mem' := by
        refine ⟨fun _ => 0, contDiff_const, HasCompactSupport.zero, ?_⟩
        have e : generator U (fun _ : Vec k => (0 : ℝ)) = 0 := by
          have := generator_smul (U := U) (q := fun _ : Vec k => (0 : ℝ)) 0 contDiff_const
          simp only [mul_zero, zero_mul] at this
          exact this
        rw [e]
        exact Lp.coeFn_zero ℝ 2 μ
      smul_mem' := by
        rintro c F ⟨q, q1, q2, q3⟩
        refine ⟨fun x => c * q x, contDiff_const.mul q1, q2.mul_left, ?_⟩
        rw [generator_smul c q1]
        filter_upwards [Lp.coeFn_smul c F, q3] with y a1 a2
        rw [a1, Pi.smul_apply, a2, smul_eq_mul] }
  have hmem : hfL.toLp f ∈ S.topologicalClosure := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure, Submodule.mem_orthogonal]
    intro G hG
    rw [Submodule.mem_orthogonal] at hG
    obtain ⟨g, hgm, hgG⟩ : ∃ g : Vec k → ℝ, Measurable g ∧ G =ᵐ[μ] g :=
      ⟨_, (Lp.stronglyMeasurable G).measurable, Eventually.of_forall fun _ => rfl⟩
    have hgL : MemLp g 2 μ := (memLp_congr_ae hgG).mp (Lp.memLp G)
    have hg2 : Integrable (fun y => g y ^ 2 * Real.exp (-U y)) := by
      rw [← hInt (fun y => g y ^ 2)]
      exact (memLp_two_iff_integrable_sq hgm.aestronglyMeasurable).mp hgL
    obtain ⟨c, hc⟩ := weak_harmonic_const hSZ h hgm hg2 fun q hq hqc => by
      have a1 := hG ((hgenL hq hqc).toLp _) ⟨q, hq, hqc, MemLp.coeFn_toLp _⟩
      rw [L2.inner_def] at a1
      have a2 : (∫ y, g y * generator U q y ∂μ) = 0 := by
        rw [← a1]
        refine integral_congr_ae ?_
        filter_upwards [hgG, (hgenL hq hqc).coeFn_toLp] with y b1 b2
        rw [b1, b2]
        simp [mul_comm]
      rw [hI, div_eq_zero_iff] at a2
      exact a2.resolve_right hZ.ne'
    rw [L2.inner_def]
    have a3 : (∫ y, inner ℝ (G y) ((hfL.toLp f) y) ∂μ) = ∫ y, c * f y ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hgG, hfL.coeFn_toLp, hac'.ae_le hc] with y b1 b2 b3
      rw [b1, b2, b3]
      simp [mul_comm]
    rw [a3, integral_const_mul, hI, h0, zero_div, mul_zero]
  have hcl : hfL.toLp f ∈ closure (S : Set (Lp ℝ 2 μ)) := hmem
  obtain ⟨F, ⟨q, q1, q2, q3⟩, hF⟩ := Metric.mem_closure_iff.mp hcl (Real.sqrt (δ / Z))
    (Real.sqrt_pos.mpr (by positivity))
  refine ⟨q, q1, q2, ?_⟩
  have e1 : ‖F - hfL.toLp f‖ ^ 2 = ∫ y, (generator U q y - f y) ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub F (hfL.toLp f), q3, hfL.coeFn_toLp] with y b1 b2 b3
    rw [b1, Pi.sub_apply, b2, b3]
    simp [sq]
  have e2 : ‖F - hfL.toLp f‖ ^ 2 ≤ δ / Z := by
    rw [dist_comm, dist_eq_norm] at hF
    calc _ ≤ Real.sqrt (δ / Z) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hF.le 2
      _ = _ := Real.sq_sqrt (by positivity)
  rw [e1, hI, div_le_div_iff_of_pos_right hZ] at e2
  exact e2

end CubeMarginal
