-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Core.LossFinite
public import LogConcaveEntropy278.ConditionalGap

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CubeMarginal

variable {d k : ℕ} {p : Vec d × Vec k → ℝ}

open LogConcaveEntropy278 (Law JointMoments jointDensity densityMeasure)
open LogConcaveEntropy278.Affine (FiniteSecondMoments)

set_option maxHeartbeats 1000000

private theorem lossIdentity_integrable_of_mass {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℝ} (h : (∫ x, f x ∂μ) = 1) :
    Integrable f μ := by
  by_contra hn
  exact one_ne_zero (h.symm.trans (integral_undef hn))

private theorem lossIdentity_marginal_law
    (hp : Law (volume.prod volume) p)
    (hl : Integrable (fun x => marginal p x * Real.log (marginal p x))) :
    Law volume (marginal p) := by
  have hmass : (∫ x, marginal p x) = 1 := by
    unfold marginal
    rw [← integral_prod p hp.integrable]
    exact hp.mass
  exact ⟨fun x => integral_nonneg fun y => hp.nonneg (x, y),
    lossIdentity_integrable_of_mass hmass, hmass, hl⟩

private theorem lossIdentity_marginal_measurable (hp : Measurable p) :
    Measurable (marginal p) := by
  change Measurable (fun x => ∫ y, p (x, y))
  first
  | exact hp.stronglyMeasurable.integral_prod_right'.measurable
  | exact hp.stronglyMeasurable.integral_prod_right.measurable
  | exact hp.integral_prod_right'
  | exact hp.integral_prod_right
  | fun_prop

private theorem lossIdentity_marginal_ne (hp : Measurable p) :
    ∀ᵐ x ∂baseLaw p, marginal p x ≠ 0 := by
  have hm := lossIdentity_marginal_measurable hp
  unfold baseLaw densityLaw
  rw [ae_withDensity_iff hm.ennreal_ofReal]
  exact Filter.Eventually.of_forall fun x hx h => hx (by simp [h])

private theorem lossIdentity_fiber_law
    (hp : Law (volume.prod volume) p) (hm : Measurable p) :
    ∀ᵐ x ∂baseLaw p, Law volume (fiber p x) := by
  have hlog : ∀ᵐ x, Integrable
      (fun y => p (x, y) * Real.log (p (x, y))) := by
    first
    | exact hp.logInt.prod_right_ae
    | exact hp.logInt.prod_left_ae
  have hlog' : ∀ᵐ x ∂baseLaw p, Integrable
      (fun y => p (x, y) * Real.log (p (x, y))) := by
    unfold baseLaw densityLaw
    rw [ae_withDensity_iff (lossIdentity_marginal_measurable hm).ennreal_ofReal]
    filter_upwards [hlog] with x hl
    exact fun _ => hl
  filter_upwards [lossIdentity_marginal_ne hm, hlog'] with x hx hl
  have hn : 0 ≤ marginal p x :=
    integral_nonneg fun y => hp.nonneg (x, y)
  have hs : Integrable (fun y => p (x, y)) := by
    by_contra h
    exact hx (integral_undef h)
  have hmass : (∫ y, fiber p x y) = 1 := by
    unfold fiber
    rw [integral_div]
    exact div_self hx
  refine ⟨fun y => div_nonneg (hp.nonneg (x, y)) hn,
    lossIdentity_integrable_of_mass hmass, hmass, ?_⟩
  have hi := (hl.sub (hs.mul_const (Real.log (marginal p x)))).div_const
    (marginal p x)
  apply hi.congr
  refine Filter.Eventually.of_forall fun y => ?_
  change (p (x, y) * Real.log (p (x, y)) -
      p (x, y) * Real.log (marginal p x)) / marginal p x =
    (p (x, y) / marginal p x) * Real.log (p (x, y) / marginal p x)
  by_cases hy : p (x, y) = 0
  · simp [hy]
  · rw [Real.log_div hy hx]
    ring

private theorem lossIdentity_density_ae
    (hp : Law (volume.prod volume) p) (hm : Measurable p)
    (hf : Law volume (marginal p)) :
    jointDensity (marginal p) (fiber p) =ᵐ[volume.prod volume] p := by
  let q := jointDensity (marginal p) (fiber p)
  have hmarg := lossIdentity_marginal_measurable hm
  have hqm : Measurable q := by
    exact (hmarg.comp measurable_fst).mul
      (hm.div (hmarg.comp measurable_fst))
  have hq0 (z : Vec d × Vec k) : 0 ≤ q z := by
    exact mul_nonneg (hf.nonneg z.1)
      (div_nonneg (hp.nonneg z) (hf.nonneg z.1))
  have hle (z : Vec d × Vec k) : q z ≤ p z := by
    change marginal p z.1 * (p z / marginal p z.1) ≤ p z
    by_cases h : marginal p z.1 = 0
    · simpa [h] using hp.nonneg z
    · rw [mul_div_cancel₀ _ h]
  have hqi : Integrable q (volume.prod volume) := by
    apply hp.integrable.mono' hqm.aestronglyMeasurable
    exact Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hq0 z)]
      exact hle z
  have hmass : (∫ z, q z ∂volume.prod volume) = 1 := by
    rw [integral_prod q hqi, ← hf.mass]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    change (∫ y, marginal p x * (p (x, y) / marginal p x)) = marginal p x
    rw [integral_const_mul, integral_div]
    change marginal p x * (marginal p x / marginal p x) = marginal p x
    by_cases hx : marginal p x = 0
    · simp [hx]
    · rw [div_self hx, mul_one]
  have hz : (∫ z, (p z - q z) ∂volume.prod volume) = 0 := by
    rw [integral_sub hp.integrable hqi, hp.mass, hmass, sub_self]
  have ha : (fun z => p z - q z) =ᵐ[volume.prod volume] 0 :=
    (integral_eq_zero_iff_of_nonneg
      (fun z => sub_nonneg.mpr (hle z)) (hp.integrable.sub hqi)).mp hz
  filter_upwards [ha] with z hz'
  exact (sub_eq_zero.mp hz').symm

private theorem lossIdentity_laws
    (hp : EvenLogConcaveDensity p)
    (hpl : Integrable (fun z => p z * Real.log (p z)))
    (hfl : Integrable (fun x => marginal p x * Real.log (marginal p x)))
    (h2 : JointMoments p) :
    Law (volume.prod volume) p ∧
    Law volume (marginal p) ∧
    (∀ᵐ x ∂baseLaw p, Law volume (fiber p x)) ∧
    jointDensity (marginal p) (fiber p) =ᵐ[volume.prod volume] p ∧
    Law (volume.prod volume) (jointDensity (marginal p) (fiber p)) ∧
    JointMoments (jointDensity (marginal p) (fiber p)) := by
  have hp' : Law (volume.prod volume) p :=
    ⟨hp.nonneg, lossIdentity_integrable_of_mass hp.mass, hp.mass, hpl⟩
  have hm := lossIdentity_marginal_law hp' hfl
  have hg := lossIdentity_fiber_law hp' hp.measurable
  have he := lossIdentity_density_ae hp' hp.measurable hm
  refine ⟨hp', hm, hg, he, ?_, ?_⟩
  · refine ⟨?_, hp'.integrable.congr he.symm,
      (integral_congr_ae he).trans hp'.mass, ?_⟩
    · intro z
      exact mul_nonneg (hm.nonneg z.1)
        (div_nonneg (hp.nonneg z) (hm.nonneg z.1))
    · apply hp'.logInt.congr
      filter_upwards [he] with z hz
      rw [hz]
  · intro i
    apply (h2 i).congr
    filter_upwards [he] with z hz
    rw [hz]

private theorem lossIdentity_cubeGap {n : ℕ} (f : Vec n → ℝ) :
    LogConcaveEntropy278.cubeGap f = gap f := by
  unfold LogConcaveEntropy278.cubeGap LogConcaveEntropy278.gap
  rw [Fintype.card_fin]
  rfl

private theorem lossIdentity_joint_congr {q : Vec d × Vec k → ℝ}
    (he : q =ᵐ[volume.prod volume] p) :
    jointCov q = jointCov p ∧ LogConcaveEntropy278.jointGap q = jointGap p := by
  have hm : jointMean q = jointMean p := by
    funext i
    unfold jointMean
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [hz]
  have hc : jointCov q = jointCov p := by
    unfold jointCov
    rw [hm]
    ext i j
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [hz]
  have hent : entropy q = entropy p := by
    unfold entropy
    congr 1
    apply integral_congr_ae
    filter_upwards [he] with z hz
    rw [hz]
  refine ⟨hc, ?_⟩
  change 2 * entropy q - (Fintype.card (Fin d ⊕ Fin k) : ℝ) * Real.log 12 -
    Real.log (jointCov q).det = jointGap p
  simp [jointGap, hent, hc, Fintype.card_sum, Nat.cast_add]

private theorem lossIdentity_loss_congr
    (he : jointDensity (marginal p) (fiber p) =ᵐ[volume.prod volume] p) :
    LogConcaveEntropy278.cubeGap (marginal p) +
      (∫ x, LogConcaveEntropy278.cubeGap (fiber p x)
        ∂densityMeasure volume (marginal p)) -
      LogConcaveEntropy278.jointGap (jointDensity (marginal p) (fiber p)) =
        loss p := by
  have h := (lossIdentity_joint_congr he).2
  simp only [h, lossIdentity_cubeGap, loss, fiberGap] <;> rfl

private theorem lossIdentity_sum {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (f : ι → α → ℝ) (h : ∀ i, Integrable (f i) μ)
    (s : Finset ι) :
    Integrable (fun z => ∑ i ∈ s, f i z) μ ∧
    (∫ z, ∑ i ∈ s, f i z ∂μ) = ∑ i ∈ s, ∫ z, f i z ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine ⟨(h i).add ih.1, ?_⟩
    rw [integral_add (h i) ih.1, ih.2]

private theorem lossIdentity_linearMean {α ι κ : Type*}
    [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    (w : α → ℝ) (v : α → ι → ℝ) (a : ι → ℝ)
    (hv : ∀ i, Integrable (fun z => v z i * w z) μ ∧
      (∫ z, v z i * w z ∂μ) = a i)
    (T : Matrix κ ι ℝ) (i : κ) :
    Integrable (fun z => T.mulVec (v z) i * w z) μ ∧
      (∫ z, T.mulVec (v z) i * w z ∂μ) = T.mulVec a i := by
  let f := fun (j : ι) (z : α) => T i j * (v z j * w z)
  have hi (j : ι) : Integrable (f j) μ :=
    (hv j).1.const_mul (T i j)
  have hs := lossIdentity_sum f hi Finset.univ
  have he : (fun z => T.mulVec (v z) i * w z) =
      fun z => ∑ j, f j z := by
    funext z
    change (∑ j, T i j * v z j) * w z = _
    rw [Finset.sum_mul]
    simp only [f, mul_assoc]
  rw [he]
  refine ⟨hs.1, ?_⟩
  rw [hs.2]
  change (∑ j, ∫ z, f j z ∂μ) = ∑ j, T i j * a j
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold f
  rw [integral_const_mul, (hv j).2]

private theorem lossIdentity_product {α ι κ : Type*}
    [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    (w : α → ℝ) (u : α → ι → ℝ) (A : Matrix ι ι ℝ)
    (hu : ∀ i j, Integrable (fun z => u z i * u z j * w z) μ ∧
      A i j = ∫ z, u z i * u z j * w z ∂μ)
    (T : Matrix κ ι ℝ) (i j : κ) :
    Integrable (fun z => T.mulVec (u z) i * T.mulVec (u z) j * w z) μ ∧
    (T * A * T.transpose) i j =
      ∫ z, T.mulVec (u z) i * T.mulVec (u z) j * w z ∂μ := by
  let f := fun (l t : ι) (z : α) =>
    (T i t * T j l) * (u z t * u z l * w z)
  have hi (l t : ι) : Integrable (f l t) μ :=
    (hu t l).1.const_mul (T i t * T j l)
  have hin (l : ι) := lossIdentity_sum (f l) (hi l) Finset.univ
  have hout := lossIdentity_sum (fun l z => ∑ t, f l t z)
    (fun l => (hin l).1) Finset.univ
  have he : (fun z => T.mulVec (u z) i * T.mulVec (u z) j * w z) =
      fun z => ∑ l, ∑ t, f l t z := by
    funext z
    change (∑ t, T i t * u z t) * (∑ l, T j l * u z l) * w z = _
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold f
    ring
  rw [he]
  refine ⟨hout.1, ?_⟩
  rw [hout.2]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [(hin l).2]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold f
  rw [integral_const_mul, ← (hu t l).2]
  ring

private theorem lossIdentity_square {α ι κ : Type*}
    [MeasurableSpace α] [Fintype ι] {μ : Measure α}
    (w : α → ℝ) (v : α → ι → ℝ) (a : ι → ℝ) (A : Matrix ι ι ℝ)
    (hw : Integrable w μ) (hw1 : (∫ z, w z ∂μ) = 1)
    (hv : ∀ i, Integrable (fun z => v z i * w z) μ ∧
      (∫ z, v z i * w z ∂μ) = a i)
    (hA : ∀ i j, Integrable (fun z => (v z - a) i * (v z - a) j * w z) μ ∧
      A i j = ∫ z, (v z - a) i * (v z - a) j * w z ∂μ)
    (T : Matrix κ ι ℝ) (b : κ → ℝ) (i : κ) :
    Integrable (fun z => (T.mulVec (v z) i - b i) ^ 2 * w z) μ ∧
    (∫ z, (T.mulVec (v z) i - b i) ^ 2 * w z ∂μ) =
      (T * A * T.transpose) i i + (T.mulVec a i - b i) ^ 2 := by
  let c := T.mulVec a i
  let t := c - b i
  let r := fun z => T.mulVec (v z) i - c
  have hm := lossIdentity_linearMean w v a hv T i
  have hr : Integrable (fun z => r z * w z) μ ∧
      (∫ z, r z * w z ∂μ) = 0 := by
    simp only [r, sub_mul]
    refine ⟨hm.1.sub (hw.const_mul c), ?_⟩
    rw [integral_sub hm.1 (hw.const_mul c), integral_const_mul, hw1, hm.2]
    simp [c]
  have hh := lossIdentity_product w (fun z => v z - a) A hA T i i
  simp only [Matrix.mulVec_sub, Pi.sub_apply] at hh
  change Integrable (fun z => r z * r z * w z) μ ∧
    (T * A * T.transpose) i i = ∫ z, r z * r z * w z ∂μ at hh
  have he : (fun z => (T.mulVec (v z) i - b i) ^ 2 * w z) =
      fun z => r z * r z * w z + (2 * t) * (r z * w z) + t ^ 2 * w z := by
    funext z
    unfold r t
    ring
  rw [he]
  have hi : Integrable
      (fun z => r z * r z * w z + (2 * t) * (r z * w z)) μ :=
    hh.1.add (hr.1.const_mul (2 * t))
  refine ⟨hi.add (hw.const_mul (t ^ 2)), ?_⟩
  rw [integral_add hi (hw.const_mul (t ^ 2)),
    integral_add hh.1 (hr.1.const_mul (2 * t)), integral_const_mul,
    integral_const_mul, hr.2, hw1, ← hh.2]
  simp [t, c]

private def lossIdentity_cols (U : Matrix (Fin k) (Fin d) ℝ) (V : Mat k) :
    Matrix (Fin k) (Fin d ⊕ Fin k) ℝ :=
  Matrix.of fun i => Sum.elim (fun j => U i j) (fun j => V i j)

private theorem lossIdentity_action (L : Matrix (Fin k) (Fin d) ℝ)
    (G : Mat k) (z : Vec d × Vec k) :
    (lossIdentity_cols (-L) G).mulVec (jointCoord z) =
      G.mulVec z.2 - L.mulVec z.1 := by
  funext i
  simp [lossIdentity_cols, Matrix.mulVec, dotProduct, jointCoord,
    Fintype.sum_sum_type, Finset.sum_neg_distrib, sub_eq_add_neg, add_comm]

private theorem lossIdentity_blocks
    (U : Matrix (Fin k) (Fin d) ℝ) (V : Mat k)
    (A : Mat d) (B : Matrix (Fin d) (Fin k) ℝ)
    (C : Matrix (Fin k) (Fin d) ℝ) (D : Mat k) :
    lossIdentity_cols U V * Matrix.fromBlocks A B C D =
      lossIdentity_cols (U * A + V * C) (U * B + V * D) := by
  ext i j
  cases j <;>
    simp [lossIdentity_cols, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks]

private theorem lossIdentity_pair
    (U X : Matrix (Fin k) (Fin d) ℝ) (V Y : Mat k) :
    lossIdentity_cols U V * (lossIdentity_cols X Y).transpose =
      U * X.transpose + V * Y.transpose := by
  ext i j
  simp [lossIdentity_cols, Matrix.mul_apply, Fintype.sum_sum_type, Function.swap]

private theorem lossIdentity_joint_product
    (hp : Law (volume.prod volume) p) (hm : JointMoments p)
    (T : Matrix (Fin k) (Fin d ⊕ Fin k) ℝ) (i j : Fin k) :
    Integrable (fun z => T.mulVec (jointCoord z - jointMean p) i *
      T.mulVec (jointCoord z - jointMean p) j * p z) (volume.prod volume) ∧
    (T * jointCov p * T.transpose) i j =
      ∫ z, T.mulVec (jointCoord z - jointMean p) i *
        T.mulVec (jointCoord z - jointMean p) j * p z ∂volume.prod volume := by
  exact lossIdentity_product p (fun z => jointCoord z - jointMean p)
    (jointCov p) (fun a b => ⟨hm.centered hp a b, rfl⟩) T i j

private theorem lossIdentity_residual_matrix
    (hp : Law (volume.prod volume) p) (hm : JointMoments p) :
    let W := lossIdentity_cols (-regression p) (1 : Mat k)
    residualCov p = W * jointCov p * W.transpose := by
  intro W
  let r : Vec d × Vec k → Vec k :=
    fun z => z.2 - (regression p).mulVec z.1
  have hr (z : Vec d × Vec k) : r z = W.mulVec (jointCoord z) := by
    unfold W r
    rw [lossIdentity_action, Matrix.one_mulVec]
  have hmean (i : Fin k) :
      (∫ z, W.mulVec (jointCoord z) i * p z) = W.mulVec (jointMean p) i :=
    (lossIdentity_linearMean (μ := volume.prod volume) p jointCoord
      (jointMean p) (fun a => ⟨hm.integrable_coord hp a, rfl⟩) W i).2
  ext i j
  change (∫ z, (r z i - ∫ w, r w i * p w) *
    (r z j - ∫ w, r w j * p w) * p z) = _
  simp only [hr, hmean]
  have h := (lossIdentity_joint_product hp hm W i j).2
  simp only [Matrix.mulVec_sub, Pi.sub_apply] at h
  exact h.symm

private theorem lossIdentity_normal
    (hp : Law (volume.prod volume) p) (hm : JointMoments p)
    (hA : (cov (marginal p)).PosDef) :
    let W := lossIdentity_cols (-regression p) (1 : Mat k)
    let S := LogConcaveEntropy278.residualCov (marginal p) p
    W * jointCov p = lossIdentity_cols (0 : Matrix (Fin k) (Fin d) ℝ) S ∧
      residualCov p = S := by
  intro W S
  let A := cov (marginal p)
  let B := LogConcaveEntropy278.mixedBlock p
  let D := LogConcaveEntropy278.lastBlock p
  have hb : jointCov p = Matrix.fromBlocks A B B.transpose D :=
    LogConcaveEntropy278.jointCov_eq_blocks (f := marginal p) hp hm
      (Filter.Eventually.of_forall fun _ => rfl)
  have hc : (jointCov p).submatrix Sum.inr Sum.inl = B.transpose := by
    rw [hb]
    ext i j
    rfl
  have hr : regression p = B.transpose * A⁻¹ := by
    unfold regression
    rw [hc] <;> rfl
  have hu : IsUnit A.det := isUnit_iff_ne_zero.mpr hA.det_pos.ne'
  have hra : regression p * A = B.transpose := by
    rw [hr, Matrix.mul_assoc, Matrix.nonsing_inv_mul A hu, Matrix.mul_one]
  have hs : D - regression p * B = S := by
    rw [hr] <;> rfl
  have hn : W * jointCov p =
      lossIdentity_cols (0 : Matrix (Fin k) (Fin d) ℝ) S := by
    unfold W
    rw [hb, lossIdentity_blocks]
    simp only [Matrix.neg_mul, Matrix.one_mul, hra, neg_add_cancel]
    rw [← hs, sub_eq_add_neg, add_comm D]
  refine ⟨hn, ?_⟩
  have hw : residualCov p = W * jointCov p * W.transpose :=
    lossIdentity_residual_matrix hp hm
  rw [hw, hn]
  unfold W
  rw [lossIdentity_pair]
  simp

private theorem lossIdentity_residual_congr {q : Vec d × Vec k → ℝ}
    (he : q =ᵐ[volume.prod volume] p) :
    LogConcaveEntropy278.residualCov (marginal p) q =
      LogConcaveEntropy278.residualCov (marginal p) p := by
  have hc : LogConcaveEntropy278.jointCov q =
      LogConcaveEntropy278.jointCov p := (lossIdentity_joint_congr he).1
  unfold LogConcaveEntropy278.residualCov LogConcaveEntropy278.lastBlock
    LogConcaveEntropy278.mixedBlock
  rw [hc]

/-- Equation (6.1): the loss is a difference of log determinants. -/
theorem loss_eq (hd : 1 ≤ d) (hk : 1 ≤ k) (hp : EvenLogConcaveDensity p) (hb : CubeBase p)
    (hf : nearness p ≠ ⊤) :
    loss p = Real.log (residualCov p).det - ∫ x, Real.log (cov (fiber p x)).det ∂baseLaw p := by
  obtain ⟨hpl, hfl, h2, _, hA, _, _, hl, _, _, _⟩ :=
    finite_integrals hd hk hp hb hf
  obtain ⟨hp', hm, hg, he, hq, hqm⟩ :=
    lossIdentity_laws hp hpl hfl h2
  have hi := LogConcaveEntropy278.conditional_gap_identity
    (f := marginal p) (g := fiber p) hm hg hq hqm hl
  have hr : residualCov p =
      LogConcaveEntropy278.residualCov (marginal p) p :=
    (lossIdentity_normal hp' h2 hA).2
  rw [lossIdentity_loss_congr he, lossIdentity_residual_congr he, ← hr] at hi
  exact hi

open scoped Matrix.Norms.Elementwise in
set_option backward.isDefEq.respectTransparency false in
private theorem lossIdentity_matrix_integrable
    (hi : ∀ i j, Integrable (fun x => cov (fiber p x) i j) (baseLaw p)) :
    Integrable (fun x => LogConcaveEntropy278.Affine.cov (fiber p x))
      (densityMeasure volume (marginal p)) := by
  change Integrable (fun x (i : Fin k) (j : Fin k) => cov (fiber p x) i j)
    (baseLaw p)
  exact integrable_pi_iff.mpr fun i => integrable_pi_iff.mpr fun j => hi i j

theorem loss_nonneg (hd : 1 ≤ d) (hk : 1 ≤ k) (hp : EvenLogConcaveDensity p) (hb : CubeBase p)
    (hf : nearness p ≠ ⊤) : 0 ≤ loss p := by
  obtain ⟨hpl, hfl, h2, _, _, _, _, hl, hc, _, _⟩ :=
    finite_integrals hd hk hp hb hf
  obtain ⟨_, hm, hg, he, hq, hqm⟩ :=
    lossIdentity_laws hp hpl hfl h2
  have hi := LogConcaveEntropy278.conditional_gap_nonneg
    (f := marginal p) (g := fiber p) hm hg hq hqm
    (lossIdentity_matrix_integrable hc) hl
  rw [lossIdentity_loss_congr he] at hi
  exact hi

private theorem lossIdentity_joint_symmetric (p : Vec d × Vec k → ℝ) :
    (jointCov p).transpose = jointCov p := by
  ext i j
  change (∫ z, (jointCoord z j - jointMean p j) *
      (jointCoord z i - jointMean p i) * p z) =
    ∫ z, (jointCoord z i - jointMean p i) *
      (jointCoord z j - jointMean p j) * p z
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun z =>
    congrArg (fun a : ℝ => a * p z)
      (mul_comm (jointCoord z j - jointMean p j)
        (jointCoord z i - jointMean p i))

private theorem lossIdentity_minimal
    (hp : Law (volume.prod volume) p) (hm : JointMoments p)
    (hA : (cov (marginal p)).PosDef)
    (G : Mat k) (L : Matrix (Fin k) (Fin d) ℝ) :
    let T := lossIdentity_cols (-L) G
    (G * residualCov p * G.transpose).trace ≤
      (T * jointCov p * T.transpose).trace := by
  intro T
  let W := lossIdentity_cols (-regression p) (1 : Mat k)
  let F := T - G * W
  let J := jointCov p
  have hnorm := lossIdentity_normal hp hm hA
  have hn : W * J =
      lossIdentity_cols (0 : Matrix (Fin k) (Fin d) ℝ) (residualCov p) := by
    rw [hnorm.2]
    exact hnorm.1
  have hww : W * J * W.transpose = residualCov p :=
    (lossIdentity_residual_matrix hp hm).symm
  have hwt : W * J * T.transpose = residualCov p * G.transpose := by
    rw [hn]
    unfold T
    rw [lossIdentity_pair]
    simp
  have hz : W * J * F.transpose = 0 := by
    unfold F
    rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_sub,
      ← Matrix.mul_assoc (W * J) W.transpose, hww, hwt, sub_self]
  have hsym : J.transpose = J := lossIdentity_joint_symmetric p
  have hz' : F * J * W.transpose = 0 := by
    have h := congrArg Matrix.transpose hz
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul,
      hsym, ← Matrix.mul_assoc, Matrix.transpose_zero] at h
    exact h
  have he : T * J * T.transpose - G * residualCov p * G.transpose =
      F * J * F.transpose := by
    symm
    calc
      F * J * F.transpose = F * J * T.transpose := by
        change F * J * (T - G * W).transpose = _
        rw [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.mul_sub,
          ← Matrix.mul_assoc (F * J) W.transpose, hz', Matrix.zero_mul, sub_zero]
      _ = T * J * T.transpose - G * residualCov p * G.transpose := by
        unfold F
        rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_assoc G W J,
          Matrix.mul_assoc G (W * J), hwt, Matrix.mul_assoc G (residualCov p)]
  change (G * residualCov p * G.transpose).trace ≤ (T * J * T.transpose).trace
  rw [← sub_nonneg, ← Matrix.trace_sub, he]
  change 0 ≤ ∑ i, (F * J * F.transpose) i i
  refine Finset.sum_nonneg fun i _ => ?_
  change 0 ≤ (F * jointCov p * F.transpose) i i
  rw [(lossIdentity_joint_product hp hm F i i).2]
  exact integral_nonneg fun z => mul_nonneg (mul_self_nonneg _) (hp.nonneg z)

private theorem lossIdentity_fubini
    (hf : Law volume (marginal p))
    (he : jointDensity (marginal p) (fiber p) =ᵐ[volume.prod volume] p)
    (u : Vec d × Vec k → ℝ)
    (hu : Integrable (fun z => u z * p z) (volume.prod volume)) :
    Integrable (fun x => ∫ y, u (x, y) * fiber p x y) (baseLaw p) ∧
    (∫ x, ∫ y, u (x, y) * fiber p x y ∂volume ∂baseLaw p) =
      ∫ z, u z * p z ∂volume.prod volume := by
  let q := jointDensity (marginal p) (fiber p)
  have he' : (fun z => u z * q z) =ᵐ[volume.prod volume]
      (fun z => u z * p z) := by
    filter_upwards [he] with z hz
    change u z * jointDensity (marginal p) (fiber p) z = _
    rw [hz]
  have hi : Integrable (fun z => u z * q z) (volume.prod volume) :=
    hu.congr he'.symm
  have hfun : (fun x => (∫ y, u (x, y) * fiber p x y) * marginal p x) =
      (fun x => ∫ y, u (x, y) * q (x, y)) := by
    funext x
    rw [← integral_mul_const]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    change u (x, y) * fiber p x y * marginal p x =
      u (x, y) * (marginal p x * fiber p x y)
    ring
  constructor
  · change Integrable (fun x => ∫ y, u (x, y) * fiber p x y)
      (densityMeasure volume (marginal p))
    rw [hf.integrable_iff, hfun]
    first
    | exact hi.integral_prod_left
    | exact hi.integral_prod_right
  · change (∫ x, ∫ y, u (x, y) * fiber p x y ∂volume
        ∂densityMeasure volume (marginal p)) = _
    rw [hf.integral, hfun, ← integral_prod _ hi]
    exact integral_congr_ae he'

private theorem lossIdentity_joint_square
    (hp : Law (volume.prod volume) p) (hm : JointMoments p)
    (T : Matrix (Fin k) (Fin d ⊕ Fin k) ℝ) (i : Fin k) :
    Integrable (fun z => T.mulVec (jointCoord z) i ^ 2 * p z)
      (volume.prod volume) ∧
    (∫ z, T.mulVec (jointCoord z) i ^ 2 * p z ∂volume.prod volume) =
      (T * jointCov p * T.transpose) i i + T.mulVec (jointMean p) i ^ 2 := by
  have h := lossIdentity_square (μ := volume.prod volume)
    p jointCoord (jointMean p) (jointCov p) hp.integrable hp.mass
    (fun a => ⟨hm.integrable_coord hp a, rfl⟩)
    (fun a b => ⟨hm.centered hp a b, rfl⟩) T (0 : Vec k) i
  simpa only [Pi.zero_apply, sub_zero] using h

private theorem lossIdentity_fiber_square {f : Vec k → ℝ}
    (hf : Law volume f) (hm : FiniteSecondMoments f)
    (G : Mat k) (b : Vec k) (i : Fin k) :
    (∫ y, (G.mulVec y i - b i) ^ 2 * f y) =
      (G * cov f * G.transpose) i i + (G.mulVec (mean f) i - b i) ^ 2 := by
  exact (lossIdentity_square (μ := volume) f (fun y => y) (mean f) (cov f)
    hf.integrable hf.mass
    (fun a => ⟨LogConcaveEntropy278.Affine.integrable_coord hf hm a, rfl⟩)
    (fun a b => ⟨LogConcaveEntropy278.Affine.integrable_shifted_mul
      hf hm (mean f) a b, rfl⟩) G b i).2

private theorem lossIdentity_cost_trace
    (hp : Law (volume.prod volume) p) (hm : JointMoments p)
    (hA : (cov (marginal p)).PosDef)
    (hf : Law volume (marginal p))
    (hg : ∀ᵐ x ∂baseLaw p, Law volume (fiber p x))
    (he : jointDensity (marginal p) (fiber p) =ᵐ[volume.prod volume] p)
    (hq : JointMoments (jointDensity (marginal p) (fiber p)))
    (G : Mat k) (L : Matrix (Fin k) (Fin d) ℝ) :
    Integrable (fun x => (G * cov (fiber p x) * G.transpose).trace +
      sqNorm (G.mulVec (mean (fiber p x)) - L.mulVec x)) (baseLaw p) ∧
    (G * residualCov p * G.transpose).trace ≤
      ∫ x, ((G * cov (fiber p x) * G.transpose).trace +
        sqNorm (G.mulVec (mean (fiber p x)) - L.mulVec x)) ∂baseLaw p := by
  let T := lossIdentity_cols (-L) G
  let u := fun (i : Fin k) (z : Vec d × Vec k) => T.mulVec (jointCoord z) i ^ 2
  let a := fun (i : Fin k) (x : Vec d) => ∫ y, u i (x, y) * fiber p x y
  have hu (i : Fin k) := lossIdentity_joint_square hp hm T i
  have ha (i : Fin k) := lossIdentity_fubini hf he (u i) (hu i).1
  have hai (i : Fin k) : Integrable (a i) (baseLaw p) := (ha i).1
  have hs := lossIdentity_sum a hai Finset.univ
  have hcond : ∀ᵐ x ∂baseLaw p, FiniteSecondMoments (fiber p x) :=
    LogConcaveEntropy278.JointMoments.conditional
      (f := marginal p) (g := fiber p) hq hf
  have heq : (fun x => ∑ i, a i x) =ᵐ[baseLaw p]
      (fun x => (G * cov (fiber p x) * G.transpose).trace +
        sqNorm (G.mulVec (mean (fiber p x)) - L.mulVec x)) := by
    filter_upwards [hg, hcond] with x hx hmx
    change (∑ i, a i x) =
      (∑ i, (G * cov (fiber p x) * G.transpose) i i) +
        ∑ i, (G.mulVec (mean (fiber p x)) i - L.mulVec x i) ^ 2
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← lossIdentity_fiber_square hx hmx G (L.mulVec x) i]
    unfold a u T
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y =>
      congrArg (fun v : Vec k => v i ^ 2 * fiber p x y)
        (lossIdentity_action L G (x, y))
  refine ⟨hs.1.congr heq, ?_⟩
  rw [← integral_congr_ae heq, hs.2]
  have hmin : (G * residualCov p * G.transpose).trace ≤
      (T * jointCov p * T.transpose).trace :=
    lossIdentity_minimal hp hm hA G L
  refine hmin.trans ?_
  change (∑ i, (T * jointCov p * T.transpose) i i) ≤
    ∑ i, ∫ x, a i x ∂baseLaw p
  refine Finset.sum_le_sum fun i _ => ?_
  have hei : (∫ x, a i x ∂baseLaw p) =
      ∫ z, T.mulVec (jointCoord z) i ^ 2 * p z ∂volume.prod volume :=
    (ha i).2
  rw [hei, (hu i).2]
  exact le_add_of_nonneg_right (sq_nonneg _)

private theorem lossIdentity_logdet {S : Mat k} (hS : S.det ≠ 0)
    (G : Mat k) (hG : G.det ≠ 0) :
    Real.log (G * S * G.transpose).det =
      Real.log S.det + 2 * Real.log G.det := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Real.log_mul (mul_ne_zero hG hS) hG, Real.log_mul hG hS]
  ring

private theorem lossIdentity_congruence_posDef {S : Mat k} (hS : S.PosDef)
    (G : Mat k) (hG : G.det ≠ 0) :
    (G * S * G.transpose).PosDef := by
  have hu : IsUnit G.transpose.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hG
  have hinj : Function.Injective G.transpose.mulVec := by
    intro x y h
    have he := congrArg (G.transpose⁻¹).mulVec h
    simpa only [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
      Matrix.one_mulVec] using he
  have hc : (G.transpose.conjTranspose * S * G.transpose).PosDef := by
    first
    | exact hS.conjTranspose_mul_mul_same hinj
    | exact hS.conjTranspose_mul_mul_same G.transpose hinj
  have ht : G.transpose.conjTranspose = G := by
    ext i j
    simp
  rw [ht] at hc
  exact hc

private theorem lossIdentity_trace_sub_one (M : Mat k) :
    (M - 1).trace = M.trace - (k : ℝ) := by
  rw [Matrix.trace_sub]
  simp

/-- The loss is at most the mean cost relative to any linear coordinates and any linear
approximation of the conditional mean. -/
theorem loss_le_cost (hd : 1 ≤ d) (hk : 1 ≤ k) (hp : EvenLogConcaveDensity p) (hb : CubeBase p)
    (hf : nearness p ≠ ⊤) (G : Mat k) (hG : G.det ≠ 0) (L : Matrix (Fin k) (Fin d) ℝ)
    (hi : Integrable (fun x => sqNorm (G.mulVec (mean (fiber p x)) - L.mulVec x)) (baseLaw p)) :
    loss p ≤ ∫ x, ((G * cov (fiber p x) * G.transpose - 1).trace -
      Real.log (G * cov (fiber p x) * G.transpose).det +
        sqNorm (G.mulVec (mean (fiber p x)) - L.mulVec x)) ∂baseLaw p := by
  obtain ⟨hpl, hfl, h2, _, hA, hS, hC, hl, _, _, _⟩ :=
    finite_integrals hd hk hp hb hf
  obtain ⟨hp', hm, hg, he, _, hqm⟩ :=
    lossIdentity_laws hp hpl hfl h2
  letI : IsProbabilityMeasure (baseLaw p) := hm.prob
  let c := 2 * Real.log G.det
  let t := fun x => (G * cov (fiber p x) * G.transpose).trace +
    sqNorm (G.mulVec (mean (fiber p x)) - L.mulVec x)
  let l := fun x => Real.log (cov (fiber p x)).det
  have ht : Integrable t (baseLaw p) ∧
      (G * residualCov p * G.transpose).trace ≤ ∫ x, t x ∂baseLaw p :=
    lossIdentity_cost_trace hp' h2 hA hm hg he hqm G L
  have hl' : Integrable l (baseLaw p) := hl
  have hbound := LogConcaveEntropy278.logdet_le_trace_sub_dim
    (lossIdentity_congruence_posDef hS G hG)
  rw [lossIdentity_logdet hS.det_pos.ne' G hG] at hbound
  have hle : Real.log (residualCov p).det + c ≤
      (∫ x, t x ∂baseLaw p) - (k : ℝ) :=
    hbound.trans (sub_le_sub ht.2 le_rfl)
  have hcost :
      (fun x => (G * cov (fiber p x) * G.transpose - 1).trace -
        Real.log (G * cov (fiber p x) * G.transpose).det +
          sqNorm (G.mulVec (mean (fiber p x)) - L.mulVec x)) =ᵐ[baseLaw p]
      (fun x => (t x - (k : ℝ)) - (l x + c)) := by
    filter_upwards [hC] with x hx
    rw [lossIdentity_trace_sub_one, lossIdentity_logdet hx.det_pos.ne' G hG]
    unfold t l c
    ring
  have hconst (a : ℝ) : (∫ _ : Vec d, a ∂baseLaw p) = a := by simp
  have hk' : Integrable (fun _ : Vec d => (k : ℝ)) (baseLaw p) :=
    integrable_const _
  have hc' : Integrable (fun _ : Vec d => c) (baseLaw p) :=
    integrable_const _
  have htk : Integrable (fun x => t x - (k : ℝ)) (baseLaw p) :=
    ht.1.sub hk'
  have hlc : Integrable (fun x => l x + c) (baseLaw p) :=
    hl'.add hc'
  rw [loss_eq hd hk hp hb hf, integral_congr_ae hcost,
    integral_sub htk hlc,
    integral_sub ht.1 hk', integral_add hl' hc', hconst, hconst]
  change Real.log (residualCov p).det - (∫ x, l x ∂baseLaw p) ≤
    (∫ x, t x ∂baseLaw p) - (k : ℝ) - ((∫ x, l x ∂baseLaw p) + c)
  linarith only [hle]

/-- The covariance of the residual in blocks of the joint covariance. -/
theorem residualCov_blocks (hd : 1 ≤ d) (hk : 1 ≤ k) (hp : EvenLogConcaveDensity p)
    (hb : CubeBase p) (hf : nearness p ≠ ⊤) :
    cov (marginal p) = (jointCov p).submatrix Sum.inl Sum.inl ∧
      residualCov p = (jointCov p).submatrix Sum.inr Sum.inr -
        ((jointCov p).submatrix Sum.inl Sum.inr).transpose *
          ((jointCov p).submatrix Sum.inl Sum.inl)⁻¹ *
            (jointCov p).submatrix Sum.inl Sum.inr := by
  obtain ⟨hpl, hfl, h2, _, hA, _, _, _, _, _, _⟩ := finite_integrals hd hk hp hb hf
  obtain ⟨hp', _, _, _, _, _⟩ := lossIdentity_laws hp hpl hfl h2
  have hbl : jointCov p = Matrix.fromBlocks (cov (marginal p))
      (LogConcaveEntropy278.mixedBlock p) (LogConcaveEntropy278.mixedBlock p).transpose
      (LogConcaveEntropy278.lastBlock p) :=
    LogConcaveEntropy278.jointCov_eq_blocks (f := marginal p) hp' h2
      (Filter.Eventually.of_forall fun _ => rfl)
  have hc : cov (marginal p) = (jointCov p).submatrix Sum.inl Sum.inl := by
    rw [hbl]; ext i j; rfl
  refine ⟨hc, ?_⟩
  rw [← hc]
  exact (lossIdentity_normal hp' h2 hA).2

end CubeMarginal
