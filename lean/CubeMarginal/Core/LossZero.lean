-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Core.LossIdentity

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped Matrix

namespace CubeMarginal

variable {d k : ℕ} {p : Vec d × Vec k → ℝ}

private def lossZero_aug (C : Mat k) (v : Vec k) : Mat k :=
  Matrix.of fun i j => C i j + v i * v j

private def lossZero_error (p : Vec d × Vec k → ℝ) (x : Vec d) : Vec k :=
  mean (fiber p x) - (regression p).mulVec x

private theorem lossZero_star (A : Mat k) : Aᴴ = A.transpose := by
  ext i j
  simp

open scoped MatrixOrder in
private theorem lossZero_whiten {S : Mat k} (hS : S.PosDef) :
    ∃ G B : Mat k, G.det ≠ 0 ∧ G * S * G.transpose = 1 ∧ B * G = 1 := by
  let B := CFC.sqrt S
  have h0 : 0 ≤ S := Matrix.nonneg_iff_posSemidef.mpr hS.posSemidef
  have hB : B.PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)
  have hBt : B.transpose = B := by
    rw [← lossZero_star B]
    exact hB.isHermitian.eq
  have hBB : B * B.transpose = S := by
    rw [hBt]
    exact CFC.sqrt_mul_sqrt_self S h0
  have hd : B.det ≠ 0 := by
    intro he
    have hh := congrArg Matrix.det hBB
    rw [Matrix.det_mul, he, zero_mul] at hh
    exact hS.det_pos.ne' hh.symm
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hd
  have hleft : B⁻¹ * B = 1 := Matrix.nonsing_inv_mul B hu
  have hright : B * B⁻¹ = 1 := Matrix.mul_nonsing_inv B hu
  refine ⟨B⁻¹, B, ?_, ?_, hright⟩
  · intro he
    have hh := congrArg Matrix.det hleft
    simp [Matrix.det_mul, he] at hh
  · calc
      B⁻¹ * S * (B⁻¹).transpose =
          (B⁻¹ * B) * (B⁻¹ * B).transpose := by
            rw [← hBB, Matrix.transpose_mul]
            simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hleft, Matrix.transpose_one, Matrix.one_mul]

private theorem lossZero_strict {A : Mat k} (hA : A.PosSemidef) (hd : A.det ≠ 0) :
    0 ≤ A.trace - (k : ℝ) - Real.log A.det ∧
      (A.trace - (k : ℝ) - Real.log A.det = 0 → A = 1) := by
  let l := hA.isHermitian.eigenvalues
  have hdet : A.det = ∏ i, l i := by
    simpa [l] using hA.isHermitian.det_eq_prod_eigenvalues
  have htr : A.trace = ∑ i, l i := by
    simpa [l] using hA.isHermitian.trace_eq_sum_eigenvalues
  have hn : ∀ i, l i ≠ 0 := by
    have hh : (∏ i, l i) ≠ 0 := by
      rw [← hdet]
      exact hd
    intro i
    exact Finset.prod_ne_zero_iff.mp hh i (Finset.mem_univ i)
  have hp : ∀ i, 0 < l i := by
    intro i
    exact lt_of_le_of_ne (hA.eigenvalues_nonneg i) (hn i).symm
  let g : Fin k → ℝ := fun i => l i - 1 - Real.log (l i)
  have hg : ∀ i, 0 ≤ g i := by
    intro i
    dsimp only [g]
    linarith [Real.log_le_sub_one_of_pos (hp i)]
  have hs : (∑ i, g i) = A.trace - (k : ℝ) - Real.log A.det := by
    rw [htr, hdet, Real.log_prod (fun i _ => hn i)]
    simp [g, Finset.sum_sub_distrib]
  constructor
  · rw [← hs]
    exact Finset.sum_nonneg fun i _ => hg i
  · intro he
    have hz : (∑ i, g i) = 0 := hs.trans he
    have hl : hA.isHermitian.eigenvalues = fun _ => 1 := by
      funext i
      have hle : g i ≤ ∑ j, g j :=
        Finset.single_le_sum (fun j _ => hg j) (Finset.mem_univ i)
      have hgi : g i = 0 := le_antisymm (hle.trans_eq hz) (hg i)
      change l i = 1
      by_contra hne
      have hlog : Real.log (l i) ≠ 0 := by
        intro h
        apply hne
        rw [← Real.exp_log (hp i), h, Real.exp_zero]
      have hlt := Real.add_one_lt_exp hlog
      rw [Real.exp_log (hp i)] at hlt
      dsimp only [g] at hgi
      linarith
    simpa [hl, Function.comp_def, Matrix.diagonal_one] using
      hA.isHermitian.spectral_theorem

private theorem lossZero_trace_aug (G C : Mat k) (v : Vec k) :
    (G * lossZero_aug C v * G.transpose).trace =
      (G * C * G.transpose).trace + sqNorm (G.mulVec v) := by
  change (∑ i, (G * lossZero_aug C v * G.transpose) i i) =
    (∑ i, (G * C * G.transpose) i i) + ∑ i, (G.mulVec v i) ^ 2
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [lossZero_aug, Matrix.mul_apply, Matrix.of_apply, Matrix.transpose_apply,
    Matrix.mulVec, dotProduct, sq, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem lossZero_sqNorm_eq {v : Vec k} (hv : sqNorm v = 0) : v = 0 := by
  funext i
  have hle : v i ^ 2 ≤ ∑ j, v j ^ 2 :=
    Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ i)
  change (∑ j, v j ^ 2) = 0 at hv
  change v i = 0
  nlinarith [sq_nonneg (v i)]

private theorem lossZero_point {S C G B : Mat k} (v : Vec k)
    (hS : S.PosDef) (hC : C.PosDef) (hG : G.det ≠ 0)
    (hGS : G * S * G.transpose = 1) (hB : B * G = 1) :
    let f := (G * lossZero_aug C v * G.transpose).trace - (k : ℝ) -
      (Real.log C.det - Real.log S.det)
    0 ≤ f ∧ (f = 0 → v = 0 ∧ C = S) := by
  intro f
  have hlog' (M : Mat k) (hM : M.PosDef) :
      Real.log (G * M * G.transpose).det =
        Real.log G.det + Real.log M.det + Real.log G.det := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Real.log_mul (mul_ne_zero hG hM.det_pos.ne') hG,
      Real.log_mul hG hM.det_pos.ne']
  have hlog : Real.log (G * C * G.transpose).det =
      Real.log C.det - Real.log S.det := by
    have hh := hlog' S hS
    rw [hGS, Matrix.det_one, Real.log_one] at hh
    rw [hlog' C hC]
    linarith
  have hA : (G * C * G.transpose).PosSemidef := by
    rw [← lossZero_star G]
    exact hC.posSemidef.mul_mul_conjTranspose_same G
  have hd : (G * C * G.transpose).det ≠ 0 := by
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hG hC.det_pos.ne') hG
  obtain ⟨hn, he⟩ := lossZero_strict hA hd
  have hv : 0 ≤ sqNorm (G.mulVec v) :=
    Finset.sum_nonneg fun i _ => sq_nonneg _
  have hf : f = ((G * C * G.transpose).trace - (k : ℝ) -
      Real.log (G * C * G.transpose).det) + sqNorm (G.mulVec v) := by
    dsimp only [f]
    rw [lossZero_trace_aug, hlog]
    ring
  constructor
  · rw [hf]
    exact add_nonneg hn hv
  · intro hz
    rw [hf] at hz
    have hv0 : sqNorm (G.mulVec v) = 0 := by linarith
    have hI : G * C * G.transpose = 1 := he (by linarith)
    constructor
    · have h := congrArg (fun w : Vec k => B.mulVec w) (lossZero_sqNorm_eq hv0)
      simpa only [Matrix.mulVec_mulVec, hB, Matrix.one_mulVec, Matrix.mulVec_zero] using h
    · have undo (M : Mat k) :
          B * (G * M * G.transpose) * B.transpose = M := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hB, Matrix.one_mul,
          Matrix.mul_assoc, ← Matrix.transpose_mul, hB, Matrix.transpose_one,
          Matrix.mul_one]
      calc
        C = B * (G * C * G.transpose) * B.transpose := (undo C).symm
        _ = B * (G * S * G.transpose) * B.transpose := by rw [hI, hGS]
        _ = S := undo S

private theorem lossZero_sum {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {n : ℕ} (f : Fin n → X → ℝ) (a : Fin n → ℝ)
    (h : ∀ i, Integrable (f i) μ ∧ a i = ∫ x, f i x ∂μ) :
    Integrable (fun x => ∑ i, f i x) μ ∧
      (∑ i, a i) = ∫ x, ∑ i, f i x ∂μ := by
  constructor
  · exact integrable_finsetSum _ fun i _ => (h i).1
  · rw [integral_finsetSum _ fun i _ => (h i).1]
    exact Finset.sum_congr rfl fun i _ => (h i).2

private theorem lossZero_trace_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (G S : Mat k) (D : X → Mat k)
    (h : ∀ i j, Integrable (fun x => D x i j) μ ∧ S i j = ∫ x, D x i j ∂μ) :
    Integrable (fun x => (G * D x * G.transpose).trace) μ ∧
      (G * S * G.transpose).trace = ∫ x, (G * D x * G.transpose).trace ∂μ := by
  have hleft (i j : Fin k) :
      Integrable (fun x => (G * D x) i j) μ ∧
        (G * S) i j = ∫ x, (G * D x) i j ∂μ := by
    simp only [Matrix.mul_apply]
    apply lossZero_sum (fun l x => G i l * D x l j) (fun l => G i l * S l j)
    intro l
    refine ⟨(h l j).1.const_mul _, ?_⟩
    rw [integral_const_mul, (h l j).2]
  have hright (i j : Fin k) :
      Integrable (fun x => (G * D x * G.transpose) i j) μ ∧
        (G * S * G.transpose) i j = ∫ x, (G * D x * G.transpose) i j ∂μ := by
    change Integrable (fun x => ∑ l, (G * D x) i l * G.transpose l j) μ ∧
      (∑ l, (G * S) i l * G.transpose l j) =
        ∫ x, ∑ l, (G * D x) i l * G.transpose l j ∂μ
    apply lossZero_sum (fun l x => (G * D x) i l * G.transpose l j)
      (fun l => (G * S) i l * G.transpose l j)
    intro l
    refine ⟨(hleft i l).1.mul_const _, ?_⟩
    rw [integral_mul_const, (hleft i l).2]
  exact lossZero_sum (fun i x => (G * D x * G.transpose) i i)
    (fun i => (G * S * G.transpose) i i) (fun i => hright i i)

private theorem lossZero_rigid {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {S : Mat k} (C : X → Mat k) (v : X → Vec k)
    (hS : S.PosDef) (hC : ∀ᵐ x ∂μ, (C x).PosDef)
    (hl : Integrable (fun x => Real.log (C x).det) μ)
    (hD : ∀ i j, Integrable (fun x => lossZero_aug (C x) (v x) i j) μ ∧
      S i j = ∫ x, lossZero_aug (C x) (v x) i j ∂μ)
    (he : Real.log S.det = ∫ x, Real.log (C x).det ∂μ) :
    ∀ᵐ x ∂μ, v x = 0 ∧ C x = S := by
  obtain ⟨G, B, hG, hGS, hB⟩ := lossZero_whiten hS
  let D := fun x => lossZero_aug (C x) (v x)
  let t := fun x => (G * D x * G.transpose).trace
  let f := fun x => t x - (k : ℝ) - (Real.log (C x).det - Real.log S.det)
  obtain ⟨ht, hte⟩ := lossZero_trace_integral G S D hD
  have ht' : Integrable t μ := ht
  have htval : (∫ x, t x ∂μ) = (k : ℝ) := by
    change (∫ x, (G * D x * G.transpose).trace ∂μ) = _
    rw [← hte, hGS]
    simp
  have hi : Integrable f μ :=
    (ht'.sub (integrable_const _)).sub (hl.sub (integrable_const _))
  have hpoint : ∀ᵐ x ∂μ, 0 ≤ f x ∧ (f x = 0 → v x = 0 ∧ C x = S) := by
    filter_upwards [hC] with x hx
    exact lossZero_point (v x) hS hx hG hGS hB
  have hz : (∫ x, f x ∂μ) = 0 := by
    dsimp only [f]
    have ha : Integrable (fun x => t x - (k : ℝ)) μ :=
      ht'.sub (integrable_const _)
    have hb : Integrable (fun x => Real.log (C x).det - Real.log S.det) μ :=
      hl.sub (integrable_const _)
    rw [integral_sub ha hb,
      integral_sub ht' (integrable_const (k : ℝ)),
      integral_sub hl (integrable_const (Real.log S.det)),
      htval, ← he]
    simp
  have hae : f =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (hpoint.mono fun _ hx => hx.1) hi).mp hz
  filter_upwards [hae, hpoint] with x hx hp'
  exact hp'.2 hx

private theorem lossZero_odd (hp : EvenLogConcaveDensity p)
    (r : Vec d × Vec k → ℝ) (hr : ∀ z, r (-z) = -r z) :
    (∫ z, r z * p z) = 0 := by
  let e := LogConcaveEntropy278.split d k
  have hneg (x : Vec (d + k)) : e (-x) = -e x := by
    apply Prod.ext
    · funext i
      exact (LogConcaveEntropy278.split_coord (-x) (.inl i)).trans
        (congrArg (fun a : ℝ => -a)
          (LogConcaveEntropy278.split_coord x (.inl i)).symm)
    · funext i
      exact (LogConcaveEntropy278.split_coord (-x) (.inr i)).trans
        (congrArg (fun a : ℝ => -a)
          (LogConcaveEntropy278.split_coord x (.inr i)).symm)
  let A : Vec (d + k) ≃ₗ[ℝ] Vec (d + k) :=
    { toFun := fun x => -x
      invFun := fun x => -x
      left_inv := fun x => neg_neg x
      right_inv := fun x => neg_neg x
      map_add' := fun x y => by
        change -(x + y) = -x + -y
        abel
      map_smul' := fun a x => by
        change -(a • x) = a • (-x)
        rw [smul_neg] }
  let F : Vec (d + k) → ℝ := fun x => r (e x) * p (e x)
  let c := |(A : Vec (d + k) →ₗ[ℝ] Vec (d + k)).det|⁻¹
  have hc : 0 ≤ c := inv_nonneg.mpr (abs_nonneg _)
  have hfun : LogConcaveEntropy278.Affine.transform A 0 F =
      fun x => -(F x) * c := by
    funext x
    unfold LogConcaveEntropy278.Affine.transform
    rw [sub_zero, div_eq_mul_inv]
    change (r (e (-x)) * p (e (-x))) * c = -(r (e x) * p (e x)) * c
    rw [hneg, hr, hp.even, neg_mul]
  have h := LogConcaveEntropy278.Affine.integral_transform A 0 F
  rw [hfun, integral_mul_const, integral_neg] at h
  have hz : (∫ x, F x) * (c + 1) = 0 := by
    rw [mul_add, mul_one]
    rw [neg_mul] at h
    linarith
  have hz' : (∫ x, F x) = 0 :=
    (mul_eq_zero.mp hz).resolve_right (by linarith)
  exact (LogConcaveEntropy278.integral_split
    (fun z : Vec d × Vec k => r z * p z)).symm.trans hz'

private theorem lossZero_slice {q : Vec k → ℝ}
    (hq : Integrable q) (hn : ∀ y, 0 ≤ q y)
    (i j : Fin k) (a b : ℝ)
    (hi : Integrable (fun y => y i * q y))
    (hj : Integrable (fun y => y j * q y))
    (hr : Integrable (fun y => (y i - a) * (y j - b) * q y)) :
    let m := ∫ y, q y
    let g := fun y => q y / m
    (∫ y, (y i - a) * (y j - b) * q y) =
      (cov g i j + (mean g i - a) * (mean g j - b)) * m := by
  intro m g
  by_cases hm : m = 0
  · have hz : q =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hn) hq).mp hm
    rw [hm, mul_zero]
    calc
      _ = ∫ _ : Vec k, (0 : ℝ) := by
        apply integral_congr_ae
        filter_upwards [hz] with y hy
        change q y = 0 at hy
        rw [hy, mul_zero]
      _ = 0 := by simp
  have hscale (u : Vec k → ℝ) :
      (∫ y, u y * g y) * m = ∫ y, u y * q y := by
    simp only [g, div_eq_mul_inv, ← mul_assoc, integral_mul_const]
    rw [mul_assoc, inv_mul_cancel₀ hm, mul_one]
  have hmi : mean g i * m = ∫ y, y i * q y := hscale (fun y => y i)
  have hmj : mean g j * m = ∫ y, y j * q y := hscale (fun y => y j)
  have hc : cov g i j * m =
      ∫ y, (y i - mean g i) * (y j - mean g j) * q y :=
    hscale (fun y => (y i - mean g i) * (y j - mean g j))
  have hfun :
      (fun y => (y i - mean g i) * (y j - mean g j) * q y) =
      (fun y => (y i - a) * (y j - b) * q y +
        (b - mean g j) * (y i * q y) +
        (a - mean g i) * (y j * q y) +
        (mean g i * mean g j - a * b) * q y) := by
    funext y
    ring
  have h1 := hi.const_mul (b - mean g j)
  have h2 := hj.const_mul (a - mean g i)
  have h3 := hq.const_mul (mean g i * mean g j - a * b)
  have h12 : Integrable (fun y => (y i - a) * (y j - b) * q y +
      (b - mean g j) * (y i * q y)) :=
    hr.add h1
  have h123 : Integrable (fun y => (y i - a) * (y j - b) * q y +
      (b - mean g j) * (y i * q y) +
      (a - mean g i) * (y j * q y)) :=
    h12.add h2
  rw [add_mul, hc, hfun, integral_add h123 h3,
    integral_add h12 h2, integral_add hr h1,
    integral_const_mul, integral_const_mul, integral_const_mul,
    ← hmi, ← hmj]
  dsimp only [m]
  ring

private theorem lossZero_mul (L : Matrix (Fin k) (Fin d) ℝ)
    (u : Vec d × Vec k → ℝ)
    (hu : ∀ a, Integrable (fun z => jointCoord z a * u z * p z)
      (volume.prod volume)) (i : Fin k) :
    Integrable (fun z => (z.2 i - L.mulVec z.1 i) * u z * p z)
      (volume.prod volume) := by
  have hfirst : Integrable (fun z => z.2 i * u z * p z)
      (volume.prod volume) := hu (.inr i)
  have hsum : Integrable (fun z => ∑ b, L i b * (z.1 b * u z * p z))
      (volume.prod volume) := by
    apply integrable_finsetSum
    intro b _
    exact (hu (.inl b)).const_mul (L i b)
  have he :
      (fun z => (z.2 i - L.mulVec z.1 i) * u z * p z) =
      (fun z => z.2 i * u z * p z - ∑ b, L i b * (z.1 b * u z * p z)) := by
    funext z
    simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_mul, mul_assoc]
  rw [he]
  exact hfirst.sub hsum

private theorem lossZero_residual_integrable (hp : EvenLogConcaveDensity p)
    (hP : LogConcaveEntropy278.Law (volume.prod volume) p)
    (hm : LogConcaveEntropy278.JointMoments p)
    (L : Matrix (Fin k) (Fin d) ℝ) (i j : Fin k) :
    Integrable (fun z => (z.2 i - L.mulVec z.1 i) * (z.2 j - L.mulVec z.1 j) * p z)
      (volume.prod volume) := by
  have hzero : LogConcaveEntropy278.jointMean p = 0 := by
    funext a
    apply lossZero_odd hp (fun z => Sum.elim z.1 z.2 a)
    intro z
    cases a <;> rfl
  have hpair (a b : Fin d ⊕ Fin k) :
      Integrable (fun z => jointCoord z a * jointCoord z b * p z)
        (volume.prod volume) := by
    have hh := hm.centered hP a b
    rw [hzero] at hh
    simpa only [sub_zero, jointCoord] using hh
  apply lossZero_mul L (fun z => z.2 j - L.mulVec z.1 j)
  intro a
  have h := lossZero_mul (p := p) L (fun z => jointCoord z a)
    (fun b => hpair b a) j
  apply h.congr
  filter_upwards [] with z
  ring

private theorem lossZero_sections {F : Vec d × Vec k → ℝ}
    (h : Integrable F (volume.prod volume)) :
    ∀ᵐ x, Integrable (fun y => F (x, y)) := by
  exact ((integrable_prod_iff h.aestronglyMeasurable).mp h).1

private theorem lossZero_decomp (hp : EvenLogConcaveDensity p)
    (hP : LogConcaveEntropy278.Law (volume.prod volume) p)
    (hm : LogConcaveEntropy278.JointMoments p)
    (hbase : LogConcaveEntropy278.Law volume (marginal p)) :
    ∀ i j, Integrable (fun x =>
      lossZero_aug (cov (fiber p x)) (lossZero_error p x) i j) (baseLaw p) ∧
      residualCov p i j = ∫ x,
        lossZero_aug (cov (fiber p x)) (lossZero_error p x) i j ∂baseLaw p := by
  intro i j
  let L := regression p
  let r := fun z : Vec d × Vec k => z.2 - L.mulVec z.1
  let F := fun z => r z i * r z j * p z
  let D := fun x => lossZero_aug (cov (fiber p x)) (lossZero_error p x) i j
  have hr : Integrable F (volume.prod volume) :=
    lossZero_residual_integrable hp hP hm L i j
  have hy (a : Fin k) : ∀ᵐ x, Integrable (fun y => y a * p (x, y)) :=
    lossZero_sections (hm.integrable_coord hP (.inr a))
  have he : (fun x => ∫ y, F (x, y)) =ᵐ[volume]
      (fun x => D x * marginal p x) := by
    filter_upwards [lossZero_sections hP.integrable, hy i, hy j,
      lossZero_sections hr] with x hq hi hj hF
    exact lossZero_slice (q := fun y => p (x, y)) hq
      (fun y => hp.nonneg (x, y)) i j (L.mulVec x i) (L.mulVec x j) hi hj hF
  constructor
  · change Integrable D (LogConcaveEntropy278.densityMeasure volume (marginal p))
    apply (hbase.integrable_iff (g := D)).2
    exact hr.integral_prod_left.congr he
  · have hmean (a : Fin k) : (∫ z, r z a * p z) = 0 := by
      apply lossZero_odd hp (fun z => r z a)
      intro z
      simp [r, Matrix.mulVec_neg] <;> ring
    change (∫ z, (r z i - ∫ w, r w i * p w) *
      (r z j - ∫ w, r w j * p w) * p z) = ∫ x, D x ∂baseLaw p
    rw [hmean i, hmean j]
    simp only [sub_zero]
    calc
      _ = ∫ x, ∫ y, F (x, y) := integral_prod F hr
      _ = ∫ x, D x * marginal p x := integral_congr_ae he
      _ = ∫ x, D x ∂baseLaw p := (hbase.integral D).symm

private theorem lossZero_reverse (hd : 1 ≤ d) (hk : 1 ≤ k)
    (hp : EvenLogConcaveDensity p) (hb : CubeBase p) (hf : nearness p ≠ ⊤)
    [IsProbabilityMeasure (baseLaw p)]
    (hC : ∀ᵐ x ∂baseLaw p, (cov (fiber p x)).PosDef)
    (h : LinearMean p ∧ ConstantCov p) : loss p = 0 := by
  obtain ⟨⟨L, hL⟩, ⟨S, hcov⟩⟩ := h
  obtain ⟨x, hx, hx'⟩ := (hC.and hcov).exists
  have hS : S.PosDef := hx' ▸ hx
  obtain ⟨G, B, hG, hGS, _⟩ := lossZero_whiten hS
  let T := G * LinearMap.toMatrix' L
  have hpred : ∀ᵐ x ∂baseLaw p, G.mulVec (mean (fiber p x)) = T.mulVec x := by
    filter_upwards [hL] with y hy
    rw [hy]
    dsimp only [T]
    rw [← Matrix.mulVec_mulVec]
    simp
  have hsq : (fun y => sqNorm (G.mulVec (mean (fiber p y)) - T.mulVec y)) =ᵐ[baseLaw p]
      (fun _ => (0 : ℝ)) := by
    filter_upwards [hpred] with y hy
    simp [hy, sqNorm]
  have hi : Integrable
      (fun y => sqNorm (G.mulVec (mean (fiber p y)) - T.mulVec y)) (baseLaw p) :=
    (integrable_const (0 : ℝ)).congr hsq.symm
  refine le_antisymm ((loss_le_cost hd hk hp hb hf G hG T hi).trans ?_)
    (loss_nonneg hd hk hp hb hf)
  refine le_of_eq (Eq.trans (b := ∫ _ : Vec d, (0 : ℝ) ∂baseLaw p) ?_ (by simp))
  apply integral_congr_ae
  filter_upwards [hcov, hpred] with y hy hy'
  simp [hy, hGS, hy', sqNorm]

/-- The equality cases of the lower bound, by strict concavity of the log determinant. -/
theorem loss_eq_zero_iff (hd : 1 ≤ d) (hk : 1 ≤ k) (hp : EvenLogConcaveDensity p)
    (hb : CubeBase p) (hf : nearness p ≠ ⊤) :
    loss p = 0 ↔ LinearMean p ∧ ConstantCov p := by
  obtain ⟨hpLog, hmLog, hm, _, _, hS, hC, hl, _, _, _⟩ :=
    finite_integrals hd hk hp hb hf
  have hpi : Integrable p (volume.prod volume) := by
    by_contra h
    have hmass : (∫ z, p z ∂volume.prod volume) = 1 := hp.mass
    rw [integral_undef h] at hmass
    exact zero_ne_one hmass
  have hP : LogConcaveEntropy278.Law (volume.prod volume) p :=
    ⟨hp.nonneg, hpi, hp.mass, hpLog⟩
  have hbase : LogConcaveEntropy278.Law volume (marginal p) := by
    refine ⟨?_, hpi.integral_prod_left, ?_, hmLog⟩
    · intro x
      exact integral_nonneg fun y => hp.nonneg (x, y)
    · exact (integral_prod p hpi).symm.trans hp.mass
  letI : IsProbabilityMeasure (baseLaw p) := hbase.prob
  constructor
  · intro hz
    rw [loss_eq hd hk hp hb hf] at hz
    have hD := lossZero_decomp hp hP hm hbase
    have ha := lossZero_rigid (μ := baseLaw p) (S := residualCov p)
      (fun x => cov (fiber p x)) (lossZero_error p) hS hC hl hD (sub_eq_zero.mp hz)
    constructor
    · refine ⟨Matrix.toLin' (regression p), ?_⟩
      filter_upwards [ha] with x hx
      have he : mean (fiber p x) - (regression p).mulVec x = 0 := hx.1
      simpa only [Matrix.toLin'_apply] using sub_eq_zero.mp he
    · exact ⟨residualCov p, ha.mono fun _ hx => hx.2⟩
  · exact lossZero_reverse hd hk hp hb hf hC

end CubeMarginal
