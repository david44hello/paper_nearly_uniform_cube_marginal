-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Core.MatrixLogFirst

@[expose] public section
noncomputable section
open Matrix

namespace CubeMarginal

variable {k : ℕ}

open scoped MatrixOrder

private lemma matrixLogSecond_quad_eq (A : Mat k) (v : Vec k) :
    quad A v = star v ⬝ᵥ (A *ᵥ v) := by
  simp only [quad, Matrix.mulVec, dotProduct, Pi.star_apply, star_trivial,
    Finset.mul_sum, mul_assoc]

private lemma matrixLogSecond_quad_smul (r : ℝ) (A : Mat k) (v : Vec k) :
    quad (r • A) v = r * quad A v := by
  rw [matrixLogSecond_quad_eq, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, matrixLogSecond_quad_eq]

private lemma matrixLogSecond_order_iff {A B : Mat k}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    A ≤ B ↔ ∀ v, quad A v ≤ quad B v := by
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec,
    and_iff_right (hB.sub hA)]
  simp only [matrixLogSecond_quad_eq, Matrix.sub_mulVec, dotProduct_sub, sub_nonneg]

private lemma matrixLogSecond_smul_le {A O : Mat k} (hA : A.PosDef)
    (hO : O.PosDef) {c : ℝ} (h : ∀ v, c * quad O v ≤ quad A v) :
    c • O ≤ A := by
  refine (matrixLogSecond_order_iff
    (hO.isHermitian.smul (IsSelfAdjoint.all c)) hA.isHermitian).mpr ?_
  intro v
  rw [matrixLogSecond_quad_smul]
  exact h v

private lemma matrixLogSecond_scalar_order {A : Mat k} (hA : A.IsHermitian) (r : ℝ) :
    A ≤ algebraMap ℝ (Mat k) r ↔ ∀ v, quad A v ≤ r * sqNorm v := by
  have h1 (v : Vec k) : quad (1 : Mat k) v = sqNorm v := by
    rw [matrixLogSecond_quad_eq, Matrix.one_mulVec]
    simp only [dotProduct, Pi.star_apply, star_trivial, sqNorm, sq]
  rw [Algebra.algebraMap_eq_smul_one, matrixLogSecond_order_iff hA
    (Matrix.isHermitian_one.smul (IsSelfAdjoint.all r))]
  simp only [matrixLogSecond_quad_smul, h1]

private lemma matrixLogSecond_log_cont {A : Mat k} (hA : A.PosDef) :
    ContinuousOn Real.log (spectrum ℝ A) :=
  Real.continuousOn_log.mono fun _ hx => (hA.isStrictlyPositive.spectrum_pos hx).ne'

private lemma matrixLogSecond_trace_cfc {A : Mat k} (hA : A.IsHermitian)
    (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, f (hA.eigenvalues i) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
    Matrix.trace_diagonal]
  <;> rfl

private lemma matrixLogSecond_frob_eigen {A : Mat k} (hA : A.IsHermitian) :
    frobSq A = ∑ i, hA.eigenvalues i ^ 2 := by
  have he : frobSq A = (A ^ 2).trace := by
    simp only [frobSq, pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : A j i = A i j := by
      simpa only [star_trivial] using hA.apply i j
    rw [hij]
  rw [he, ← cfc_pow_id (R := ℝ) A 2 hA.isSelfAdjoint,
    matrixLogSecond_trace_cfc hA]

private lemma matrixLogSecond_frob_le_trace_sq {A : Mat k} (hA : A.PosSemidef) :
    frobSq A ≤ A.trace ^ 2 := by
  rw [matrixLogSecond_frob_eigen hA.isHermitian,
    hA.isHermitian.trace_eq_sum_eigenvalues]
  change (∑ i, hA.isHermitian.eigenvalues i ^ 2) ≤
    (∑ i, hA.isHermitian.eigenvalues i) ^ 2
  exact Finset.sum_sq_le_sq_sum_of_nonneg
    (f := hA.isHermitian.eigenvalues) fun i _ => hA.eigenvalues_nonneg i

private lemma matrixLogSecond_trace_log {A : Mat k} (hA : A.PosDef) :
    (matLog A).trace = Real.log A.det := by
  rw [matLog, matrixLogSecond_trace_cfc hA.isHermitian,
    hA.isHermitian.det_eq_prod_eigenvalues]
  change (∑ i, Real.log (hA.isHermitian.eigenvalues i)) =
    Real.log (∏ i, hA.isHermitian.eigenvalues i)
  rw [Real.log_prod (fun i _ => (hA.eigenvalues_pos i).ne')]

-- The trace of the product of two positive semidefinite matrices is nonnegative.
private lemma matrixLogSecond_trace_mul_nonneg {P Q : Mat k}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace := by
  let S := CFC.sqrt P
  have hS : S.PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P)
  have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hP.nonneg
  have h := (hQ.conjTranspose_mul_mul_same S).trace_nonneg
  rw [Matrix.trace_mul_cycle, hS.isHermitian.eq, hSS] at h
  exact h

private lemma matrixLogSecond_trace_mono {P Q D : Mat k} (hle : P ≤ Q)
    (hD : D.PosSemidef) :
    (P * D).trace ≤ (Q * D).trace := by
  have h := matrixLogSecond_trace_mul_nonneg (Matrix.le_iff.mp hle) hD
  rwa [Matrix.sub_mul, Matrix.trace_sub, sub_nonneg] at h

-- An algebraic proof of antitonicity of the inverse in the real matrix order.
private lemma matrixLogSecond_inv_antitone {P Q : Mat k} (hP : P.PosDef)
    (hQ : Q.PosDef) (hle : P ≤ Q) :
    Q⁻¹ ≤ P⁻¹ := by
  have hp : IsUnit P.det := P.isUnit_iff_isUnit_det.mp hP.isUnit
  have hq : IsUnit Q.det := Q.isUnit_iff_isUnit_det.mp hQ.isUnit
  have h1 := (Matrix.le_iff.mp hle).conjTranspose_mul_mul_same Q⁻¹
  rw [hQ.inv.isHermitian.eq] at h1
  have h2 := hP.posSemidef.conjTranspose_mul_mul_same (Q⁻¹ - P⁻¹)
  rw [(hQ.inv.isHermitian.sub hP.inv.isHermitian).eq] at h2
  have he : P⁻¹ - Q⁻¹ =
      Q⁻¹ * (Q - P) * Q⁻¹ + (Q⁻¹ - P⁻¹) * P * (Q⁻¹ - P⁻¹) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, P.nonsing_inv_mul hp,
      Q.nonsing_inv_mul hq, Matrix.one_mul,
      P.mul_nonsing_inv_cancel_right Q⁻¹ hp]
    abel
  rw [Matrix.le_iff, he]
  exact h1.add h2

private lemma matrixLogSecond_inv_bound {P O : Mat k} (hP : P.PosDef)
    (hO : O.PosDef) {c : ℝ} (hc : 0 < c) (hle : c • O ≤ P) :
    P⁻¹ ≤ c⁻¹ • O⁻¹ := by
  have h := matrixLogSecond_inv_antitone (hO.smul hc) hP hle
  have ho : IsUnit O.det := O.isUnit_iff_isUnit_det.mp hO.isUnit
  have he : (c • O)⁻¹ = c⁻¹ • O⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, Matrix.mul_smul, O.nonsing_inv_mul ho,
      smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
  rwa [he] at h

private lemma matrixLogSecond_energy {P O : Mat k} (hP : P.PosDef)
    (hO : O.PosDef) {c b : ℝ} (hc : 0 < c) (hle : c • O ≤ P)
    (hb : (O⁻¹ * (P - O) * O⁻¹ * (P - O)).trace ≤ b) :
    (P⁻¹ * (P - O) * O⁻¹ * (P - O)).trace ≤ c⁻¹ * b := by
  have hinv := matrixLogSecond_inv_bound hP hO hc hle
  have hd := hO.inv.posSemidef.conjTranspose_mul_mul_same (P - O)
  rw [(hP.isHermitian.sub hO.isHermitian).eq] at hd
  have ht := matrixLogSecond_trace_mono hinv hd
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hc.le))
  simpa only [Matrix.mul_assoc] using ht

private lemma matrixLogSecond_logdet_one {A : Mat k} (hA : A.PosDef) :
    Real.log A.det ≤ A.trace - k := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues,
    hA.isHermitian.trace_eq_sum_eigenvalues]
  change Real.log (∏ i, hA.isHermitian.eigenvalues i) ≤
    (∑ i, hA.isHermitian.eigenvalues i) - k
  rw [Real.log_prod (fun i _ => (hA.eigenvalues_pos i).ne')]
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      Real.log_le_sub_one_of_pos (hA.eigenvalues_pos i)

private lemma matrixLogSecond_inv_factor {O : Mat k} (hO : O.PosDef) :
    ∃ S : Mat k, IsUnit S ∧ S * Sᴴ = O⁻¹ := by
  let S := CFC.sqrt O⁻¹
  have hS : S.PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hSS : S * S = O⁻¹ :=
    CFC.sqrt_mul_sqrt_self _ hO.inv.posSemidef.nonneg
  have hu := hO.inv.isUnit
  rw [← hSS] at hu
  exact ⟨S, ((Commute.refl S).isUnit_mul_iff.mp hu).1,
    by rw [hS.isHermitian.eq, hSS]⟩

-- The supporting affine bound for the log determinant at O.
private lemma matrixLogSecond_tangent {O A : Mat k} (hO : O.PosDef)
    (hA : A.PosDef) :
    (matLog A).trace - (matLog O).trace ≤ (O⁻¹ * (A - O)).trace := by
  obtain ⟨S, hu, hS⟩ := matrixLogSecond_inv_factor hO
  have h := matrixLogSecond_logdet_one
    (hA.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hu))
  rw [Matrix.det_mul_comm (Sᴴ * A) S, ← Matrix.mul_assoc, hS, Matrix.det_mul,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv, mul_comm _ A.det, ← div_eq_mul_inv,
    Real.log_div hA.det_pos.ne' hO.det_pos.ne', Matrix.trace_mul_cycle, hS] at h
  have ho : IsUnit O.det := O.isUnit_iff_isUnit_det.mp hO.isUnit
  rw [matrixLogSecond_trace_log hA, matrixLogSecond_trace_log hO,
    Matrix.mul_sub, O.nonsing_inv_mul ho, Matrix.trace_sub, Matrix.trace_one,
    Fintype.card_fin]
  exact h

private lemma matrixLogSecond_lower {A O : Mat k} (hA : A.PosDef)
    (hO : O.PosDef) {c β : ℝ} (hc : 0 < c) (hle : c • O ≤ A)
    (hb : (O⁻¹ * (A - O) * O⁻¹ * (A - O)).trace ≤ β) :
    (O⁻¹ * (A - O)).trace - c⁻¹ * β ≤
      (matLog A).trace - (matLog O).trace := by
  have ha : IsUnit A.det := A.isUnit_iff_isUnit_det.mp hA.isUnit
  have ho : IsUnit O.det := O.isUnit_iff_isUnit_det.mp hO.isUnit
  have he : A⁻¹ * (A - O) * O⁻¹ = O⁻¹ - A⁻¹ := by
    rw [Matrix.mul_sub, A.nonsing_inv_mul ha, Matrix.sub_mul, Matrix.one_mul,
      O.mul_nonsing_inv_cancel_right A⁻¹ ho]
  have ht := matrixLogSecond_tangent hA hO
  rw [← neg_sub A O, Matrix.mul_neg, Matrix.trace_neg] at ht
  have hb' := matrixLogSecond_energy hA hO hc hle hb
  rw [he, Matrix.sub_mul, Matrix.trace_sub] at hb'
  linarith only [ht, hb']

-- Transfer concavity through a continuous real star algebra homomorphism.
set_option maxHeartbeats 800000 in
private lemma matrixLogSecond_jensen_map {E : Type*} [CStarAlgebra E]
    [PartialOrder E] [StarOrderedRing E] (φ : Mat k →⋆ₐ[ℝ] E)
    (hφ : Continuous φ) {A B M : Mat k} (hA : A.PosDef) (hB : B.PosDef)
    (hM : M.PosDef) (hm : M = (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) :
    0 ≤ φ (matLog M -
      ((1 / 2 : ℝ) • matLog A + (1 / 2 : ℝ) • matLog B)) := by
  have hp {X : Mat k} (hX : X.PosDef) : IsStrictlyPositive (φ X) :=
    (hX.isUnit.map φ).isStrictlyPositive (map_nonneg φ hX.posSemidef.nonneg)
  have hl {X : Mat k} (hX : X.PosDef) :
      φ (matLog X) = CFC.log (φ X) := by
    exact φ.map_cfc Real.log X (matrixLogSecond_log_cont hX) hφ
      hX.isHermitian.isSelfAdjoint (hp hX).isSelfAdjoint
  rw [map_sub φ, map_add φ, map_smul φ, map_smul φ,
    hl hM, hl hA, hl hB, sub_nonneg, hm, map_add φ, map_smul φ, map_smul φ]
  have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  exact (CFC.concaveOn_log (A := E)).2
    (hp hA) (hp hB) hhalf hhalf (by norm_num)

open scoped ComplexOrder in
private lemma matrixLogSecond_real_psd {P : Mat k}
    (hp : (P.map (fun x : ℝ => (x : ℂ))).PosSemidef) :
    P.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext ?_) ?_
  · intro i j
    apply Complex.ofReal_injective
    simpa only [Matrix.map_apply, Complex.star_def, Complex.conj_ofReal,
      star_trivial] using hp.isHermitian.apply i j
  · intro v
    apply Complex.zero_le_real.mp
    simpa only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
      Matrix.map_apply, Complex.star_def, Complex.conj_ofReal,
      Complex.ofReal_sum, Complex.ofReal_mul] using
      hp.dotProduct_mulVec_nonneg (fun i => (v i : ℂ))

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
open scoped ComplexOrder Matrix.Norms.L2Operator in
private lemma matrixLogSecond_gap_pos {A B M : Mat k} (hA : A.PosDef)
    (hB : B.PosDef) (hM : M.PosDef)
    (hm : M = (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) :
    (matLog M - ((1 / 2 : ℝ) • matLog A +
      (1 / 2 : ℝ) • matLog B)).PosSemidef := by
  let φ : Mat k →⋆ₐ[ℝ] Matrix (Fin k) (Fin k) ℂ :=
    { toAlgHom := Complex.ofRealAm.mapMatrix
      map_star' := by
        intro X
        apply Matrix.ext
        intro i j
        change ((star (X j i) : ℝ) : ℂ) = star (X j i : ℂ)
        rw [star_trivial, Complex.star_def, Complex.conj_ofReal] }
  have hφ : Continuous φ := by
    change Continuous (fun P : Mat k => P.map (fun x : ℝ => (x : ℂ)))
    exact continuous_id.matrix_map Complex.continuous_ofReal
  apply matrixLogSecond_real_psd
  apply Matrix.nonneg_iff_posSemidef.mp
  exact matrixLogSecond_jensen_map φ hφ hA hB hM hm

-- The two first-order terms cancel in the trace of the concavity gap.
private lemma matrixLogSecond_gap_trace {A B O M : Mat k} {t : ℝ}
    (hO : O.PosDef) (hM : M.PosDef)
    (hm : M = (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B)
    (ha : (O⁻¹ * (A - O)).trace - t ≤
      (matLog A).trace - (matLog O).trace)
    (hb : (O⁻¹ * (B - O)).trace - t ≤
      (matLog B).trace - (matLog O).trace) :
    (matLog M - ((1 / 2 : ℝ) • matLog A +
      (1 / 2 : ℝ) • matLog B)).trace ≤ t := by
  have ht := matrixLogSecond_tangent hO hM
  rw [hm] at ht ⊢
  simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.mul_smul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    at ht ha hb ⊢
  linarith only [ht, ha, hb]

private lemma matrixLogSecond_mean_bound {A B O M : Mat k} {c α : ℝ}
    (hO : O.PosDef) (hM : M.PosDef)
    (hm : M = (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B)
    (hc : 0 < c) (hle : c • O ≤ M)
    (ha : (O⁻¹ * (A + B - (2 : ℝ) • O) * O⁻¹ *
      (A + B - (2 : ℝ) • O)).trace ≤ α ^ 2) :
    frobSq (matLog M - matLog O) ≤ c⁻¹ * (α ^ 2 / 4) := by
  refine (frobSq_log_sub_le hM hO).trans
    (matrixLogSecond_energy hM hO hc hle ?_)
  have hd : M - O = (1 / 2 : ℝ) • (A + B - (2 : ℝ) • O) := by
    rw [hm]
    apply Matrix.ext
    intro i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hd]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  linarith only [ha]

private lemma matrixLogSecond_pair_bound (A B M O : Mat k) :
    frobSq (A + B - (2 : ℝ) • O) ≤
      8 * (frobSq (M - O) +
        frobSq (M - ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B))) := by
  simp only [frobSq, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  nlinarith only [sq_nonneg (2 * M i j - O i j - (A i j + B i j) / 2)]

private lemma matrixLogSecond_scalar_bound {d α β : ℝ} (hd : 1 ≤ d)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) :
    8 * (d * (α ^ 2 / 4) + (d * β) ^ 2) ≤
      (4 * d ^ 4 * (α + β)) ^ 2 := by
  have hd0 : 0 ≤ d := zero_le_one.trans hd
  have hd2 : d ≤ d ^ 2 := le_self_pow₀ hd (by norm_num)
  have hd4 : d ≤ d ^ 4 := le_self_pow₀ hd (by norm_num)
  have h1 := mul_le_mul_of_nonneg_right hd2 (sq_nonneg α)
  have h2 : 0 ≤ d ^ 2 * α * β :=
    mul_nonneg (mul_nonneg (sq_nonneg d) hα) hβ
  calc
    _ ≤ (4 * d * (α + β)) ^ 2 := by
      nlinarith only [h1, h2, sq_nonneg (d * α), sq_nonneg (d * β)]
    _ ≤ _ := by
      apply pow_le_pow_left₀ (by positivity)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hd4 (by norm_num)) (add_nonneg hα hβ)

/-- The second difference of the logarithm at three matrices. -/
theorem frobSq_log_second_le : ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (A B O : Mat k) (c α β : ℝ),
    A.PosDef → B.PosDef → O.PosDef → 0 < c → c ≤ 1 → 0 ≤ α → 0 ≤ β →
    (∀ v, c * quad O v ≤ quad A v ∧ quad A v ≤ c⁻¹ * quad O v) →
    (∀ v, c * quad O v ≤ quad B v ∧ quad B v ≤ c⁻¹ * quad O v) →
    (O⁻¹ * (A + B - (2 : ℝ) • O) * O⁻¹ * (A + B - (2 : ℝ) • O)).trace ≤ α ^ 2 →
    (O⁻¹ * (A - O) * O⁻¹ * (A - O)).trace ≤ β →
    (O⁻¹ * (B - O) * O⁻¹ * (B - O)).trace ≤ β →
    frobSq (matLog A + matLog B - (2 : ℝ) • matLog O) ≤ (C * c⁻¹ ^ 4 * (α + β)) ^ 2 := by
  refine ⟨4, by norm_num, ?_⟩
  intro k A B O c α β hA hB hO hc hc1 hα hβ hAO hBO hαm hβa hβb
  let M : Mat k := (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B
  have hhalf : 0 < (1 / 2 : ℝ) := by norm_num
  have hM : M.PosDef := (hA.smul hhalf).add (hB.smul hhalf)
  have hca : c • O ≤ A :=
    matrixLogSecond_smul_le hA hO fun v => (hAO v).1
  have hcb : c • O ≤ B :=
    matrixLogSecond_smul_le hB hO fun v => (hBO v).1
  have hcm : c • O ≤ M := by
    calc
      c • O = (1 / 2 : ℝ) • (c • O) + (1 / 2 : ℝ) • (c • O) := by
        rw [← add_smul, add_halves, one_smul]
      _ ≤ M := add_le_add (smul_le_smul_of_nonneg_left hca hhalf.le)
        (smul_le_smul_of_nonneg_left hcb hhalf.le)
  have hmean := matrixLogSecond_mean_bound (A := A) (B := B)
    hO hM rfl hc hcm hαm
  have hgap := matrixLogSecond_gap_pos hA hB hM rfl
  have htrace := matrixLogSecond_gap_trace (A := A) (B := B) hO hM rfl
    (matrixLogSecond_lower hA hO hc hca hβa)
    (matrixLogSecond_lower hB hO hc hcb hβb)
  have hgapSq := (matrixLogSecond_frob_le_trace_sq hgap).trans
    (pow_le_pow_left₀ hgap.trace_nonneg htrace 2)
  refine (matrixLogSecond_pair_bound (matLog A) (matLog B)
    (matLog M) (matLog O)).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add hmean hgapSq)
    (by norm_num : (0 : ℝ) ≤ 8)) ?_
  exact matrixLogSecond_scalar_bound ((one_le_inv₀ hc).mpr hc1) hα hβ

private lemma matrixLogSecond_le_of_frob {P : Mat k} (hP : P.IsHermitian)
    {h : ℝ} (hh : 0 ≤ h) (hp : frobSq P ≤ h ^ 2) :
    P ≤ algebraMap ℝ (Mat k) h := by
  refine (le_algebraMap_iff_spectrum_le (r := h) hP.isSelfAdjoint).mpr ?_
  rw [hP.spectrum_real_eq_range_eigenvalues]
  rintro x ⟨i, rfl⟩
  rw [matrixLogSecond_frob_eigen hP] at hp
  apply le_of_sq_le_sq _ hh
  exact (Finset.single_le_sum (f := fun j => hP.eigenvalues j ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans hp

private lemma matrixLogSecond_log_upper {A : Mat k} (hA : A.PosDef)
    {R : ℝ} (hR : A ≤ algebraMap ℝ (Mat k) R) :
    matLog A ≤ algebraMap ℝ (Mat k) (Real.log R) := by
  have hs := (le_algebraMap_iff_spectrum_le
    (r := R) hA.isHermitian.isSelfAdjoint).mp hR
  exact (cfc_le_algebraMap_iff Real.log (Real.log R) A
    (matrixLogSecond_log_cont hA) hA.isHermitian.isSelfAdjoint).mpr
    fun x hx => Real.log_le_log (hA.isStrictlyPositive.spectrum_pos hx) (hs x hx)

private lemma matrixLogSecond_log_shift {A B : Mat k}
    (hA : A.PosDef) (hB : B.PosDef) {R h : ℝ}
    (hh : 0 ≤ h) (hR : A ≤ algebraMap ℝ (Mat k) R)
    (hl : frobSq (matLog A - matLog B) ≤ h ^ 2) :
    matLog B ≤ algebraMap ℝ (Mat k) (h + Real.log R) := by
  have hdiff : matLog B - matLog A ≤ algebraMap ℝ (Mat k) h := by
    refine matrixLogSecond_le_of_frob
      ((matLog_neg_symm hB).sub (matLog_neg_symm hA)) hh ?_
    rw [← neg_sub (matLog A) (matLog B)]
    simpa only [frobSq, Matrix.neg_apply, neg_sq] using hl
  have hlog := matrixLogSecond_log_upper hA hR
  rw [map_add]
  exact (sub_le_iff_le_add.mp hdiff).trans (add_le_add le_rfl hlog)

private lemma matrixLogSecond_exp_bound {A B : Mat k}
    (hA : A.PosDef) (hB : B.PosDef) {R h : ℝ}
    (hR : A ≤ algebraMap ℝ (Mat k) R)
    (hl : matLog B ≤ algebraMap ℝ (Mat k) (h + Real.log R)) :
    B ≤ algebraMap ℝ (Mat k) (Real.exp h * R) := by
  have hsA := (le_algebraMap_iff_spectrum_le
    (r := R) hA.isHermitian.isSelfAdjoint).mp hR
  have hsB := (cfc_le_algebraMap_iff Real.log (h + Real.log R) B
    (matrixLogSecond_log_cont hB) hB.isHermitian.isSelfAdjoint).mp hl
  refine (le_algebraMap_iff_spectrum_le (r := Real.exp h * R)
    hB.isHermitian.isSelfAdjoint).mpr ?_
  rw [hB.isHermitian.spectrum_real_eq_range_eigenvalues]
  rintro x ⟨i, rfl⟩
  have hRpos : 0 < R := (hA.eigenvalues_pos i).trans_le
    (hsA _ (hA.isHermitian.eigenvalues_mem_spectrum_real i))
  have hi := Real.exp_le_exp.mpr
    (hsB _ (hB.isHermitian.eigenvalues_mem_spectrum_real i))
  rw [Real.exp_log (hB.eigenvalues_pos i), Real.exp_add, Real.exp_log hRpos] at hi
  exact hi

/-- A bound for the largest eigenvalue passes to a matrix with a nearby logarithm. -/
theorem quad_le_of_log_close {A B : Mat k} (hA : A.PosDef) (hB : B.PosDef) {R h : ℝ}
    (hh : 0 ≤ h) (hR : ∀ v, quad A v ≤ R * sqNorm v)
    (hl : frobSq (matLog A - matLog B) ≤ h ^ 2) :
    ∀ v, quad B v ≤ Real.exp h * R * sqNorm v := by
  have hA' := (matrixLogSecond_scalar_order hA.isHermitian R).mpr hR
  have hB' := matrixLogSecond_log_shift hA hB hh hA' hl
  exact (matrixLogSecond_scalar_order hB.isHermitian (Real.exp h * R)).mp
    (matrixLogSecond_exp_bound hA hB hA' hB')

end CubeMarginal
