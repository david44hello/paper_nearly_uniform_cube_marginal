-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.MatrixLogFirst
public import CubeMarginal.Core.MatrixLogContinuous
public import CubeMarginal.Core.MatrixLogSecond

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CubeMarginal

section

open Matrix Filter
open scoped Topology

variable {d k : ℕ}

private def normalize_diag (U : Mat k) (a : Vec k) : Mat k :=
  U * diagonal a * U.transpose

private lemma normalize_spectral {A : Mat k} (hA : A.PosDef) :
    ∃ (U : Mat k) (a : Vec k),
      U.transpose * U = 1 ∧ U * U.transpose = 1 ∧
      (∀ i, 0 < a i) ∧
      A = normalize_diag U a ∧
      matLog A = normalize_diag U (fun i => Real.log (a i)) := by
  let h := hA.isHermitian
  refine ⟨h.eigenvectorUnitary.val, h.eigenvalues, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.eigenvectorUnitary.property.1
  · exact h.eigenvectorUnitary.property.2
  · exact fun i => hA.eigenvalues_pos i
  · exact h.spectral_theorem
  · unfold matLog
    first
    | exact h.cfc_eq Real.log
    | exact (h.cfc_eq Real.log).symm
    | rw [h.cfc_eq] <;> rfl

private lemma normalize_congr {A G : Mat k} (hA : A.PosDef) (hG : G.det ≠ 0) :
    (G * A * G.transpose).PosDef := by
  have hu : IsUnit G.transpose.det := by
    rw [Matrix.det_transpose]
    exact isUnit_iff_ne_zero.mpr hG
  have hi : Function.Injective G.transpose.mulVec := by
    apply Matrix.mulVec_injective_iff_isUnit.mpr
    rw [Matrix.isUnit_iff_isUnit_det]
    exact hu
  have he : G.transpose.conjTranspose = G := by
    ext i j
    simp
  have hh : (G.transpose.conjTranspose * A * G.transpose).PosDef := by
    first
    | exact hA.conjTranspose_mul_mul_same hi
    | exact hA.conjTranspose_mul_mul_same G.transpose hi
  rw [he] at hh
  exact hh

private lemma normalize_diag_one {U : Mat k} (hU : U * U.transpose = 1) :
    normalize_diag U (fun _ => 1) = 1 := by
  unfold normalize_diag
  rw [show diagonal (fun _ : Fin k => (1 : ℝ)) = 1 by
    ext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]]
  rw [mul_one, hU]

private lemma normalize_diag_mul {U : Mat k} (hU : U.transpose * U = 1)
    (a b : Vec k) :
    normalize_diag U a * normalize_diag U b =
      normalize_diag U (fun i => a i * b i) := by
  unfold normalize_diag
  calc
    _ = U * (diagonal a * (U.transpose * U) * diagonal b) * U.transpose := by
      simp only [mul_assoc]
    _ = _ := by
      rw [hU, mul_one, Matrix.diagonal_mul_diagonal]

private lemma normalize_diag_transpose (U : Mat k) (a : Vec k) :
    (normalize_diag U a).transpose = normalize_diag U a := by
  simp [normalize_diag, Matrix.transpose_mul, mul_assoc]

private lemma normalize_diag_trace {U : Mat k} (hU : U.transpose * U = 1)
    (a : Vec k) :
    (normalize_diag U a).trace = ∑ i, a i := by
  unfold normalize_diag
  rw [Matrix.trace_mul_comm, ← mul_assoc, hU, one_mul]
  simp [Matrix.trace]

private lemma normalize_diag_inv {A U : Mat k} {a : Vec k}
    (hA : A.PosDef) (hU : U.transpose * U = 1) (hU' : U * U.transpose = 1)
    (ha : ∀ i, 0 < a i) (he : A = normalize_diag U a) :
    A⁻¹ = normalize_diag U (fun i => (a i)⁻¹) := by
  have hm : A * normalize_diag U (fun i => (a i)⁻¹) = 1 := by
    rw [he, normalize_diag_mul hU]
    have h : (fun i => a i * (a i)⁻¹) = (fun _ : Fin k => (1 : ℝ)) := by
      funext i
      exact mul_inv_cancel₀ (ha i).ne'
    rw [h, normalize_diag_one hU']
  calc
    A⁻¹ = A⁻¹ * (A * normalize_diag U (fun i => (a i)⁻¹)) := by
      rw [hm, mul_one]
    _ = _ := by
      rw [← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'),
        one_mul]

private lemma normalize_frob_trace (A : Mat k) :
    frobSq A = (A * A.transpose).trace := by
  simp [frobSq, Matrix.trace, Matrix.mul_apply, pow_two]

private lemma normalize_frob_nonneg (A : Mat k) : 0 ≤ frobSq A := by
  unfold frobSq
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma normalize_frob_diag {U : Mat k} (hU : U.transpose * U = 1)
    (a : Vec k) :
    frobSq (normalize_diag U a) = ∑ i, a i ^ 2 := by
  rw [normalize_frob_trace, normalize_diag_transpose, normalize_diag_mul hU,
    normalize_diag_trace hU]
  simp only [pow_two]

private lemma normalize_log_bound {A U : Mat k} {a : Vec k}
    (hU : U.transpose * U = 1)
    (hL : matLog A = normalize_diag U (fun i => Real.log (a i))) (i : Fin k) :
    |Real.log (a i)| ≤ 1 + frobSq (matLog A) := by
  rw [hL, normalize_frob_diag hU]
  have hi : Real.log (a i) ^ 2 ≤ ∑ j, Real.log (a j) ^ 2 :=
    Finset.single_le_sum (f := fun j => Real.log (a j) ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [abs_le]
  constructor
  · nlinarith [sq_nonneg (Real.log (a i) + 1)]
  · nlinarith [sq_nonneg (Real.log (a i) - 1)]

private lemma normalize_log_commute {A : Mat k} (hA : A.PosDef) :
    A * matLog A = matLog A * A := by
  obtain ⟨U, a, hU, _, _, he, hL⟩ := normalize_spectral hA
  rw [hL, he, normalize_diag_mul hU, normalize_diag_mul hU]
  congr 1
  funext i
  exact mul_comm _ _

private lemma normalize_log_transpose {A : Mat k} (hA : A.PosDef) :
    (matLog A).transpose = matLog A := by
  obtain ⟨U, a, _, _, _, _, hL⟩ := normalize_spectral hA
  rw [hL, normalize_diag_transpose]

private lemma normalize_mixed_trace (U V : Mat k) (a b : Vec k) :
    (normalize_diag U a * normalize_diag V b).trace =
      ∑ i, ∑ j, a i * b j * ((U.transpose * V) i j) ^ 2 := by
  let W := U.transpose * V
  have hw : W.transpose = V.transpose * U := by
    simp [W, Matrix.transpose_mul]
  have he :
      (normalize_diag U a * normalize_diag V b).trace =
        (diagonal a * W * diagonal b * W.transpose).trace := by
    rw [hw]
    unfold normalize_diag W
    calc
      _ = (U * (diagonal a * (U.transpose * V) * diagonal b * V.transpose)).trace := by
        simp only [mul_assoc]
      _ = _ := by
        rw [Matrix.trace_mul_comm]
        simp only [mul_assoc]
  rw [he]
  change (∑ i, (diagonal a * W * diagonal b * W.transpose) i i) =
    ∑ i, ∑ j, a i * b j * (W i j) ^ 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply]
  ring

private lemma normalize_exp_error (z : ℝ) :
    z ^ 2 ≤ 4 * (Real.exp z + Real.exp (-z) - 2) := by
  have aux (t : ℝ) (ht : 0 ≤ t) :
      t ^ 2 ≤ 4 * (Real.exp t + Real.exp (-t) - 2) := by
    have h₁ := Real.add_one_le_exp (t / 2)
    have h₂ := Real.add_one_le_exp (-t)
    have h₃ := mul_self_le_mul_self (by linarith : 0 ≤ t / 2 + 1) h₁
    have he : Real.exp t = Real.exp (t / 2) * Real.exp (t / 2) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [he]
    nlinarith
  rcases le_total 0 z with h | h
  · exact aux z h
  · have hh := aux (-z) (neg_nonneg.mpr h)
    rw [neg_neg] at hh
    nlinarith

private lemma normalize_scalar {x y C : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hC : 0 ≤ C) (hb : |Real.log x| ≤ C) :
    Real.log y ^ 2 ≤ Real.log x ^ 2 +
      2 * (Real.log x * x⁻¹ * y - Real.log x) +
      (4 + 2 * C) * (x⁻¹ * y + x * y⁻¹ - 2) := by
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hy hx)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hy.ne' hx.ne', div_eq_mul_inv, mul_comm y] at h₁
  rw [Real.log_div hx.ne' hy.ne', div_eq_mul_inv] at h₂
  have h₃ := normalize_exp_error (Real.log y - Real.log x)
  rw [neg_sub, Real.exp_sub, Real.exp_sub, Real.exp_log hx, Real.exp_log hy,
    div_eq_mul_inv, div_eq_mul_inv, mul_comm y] at h₃
  have h₄ : 0 ≤ C + Real.log x := by
    linarith [(abs_le.mp hb).1]
  have h₅ : 0 ≤ x⁻¹ * y - 1 - (Real.log y - Real.log x) := by
    linarith
  have h₆ : 0 ≤ x * y⁻¹ - 1 - (Real.log x - Real.log y) := by
    linarith
  nlinarith only [h₃, mul_nonneg h₄ h₅, mul_nonneg hC h₆]

private lemma normalize_pair_bound (U V : Mat k) (a b : Vec k)
    (hU : U * U.transpose = 1) (hV : V * V.transpose = 1)
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i, |Real.log (a i)| ≤ C) :
    (normalize_diag V (fun j => Real.log (b j) ^ 2)).trace ≤
      (normalize_diag U (fun i => Real.log (a i) ^ 2)).trace +
      2 * ((normalize_diag U (fun i => Real.log (a i) * (a i)⁻¹) *
        normalize_diag V b).trace -
        (normalize_diag U (fun i => Real.log (a i))).trace) +
      (4 + 2 * C) *
        ((normalize_diag U (fun i => (a i)⁻¹) * normalize_diag V b).trace +
         (normalize_diag U a * normalize_diag V (fun j => (b j)⁻¹)).trace -
         2 * (1 : Mat k).trace) := by
  let e : Vec k := fun _ => 1
  have hUe : normalize_diag U e = 1 := normalize_diag_one hU
  have hVe : normalize_diag V e = 1 := normalize_diag_one hV
  have h :
      (normalize_diag U e * normalize_diag V (fun j => Real.log (b j) ^ 2)).trace ≤
        (normalize_diag U (fun i => Real.log (a i) ^ 2) * normalize_diag V e).trace +
        2 * ((normalize_diag U (fun i => Real.log (a i) * (a i)⁻¹) *
          normalize_diag V b).trace -
          (normalize_diag U (fun i => Real.log (a i)) * normalize_diag V e).trace) +
        (4 + 2 * C) *
          ((normalize_diag U (fun i => (a i)⁻¹) * normalize_diag V b).trace +
           (normalize_diag U a * normalize_diag V (fun j => (b j)⁻¹)).trace -
           2 * (normalize_diag U e * normalize_diag V e).trace) := by
    simp only [normalize_mixed_trace, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    have hh := mul_le_mul_of_nonneg_right
      (normalize_scalar (ha i) (hb j) hC (hc i))
      (sq_nonneg ((U.transpose * V) i j))
    dsimp [e]
    linarith only [hh]
  simpa only [hUe, hVe, one_mul, mul_one] using h

private lemma normalize_upper {A B : Mat k} (hA : A.PosDef) (hB : B.PosDef) :
    frobSq (matLog B) ≤ frobSq (matLog A) +
      2 * (matLog A * A⁻¹ * (B - A)).trace +
      (4 + 2 * (1 + frobSq (matLog A))) *
        (A⁻¹ * (B - A) * B⁻¹ * (B - A)).trace := by
  have hAi := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have hBi := Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
  have hBi' := Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB.det_pos.ne')
  have h₁ :
      (matLog A * A⁻¹ * (B - A)).trace =
        (matLog A * A⁻¹ * B).trace - (matLog A).trace := by
    rw [mul_sub, mul_assoc (matLog A) A⁻¹ A, hAi, mul_one, Matrix.trace_sub]
  have h₂ :
      (A⁻¹ * (B - A) * B⁻¹ * (B - A)).trace =
      (A⁻¹ * B).trace + (A * B⁻¹).trace - 2 * (1 : Mat k).trace := by
    have he : A⁻¹ * (B - A) * B⁻¹ = A⁻¹ - B⁻¹ := by
      rw [mul_sub, hAi, sub_mul, mul_assoc, hBi', mul_one, one_mul]
    rw [he, sub_mul, mul_sub, mul_sub, hAi, hBi, Matrix.trace_sub,
      Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_mul_comm B⁻¹ A]
    ring
  obtain ⟨U, a, hU, hU', ha, heA, hLA⟩ := normalize_spectral hA
  obtain ⟨V, b, hV, hV', hb, heB, hLB⟩ := normalize_spectral hB
  have hIA := normalize_diag_inv hA hU hU' ha heA
  have hIB := normalize_diag_inv hB hV hV' hb heB
  have hp := normalize_pair_bound U V a b hU' hV' ha hb
    (show 0 ≤ 1 + frobSq (matLog A) by
      linarith [normalize_frob_nonneg (matLog A)])
    (normalize_log_bound hU hLA)
  rw [normalize_diag_trace hU, normalize_diag_trace hV] at hp
  rw [h₁, h₂, hIA, hIB, hLA, hLB, normalize_frob_diag hU,
    normalize_frob_diag hV, normalize_diag_mul hU, heA, heB]
  rw [hLA, normalize_frob_diag hU] at hp
  exact hp

private def normalize_O (k : ℕ) : Set (Mat k) :=
  {U | U * U.transpose = 1}

private lemma normalize_O_compact (k : ℕ) : IsCompact (normalize_O k) := by
  let L : Fin k → Fin k → ℝ := fun _ _ => -1
  let R : Fin k → Fin k → ℝ := fun _ _ => 1
  let f : (Fin k → Fin k → ℝ) → Mat k := fun a => Matrix.of a
  have hf : Continuous f := by
    unfold f
    fun_prop
  have hclosed : IsClosed (normalize_O k) := by
    unfold normalize_O
    apply isClosed_eq
    · fun_prop
    · exact continuous_const
  refine ((isCompact_Icc : IsCompact (Icc L R)).image hf).of_isClosed_subset
    hclosed ?_
  intro U hU
  change U * U.transpose = 1 at hU
  have hb (i j : Fin k) : |U i j| ≤ 1 := by
    have hi := congrArg (fun A : Mat k => A i i) hU
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hi
    have hj : U i j * U i j ≤ ∑ l, U i l * U i l :=
      Finset.single_le_sum (f := fun l => U i l * U i l)
        (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
    rw [abs_le]
    constructor <;> nlinarith
  refine ⟨fun i j => U i j, ?_, rfl⟩
  exact ⟨fun i j => (abs_le.mp (hb i j)).1, fun i j => (abs_le.mp (hb i j)).2⟩

private def normalize_factor (U : Mat k) (r : Vec k) : Mat k :=
  U * diagonal (fun i => Real.exp (r i / 2))

private def normalize_factors (k : ℕ) (R : ℝ) : Set (Mat k) :=
  (fun p : Mat k × Vec k => normalize_factor p.1 p.2) ''
    (normalize_O k ×ˢ Icc (fun _ => -(1 + R)) (fun _ => 1 + R))

private lemma normalize_factors_compact (k : ℕ) (R : ℝ) :
    IsCompact (normalize_factors k R) := by
  unfold normalize_factors
  apply IsCompact.image ((normalize_O_compact k).prod isCompact_Icc)
  unfold normalize_factor
  fun_prop

private lemma normalize_factor_mul (U : Mat k) (r s : Vec k) :
    normalize_factor U r * (normalize_factor U s).transpose =
      normalize_diag U (fun i => Real.exp (r i / 2 + s i / 2)) := by
  have hd (a : Vec k) : (diagonal a).transpose = diagonal a := by
    simp
  unfold normalize_factor normalize_diag
  rw [Matrix.transpose_mul, hd]
  simp only [← mul_assoc]
  rw [mul_assoc U, Matrix.diagonal_mul_diagonal]
  simp only [Real.exp_add]

private lemma normalize_factor_cancel {U : Mat k} (hU : U * U.transpose = 1)
    (r : Vec k) :
    normalize_factor U r * (normalize_factor U (-r)).transpose = 1 := by
  rw [normalize_factor_mul]
  have h : (fun i => Real.exp (r i / 2 + (-r) i / 2)) =
      (fun _ : Fin k => (1 : ℝ)) := by
    funext i
    simp only [Pi.neg_apply]
    rw [show r i / 2 + -r i / 2 = 0 by ring, Real.exp_zero]
  rw [h, normalize_diag_one hU]

private lemma normalize_det_of_right_inverse {A B : Mat k} (h : A * B = 1) :
    A.det ≠ 0 := by
  have hh := congrArg Matrix.det h
  rw [Matrix.det_mul, Matrix.det_one] at hh
  intro he
  rw [he, zero_mul] at hh
  exact zero_ne_one hh

private lemma normalize_factor_det {R : ℝ} {P : Mat k}
    (hP : P ∈ normalize_factors k R) : P.det ≠ 0 := by
  obtain ⟨⟨U, r⟩, h, rfl⟩ := hP
  exact normalize_det_of_right_inverse (normalize_factor_cancel h.1 r)

private lemma normalize_factorization {A : Mat k} (hA : A.PosDef)
    {R : ℝ} (hR : frobSq (matLog A) ≤ R) :
    ∃ P Q : Mat k, P ∈ normalize_factors k R ∧ Q ∈ normalize_factors k R ∧
      P * P.transpose = A ∧ P * Q.transpose = 1 ∧ Q.transpose * P = 1 := by
  obtain ⟨U, a, hU, hU', ha, he, hL⟩ := normalize_spectral hA
  let r : Vec k := fun i => Real.log (a i)
  have hr (i : Fin k) : |r i| ≤ 1 + R :=
    (normalize_log_bound hU hL i).trans (by linarith)
  have hp : normalize_factor U r ∈ normalize_factors k R := by
    refine ⟨(U, r), ⟨hU', ?_⟩, rfl⟩
    exact ⟨fun i => (abs_le.mp (hr i)).1, fun i => (abs_le.mp (hr i)).2⟩
  have hq : normalize_factor U (-r) ∈ normalize_factors k R := by
    refine ⟨(U, -r), ⟨hU', ?_⟩, rfl⟩
    constructor
    · intro i
      change -(1 + R) ≤ -r i
      exact neg_le_neg (abs_le.mp (hr i)).2
    · intro i
      change -r i ≤ 1 + R
      linarith [(abs_le.mp (hr i)).1]
  have hc := normalize_factor_cancel hU' r
  refine ⟨_, _, hp, hq, ?_, hc, mul_eq_one_comm.mp hc⟩
  rw [normalize_factor_mul, he]
  congr 1
  funext i
  rw [show r i / 2 + r i / 2 = r i by ring]
  exact Real.exp_log (ha i)

private def normalize_K (k : ℕ) (R : ℝ) : Set (Mat k) :=
  (fun p : Mat k × Mat k × Mat k => p.1 * p.2.1 * p.2.2.transpose) ''
    (normalize_factors k R ×ˢ (normalize_O k ×ˢ normalize_factors k R))

private lemma normalize_K_compact (k : ℕ) (R : ℝ) :
    IsCompact (normalize_K k R) := by
  unfold normalize_K
  apply IsCompact.image ((normalize_factors_compact k R).prod
    ((normalize_O_compact k).prod (normalize_factors_compact k R)))
  fun_prop

private lemma normalize_K_det {R : ℝ} {G : Mat k} (hG : G ∈ normalize_K k R) :
    G.det ≠ 0 := by
  obtain ⟨⟨P, U, Q⟩, h, rfl⟩ := hG
  have hp : P.det ≠ 0 := normalize_factor_det h.1
  have hu : U.det ≠ 0 := normalize_det_of_right_inverse h.2.1
  have hq : Q.det ≠ 0 := normalize_factor_det h.2.2
  change (P * U * Q.transpose).det ≠ 0
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (mul_ne_zero hp hu) hq

private lemma normalize_mem_K {A G : Mat k} (hA : A.PosDef) (hG : G.det ≠ 0)
    {R : ℝ} (hR : frobSq (matLog A) ≤ R)
    (hR' : frobSq (matLog (G * A * G.transpose)) ≤ R) :
    G ∈ normalize_K k R := by
  obtain ⟨P, Q, hp, hq, he, hc, hc'⟩ := normalize_factorization hA hR
  obtain ⟨M, N, hm, hn, he', hd, hd'⟩ :=
    normalize_factorization (normalize_congr hA hG) hR'
  let U := N.transpose * G * P
  have hu : U * U.transpose = 1 := by
    calc
      _ = N.transpose * (G * (P * P.transpose) * G.transpose) * N := by
        simp only [U, Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc]
      _ = N.transpose * (M * M.transpose) * N := by rw [he, he']
      _ = (N.transpose * M) * (N.transpose * M).transpose := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, mul_assoc]
      _ = 1 := by simp [hd']
  refine ⟨(M, U, Q), ⟨hm, hu, hq⟩, ?_⟩
  change M * (N.transpose * G * P) * Q.transpose = G
  calc
    _ = (M * N.transpose) * G * (P * Q.transpose) := by simp only [mul_assoc]
    _ = G := by rw [hd, hc, one_mul, mul_one]

private lemma normalize_cube_compact (d : ℕ) : IsCompact (cube d) := by
  have he : cube d = Icc (fun _ => (-1 : ℝ)) (fun _ => (1 : ℝ)) := by
    ext x
    simp [cube, Set.mem_Icc, Pi.le_def, abs_le, forall_and]
  rw [he]
  exact isCompact_Icc

private abbrev normalize_vol (d : ℕ) : Measure (Vec d) :=
  volume.restrict (cube d)

private lemma normalize_vol_finite (d : ℕ) : IsFiniteMeasure (normalize_vol d) := by
  constructor
  unfold normalize_vol
  rw [Measure.restrict_apply_univ]
  exact (normalize_cube_compact d).measure_lt_top

private lemma normalize_ae_cube (d : ℕ) :
    ∀ᵐ x ∂normalize_vol d, x ∈ cube d :=
  ae_restrict_mem (normalize_cube_compact d).measurableSet

private lemma normalize_integrable {f : Vec d → ℝ} (hf : ContinuousOn f (cube d)) :
    Integrable f (normalize_vol d) :=
  hf.integrableOn_compact (normalize_cube_compact d)

private lemma normalize_frob_cont (k : ℕ) : Continuous (fun A : Mat k => frobSq A) := by
  unfold frobSq
  fun_prop

private lemma normalize_trace_cont (k : ℕ) :
    Continuous (fun A : Mat k => A.trace) := by
  simp only [Matrix.trace, Matrix.diag_apply]
  fun_prop

private lemma normalize_inv_cont {X : Type*} [TopologicalSpace X]
    {s : Set X} {A : X → Mat k} (hc : ContinuousOn A s)
    (hp : ∀ x ∈ s, (A x).PosDef) :
    ContinuousOn (fun x => (A x)⁻¹) s := by
  intro x hx
  have hn : (A x).det ≠ 0 := (hp x hx).det_pos.ne'
  have hr : ContinuousAt (Ring.inverse : ℝ → ℝ) (A x).det := by
    have he : (Ring.inverse : ℝ → ℝ) = fun r => r⁻¹ := by
      funext r
      exact Ring.inverse_eq_inv r
    rw [he]
    exact continuousAt_inv₀ hn
  have hi : ContinuousAt (fun M : Mat k => M⁻¹) (A x) := by
    apply continuousAt_matrix_inv
    exact hr
  exact hi.comp_continuousWithinAt (hc x hx)

private lemma normalize_log_cont {X : Type*} [TopologicalSpace X]
    {s : Set X} {A : X → Mat k} (hc : ContinuousOn A s)
    (hp : ∀ x ∈ s, (A x).PosDef) :
    ContinuousOn (fun x => matLog (A x)) s :=
  matLog_continuousOn.comp hc hp

private def normalize_cost (S : Vec d → Mat k) (G : Mat k) (x : Vec d) : ℝ :=
  frobSq (matLog (G * S x * G.transpose))

private def normalize_energy (S : Vec d → Mat k) (G : Mat k) : ℝ :=
  ∫ x, normalize_cost S G x ∂normalize_vol d

private lemma normalize_cost_cont {S : Vec d → Mat k}
    (hc : ContinuousOn S (cube d)) (hp : ∀ x ∈ cube d, (S x).PosDef)
    {G : Mat k} (hG : G.det ≠ 0) :
    ContinuousOn (normalize_cost S G) (cube d) := by
  apply (normalize_frob_cont k).comp_continuousOn
  apply normalize_log_cont
  · fun_prop
  · exact fun x hx => normalize_congr (hp x hx) hG

private lemma normalize_cost_joint {S : Vec d → Mat k}
    (hc : ContinuousOn S (cube d)) (hp : ∀ x ∈ cube d, (S x).PosDef)
    {K : Set (Mat k)} (hK : ∀ G ∈ K, G.det ≠ 0) :
    ContinuousOn (fun p : Mat k × Vec d => normalize_cost S p.1 p.2)
      (K ×ˢ cube d) := by
  have hs : ContinuousOn (fun p : Mat k × Vec d => S p.2) (K ×ˢ cube d) :=
    hc.comp continuous_snd.continuousOn (fun _ h => h.2)
  apply (normalize_frob_cont k).comp_continuousOn
  apply normalize_log_cont
  · have ht : Continuous (fun p : Mat k × Vec d => p.1.transpose) := by
      fun_prop
    exact (continuous_fst.continuousOn.mul hs).mul ht.continuousOn
  · exact fun p h => normalize_congr (hp p.2 h.2) (hK p.1 h.1)

private lemma normalize_slice {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {s : Set X} {t : Set Y} {f : X → Y → ℝ}
    (hf : ContinuousOn (fun p : X × Y => f p.1 p.2) (s ×ˢ t))
    {y : Y} (hy : y ∈ t) :
    ContinuousOn (fun x => f x y) s := by
  have hpair : Continuous (fun x : X => (x, y)) := by
    fun_prop
  have hmap : MapsTo (fun x : X => (x, y)) s (s ×ˢ t) :=
    fun _ hx => ⟨hx, hy⟩
  exact hf.comp hpair.continuousOn hmap

set_option maxHeartbeats 800000 in
private lemma normalize_energy_cont {S : Vec d → Mat k}
    (hc : ContinuousOn S (cube d)) (hp : ∀ x ∈ cube d, (S x).PosDef)
    {K : Set (Mat k)} (hcomp : IsCompact K) (hK : ∀ G ∈ K, G.det ≠ 0) :
    ContinuousOn (normalize_energy S) K := by
  letI := normalize_vol_finite d
  letI : FirstCountableTopology (Mat k) :=
    inferInstanceAs (FirstCountableTopology (Fin k → Fin k → ℝ))
  have hj := normalize_cost_joint hc hp hK
  obtain ⟨C, hC⟩ :=
    ((hcomp.prod (normalize_cube_compact d)).image_of_continuousOn hj.norm).bddAbove
  unfold normalize_energy
  apply continuousOn_of_dominated (F := normalize_cost S)
    (μ := normalize_vol d) (s := K) (bound := fun _ => C)
  · intro G hG
    exact (normalize_integrable (normalize_cost_cont hc hp (hK G hG))).aestronglyMeasurable
  · intro G hG
    filter_upwards [normalize_ae_cube d] with x hx
    exact hC ⟨(G, x), ⟨hG, hx⟩, rfl⟩
  · exact integrable_const C
  · filter_upwards [normalize_ae_cube d] with x hx
    exact normalize_slice (f := normalize_cost S) (s := K) (t := cube d) hj hx

private lemma normalize_minimum {S : Vec d → Mat k}
    (hc : ContinuousOn S (cube d)) (hp : ∀ x ∈ cube d, (S x).PosDef)
    (hμ : normalize_vol d ≠ 0) :
    ∃ G : Mat k, G.det ≠ 0 ∧
      ∀ T : Mat k, T.det ≠ 0 → normalize_energy S G ≤ normalize_energy S T := by
  letI := normalize_vol_finite d
  let μ := normalize_vol d
  have hm₀ : μ univ ≠ 0 := by
    intro h
    apply hμ
    ext s hs
    have hs' : μ s ≤ μ univ := measure_mono (subset_univ s)
    rw [h] at hs'
    exact le_antisymm hs' bot_le
  have hm : 0 < μ.real univ :=
    ENNReal.toReal_pos hm₀ (measure_ne_top μ univ)
  have hS : ContinuousOn (fun x => frobSq (matLog (S x))) (cube d) :=
    (normalize_frob_cont k).comp_continuousOn (normalize_log_cont hc hp)
  obtain ⟨C, hC⟩ := ((normalize_cube_compact d).image_of_continuousOn hS).bddAbove
  let r := normalize_energy S 1 / μ.real univ + 1
  let R := max C r
  have hr : normalize_energy S 1 < μ.real univ * r := by
    unfold r
    rw [mul_add, mul_div_cancel₀ _ hm.ne', mul_one]
    linarith
  have hmem (T : Mat k) (hT : T.det ≠ 0)
      (he : normalize_energy S T ≤ normalize_energy S 1) :
      T ∈ normalize_K k R := by
    have hex : ∃ x ∈ cube d, normalize_cost S T x ≤ r := by
      by_contra! hn
      have hl : (∫ _ : Vec d, r ∂μ) ≤ normalize_energy S T := by
        apply integral_mono_ae (integrable_const r)
          (normalize_integrable (normalize_cost_cont hc hp hT))
        filter_upwards [normalize_ae_cube d] with x hx
        exact (hn x hx).le
      rw [integral_const, smul_eq_mul] at hl
      linarith
    obtain ⟨x, hx, hxr⟩ := hex
    apply normalize_mem_K (hp x hx) hT
    · exact (hC ⟨x, hx, rfl⟩).trans (le_max_left _ _)
    · exact hxr.trans (le_max_right _ _)
  have h1 : (1 : Mat k).det ≠ 0 := by simp
  have hne : (normalize_K k R).Nonempty := ⟨1, hmem 1 h1 le_rfl⟩
  have hcomp := normalize_K_compact k R
  obtain ⟨G, hG, hmin⟩ := hcomp.exists_isMinOn hne
    (normalize_energy_cont hc hp hcomp (fun _ h => normalize_K_det h))
  refine ⟨G, normalize_K_det hG, ?_⟩
  intro T hT
  rcases le_total (normalize_energy S T) (normalize_energy S 1) with h | h
  · exact hmin (hmem T hT h)
  · exact (hmin (hmem 1 h1 le_rfl)).trans h

private def normalize_Z (H : Mat k) (t : ℝ) : Mat k :=
  1 + t • H

private def normalize_D (H A : Mat k) (t : ℝ) : Mat k :=
  H * A + A * H.transpose + t • (H * A * H.transpose)

private def normalize_rem (H A B : Mat k) (t : ℝ) : ℝ :=
  2 * (matLog A * A⁻¹ * (H * A * H.transpose)).trace +
  (4 + 2 * (1 + frobSq (matLog A))) *
    (A⁻¹ * normalize_D H A t * B⁻¹ * normalize_D H A t).trace

private lemma normalize_perturbation (H A : Mat k) (t : ℝ) :
    normalize_Z H t * A * (normalize_Z H t).transpose - A =
      t • normalize_D H A t := by
  unfold normalize_Z normalize_D
  simp only [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
    add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    smul_add, mul_assoc]
  abel

private lemma normalize_linear_trace {A : Mat k} (hA : A.PosDef) (H : Mat k) :
    (matLog A * A⁻¹ * (H * A + A * H.transpose)).trace =
      2 * (matLog A * H).trace := by
  have hAi := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA.det_pos.ne')
  have h₁ : (matLog A * A⁻¹ * (H * A)).trace = (matLog A * H).trace := by
    rw [← mul_assoc, Matrix.trace_mul_comm]
    rw [← mul_assoc, ← mul_assoc, normalize_log_commute hA,
      mul_assoc (matLog A) A A⁻¹,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), mul_one]
  have h₂ : (matLog A * A⁻¹ * (A * H.transpose)).trace =
      (matLog A * H).trace := by
    rw [← mul_assoc, mul_assoc (matLog A) A⁻¹ A, hAi, mul_one]
    calc
      _ = (matLog A * H.transpose).transpose.trace :=
        (Matrix.trace_transpose _).symm
      _ = _ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose,
          normalize_log_transpose hA, Matrix.trace_mul_comm]
  rw [mul_add, Matrix.trace_add, h₁, h₂]
  ring

private lemma normalize_variation {A B : Mat k} (hA : A.PosDef) (hB : B.PosDef)
    (H : Mat k) (t : ℝ)
    (he : B = normalize_Z H t * A * (normalize_Z H t).transpose) :
    frobSq (matLog B) ≤ frobSq (matLog A) +
      t * (4 * (matLog A * H).trace + t * normalize_rem H A B t) := by
  have hd : B - A = t • normalize_D H A t := by
    rw [he, normalize_perturbation]
  have hl :
      (matLog A * A⁻¹ * normalize_D H A t).trace =
        2 * (matLog A * H).trace +
        t * (matLog A * A⁻¹ * (H * A * H.transpose)).trace := by
    unfold normalize_D
    rw [mul_add, Matrix.trace_add, normalize_linear_trace hA,
      mul_smul_comm, Matrix.trace_smul, smul_eq_mul]
  apply (normalize_upper hA hB).trans
  rw [hd]
  simp only [mul_smul_comm, smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, hl]
  unfold normalize_rem
  exact le_of_eq (by ring)

private lemma normalize_rem_cont {X : Type*} [TopologicalSpace X]
    {s : Set X} {A B : X → Mat k} {u : X → ℝ}
    (H : Mat k) (ha : ContinuousOn A s) (hb : ContinuousOn B s)
    (hu : ContinuousOn u s)
    (hpa : ∀ x ∈ s, (A x).PosDef) (hpb : ∀ x ∈ s, (B x).PosDef) :
    ContinuousOn (fun x => normalize_rem H (A x) (B x) (u x)) s := by
  have hl := normalize_log_cont ha hpa
  have hi := normalize_inv_cont ha hpa
  have hj := normalize_inv_cont hb hpb
  have hd : ContinuousOn (fun x => normalize_D H (A x) (u x)) s := by
    unfold normalize_D
    fun_prop
  have ht₁ : ContinuousOn
      (fun x => (matLog (A x) * (A x)⁻¹ * (H * A x * H.transpose)).trace) s := by
    apply (normalize_trace_cont k).comp_continuousOn
    fun_prop
  have ht₂ : ContinuousOn
      (fun x => ((A x)⁻¹ * normalize_D H (A x) (u x) * (B x)⁻¹ *
        normalize_D H (A x) (u x)).trace) s := by
    apply (normalize_trace_cont k).comp_continuousOn
    fun_prop
  have hf := (normalize_frob_cont k).comp_continuousOn hl
  unfold normalize_rem
  fun_prop

private lemma normalize_bound_near {s : Set ℝ} (hs : s ∈ 𝓝 (0 : ℝ))
    {f : ℝ × Vec d → ℝ} (hf : ContinuousOn f (s ×ˢ cube d)) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ cube d, f (t, x) ≤ C := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hs
  let K := Metric.closedBall (0 : ℝ) (δ / 2)
  have hδ' : 0 < δ / 2 := by linarith
  have hk : K ⊆ s :=
    (Metric.closedBall_subset_ball (by linarith : δ / 2 < δ)).trans hsub
  have hc : IsCompact K := isCompact_closedBall _ _
  have hf' : ContinuousOn f (K ×ˢ cube d) :=
    hf.mono (fun _ h => ⟨hk h.1, h.2⟩)
  obtain ⟨C, hC⟩ :=
    ((hc.prod (normalize_cube_compact d)).image_of_continuousOn hf').bddAbove
  refine ⟨C, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ'] with t ht
  intro x hx
  exact hC ⟨(t, x), ⟨ht, hx⟩, rfl⟩

private lemma normalize_first_order {a b : ℝ}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), 0 ≤ t * (4 * a + t * b)) :
    a = 0 := by
  let f : ℝ → ℝ := fun t => t * (4 * a + t * b)
  have hm : IsLocalMin f 0 := by
    change ∀ᶠ t in 𝓝 (0 : ℝ), f 0 ≤ f t
    simpa [f] using h
  have hd : HasDerivAt f (4 * a) 0 := by
    have h₁ := hasDerivAt_id' (0 : ℝ)
    have h₂ := (hasDerivAt_const (0 : ℝ) (4 * a)).add (h₁.mul_const b)
    have h₃ := h₁.mul h₂
    simp at h₃
    apply h₃.congr_of_eventuallyEq
    filter_upwards with t
    simp [f]
  have he := hm.hasDerivAt_eq_zero hd
  linarith

private lemma normalize_integrated_variation {S : Vec d → Mat k}
    (hc : ContinuousOn S (cube d)) (hp : ∀ x ∈ cube d, (S x).PosDef)
    {G : Mat k} (hG : G.det ≠ 0)
    (H : Mat k) (t C : ℝ)
    (ht : (normalize_Z H t * G).det ≠ 0)
    (hC : ∀ x ∈ cube d,
      normalize_rem H (G * S x * G.transpose)
        (normalize_Z H t * G * S x * (normalize_Z H t * G).transpose) t ≤ C) :
    normalize_energy S (normalize_Z H t * G) ≤ normalize_energy S G +
      t * (4 * (∫ x, (matLog (G * S x * G.transpose) * H).trace ∂normalize_vol d) +
        t * ((normalize_vol d).real univ * C)) := by
  letI := normalize_vol_finite d
  let T := normalize_Z H t * G
  let L := fun x => (matLog (G * S x * G.transpose) * H).trace
  have ha : ContinuousOn (fun x => G * S x * G.transpose) (cube d) := by
    fun_prop
  have hl := normalize_log_cont ha (fun x hx => normalize_congr (hp x hx) hG)
  have hcl : ContinuousOn L (cube d) := by
    unfold L
    apply (normalize_trace_cont k).comp_continuousOn
    fun_prop
  have hil := normalize_integrable hcl
  have hi := normalize_integrable (normalize_cost_cont hc hp hG)
  have hit := normalize_integrable (normalize_cost_cont hc hp ht)
  have hi' : Integrable (fun x => 4 * L x + t * C) (normalize_vol d) :=
    (hil.const_mul 4).add (integrable_const _)
  have hm :
      (∫ x, normalize_cost S T x ∂normalize_vol d) ≤
      ∫ x, normalize_cost S G x + t * (4 * L x + t * C) ∂normalize_vol d := by
    apply integral_mono_ae hit (hi.add (hi'.const_mul t))
    filter_upwards [normalize_ae_cube d] with x hx
    have he : T * S x * T.transpose =
        normalize_Z H t * (G * S x * G.transpose) * (normalize_Z H t).transpose := by
      simp only [T, Matrix.transpose_mul, mul_assoc]
    have hv := normalize_variation (normalize_congr (hp x hx) hG)
      (normalize_congr (hp x hx) ht) H t he
    apply hv.trans
    have hh := mul_le_mul_of_nonneg_left (hC x hx) (sq_nonneg t)
    change _ ≤ normalize_cost S G x + t * (4 * L x + t * C)
    unfold normalize_cost L
    linarith only [hh]
  rw [integral_add hi (hi'.const_mul t), integral_const_mul,
    integral_add (hil.const_mul 4) (integrable_const _),
    integral_const_mul, integral_const, smul_eq_mul] at hm
  change (∫ x, normalize_cost S T x ∂normalize_vol d) ≤
    (∫ x, normalize_cost S G x ∂normalize_vol d) +
      t * (4 * (∫ x, L x ∂normalize_vol d) + t * ((normalize_vol d).real univ * C))
  linarith only [hm]

private lemma normalize_stationary {S : Vec d → Mat k}
    (hc : ContinuousOn S (cube d)) (hp : ∀ x ∈ cube d, (S x).PosDef)
    {G : Mat k} (hG : G.det ≠ 0)
    (hmin : ∀ T : Mat k, T.det ≠ 0 → normalize_energy S G ≤ normalize_energy S T)
    (H : Mat k) :
    (∫ x, (matLog (G * S x * G.transpose) * H).trace ∂normalize_vol d) = 0 := by
  let T := fun t : ℝ => normalize_Z H t * G
  let s := {t : ℝ | (T t).det ≠ 0}
  have hT : Continuous T := by
    unfold T normalize_Z
    fun_prop
  have hs : s ∈ 𝓝 (0 : ℝ) := by
    have hd : Continuous (fun t => (T t).det) := by fun_prop
    have h0 : (T 0).det ≠ 0 := by simpa [T, normalize_Z] using hG
    exact hd.continuousAt.eventually_ne h0
  let A := fun p : ℝ × Vec d => G * S p.2 * G.transpose
  let B := fun p : ℝ × Vec d => T p.1 * S p.2 * (T p.1).transpose
  have hS : ContinuousOn (fun p : ℝ × Vec d => S p.2) (s ×ˢ cube d) :=
    hc.comp continuous_snd.continuousOn (fun _ h => h.2)
  have ha : ContinuousOn A (s ×ˢ cube d) := by
    have hg : ContinuousOn (fun _ : ℝ × Vec d => G) (s ×ˢ cube d) :=
      continuousOn_const
    have hgt : ContinuousOn (fun _ : ℝ × Vec d => G.transpose) (s ×ˢ cube d) :=
      continuousOn_const
    exact (hg.mul hS).mul hgt
  have hb : ContinuousOn B (s ×ˢ cube d) := by
    have ht : Continuous (fun p : ℝ × Vec d => T p.1) :=
      hT.comp continuous_fst
    have htt : Continuous (fun p : ℝ × Vec d => (T p.1).transpose) := by
      fun_prop
    exact (ht.continuousOn.mul hS).mul htt.continuousOn
  have hpa : ∀ p ∈ s ×ˢ cube d, (A p).PosDef :=
    fun p h => normalize_congr (hp p.2 h.2) hG
  have hpb : ∀ p ∈ s ×ˢ cube d, (B p).PosDef :=
    fun p h => normalize_congr (hp p.2 h.2) h.1
  have hrem := normalize_rem_cont H ha hb continuous_fst.continuousOn hpa hpb
  obtain ⟨C, hC⟩ := normalize_bound_near hs hrem
  apply normalize_first_order (b := (normalize_vol d).real univ * C)
  filter_upwards [hs, hC] with t ht hCt
  have hm := hmin (T t) ht
  have hu := normalize_integrated_variation hc hp hG H t C ht hCt
  exact le_of_add_le_add_left (by
    rw [add_zero]
    exact hm.trans hu)

private lemma normalize_entry_matrix (i j : Fin k) (A : Mat k) :
    (A * Matrix.of (fun u v => if v = i then if u = j then (1 : ℝ) else 0
      else 0)).trace = A i j := by
  change (∑ l, (A * Matrix.of (fun u v => if v = i then
    if u = j then (1 : ℝ) else 0 else 0)) l l) = A i j
  rw [Finset.sum_eq_single i]
  · simp [Matrix.mul_apply]
  · intro l _ hl
    simp [Matrix.mul_apply, hl]
  · simp

end

/-- A fixed linear change of the section coordinates makes the uniform mean of the
logarithm of the conditional covariance zero. -/
theorem exists_normalization {d k : ℕ} {S : Vec d → Mat k}
    (hc : ContinuousOn S (cube d)) (hp : ∀ x ∈ cube d, (S x).PosDef) :
    ∃ G : Mat k, G.det ≠ 0 ∧
      ∀ i j, (∫ x, matLog (G * S x * G.transpose) i j ∂cubeProb d) = 0 := by
  by_cases hμ : normalize_vol d = 0
  · refine ⟨1, by simp, ?_⟩
    intro i j
    unfold normalize_vol at hμ
    simp [cubeProb, hμ]
  obtain ⟨G, hG, hmin⟩ := normalize_minimum hc hp hμ
  refine ⟨G, hG, ?_⟩
  intro i j
  let H : Mat k := Matrix.of (fun u v =>
    if v = i then if u = j then (1 : ℝ) else 0 else 0)
  have hz := normalize_stationary hc hp hG hmin H
  have he : (fun x => (matLog (G * S x * G.transpose) * H).trace) =
      (fun x => matLog (G * S x * G.transpose) i j) := by
    funext x
    exact normalize_entry_matrix i j _
  rw [he] at hz
  unfold normalize_vol at hz
  rw [cubeProb, integral_smul_measure, hz, smul_zero]

end CubeMarginal
