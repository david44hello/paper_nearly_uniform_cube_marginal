-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic

@[expose] public section
noncomputable section
open Matrix

namespace CubeMarginal

variable {k : ℕ}

private lemma matrixLogFirst_cosh (s : ℝ) :
    s ^ 2 ≤ 2 * (Real.cosh s - 1) := by
  have hs : (s / 2) ^ 2 ≤ Real.sinh (s / 2) ^ 2 := by
    rw [sq_le_sq, Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
  have hc := Real.cosh_two_mul (s / 2)
  rw [show 2 * (s / 2) = s by ring] at hc
  calc
    s ^ 2 = 4 * (s / 2) ^ 2 := by ring
    _ ≤ 4 * Real.sinh (s / 2) ^ 2 := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = 2 * (Real.cosh s - 1) := by
      rw [hc, Real.cosh_sq]
      ring

private lemma matrixLogFirst_log_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (Real.log a - Real.log b) ^ 2 ≤ (a - b) ^ 2 / (a * b) := by
  refine (matrixLogFirst_cosh _).trans (le_of_eq ?_)
  rw [Real.cosh_eq, neg_sub, Real.exp_sub, Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
  field_simp <;> ring

private lemma matrixLogFirst_entry {a b t z : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hz : a * z * b = (a - b) * t) :
    ((Real.log a - Real.log b) * t) ^ 2 ≤ z * ((a - b) * t) := by
  rw [mul_pow]
  calc
    _ ≤ (a - b) ^ 2 / (a * b) * t ^ 2 :=
      mul_le_mul_of_nonneg_right (matrixLogFirst_log_sub ha hb) (sq_nonneg t)
    _ = ((a - b) * t) ^ 2 / (a * b) := by rw [div_mul_eq_mul_div, mul_pow]
    _ = z * ((a - b) * t) := by
      rw [div_eq_iff (mul_pos ha hb).ne', ← hz]
      ring

private lemma matrixLogFirst_compress {U X D : Mat k} (hu : Uᵀ * U = 1)
    (hx : X = U * D * Uᵀ) : Uᵀ * X * U = D := by
  rw [hx, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hu, Matrix.one_mul,
    Matrix.mul_assoc, hu, Matrix.mul_one]

private lemma matrixLogFirst_spectral {A : Mat k} (hA : A.IsHermitian) :
    ∃ U : Mat k, Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      Uᵀ * A * U = diagonal hA.eigenvalues ∧
      Uᵀ * matLog A * U = diagonal (fun i => Real.log (hA.eigenvalues i)) := by
  let U : Mat k := hA.eigenvectorUnitary
  have hu : Uᵀ * U = 1 := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial U]
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  refine ⟨U, hu, ?_, ?_, ?_⟩
  · rw [← Matrix.conjTranspose_eq_transpose_of_trivial U]
    exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  · apply matrixLogFirst_compress hu
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial U]
    exact hA.spectral_theorem
  · apply matrixLogFirst_compress hu
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial U]
    exact hA.cfc_eq Real.log

-- Insert the orthogonal basis V between the two factors.
private lemma matrixLogFirst_product {V : Mat k} (hV : V * Vᵀ = 1)
    (U W P Q : Mat k) :
    (Uᵀ * P * V) * (Vᵀ * Q * W) = Uᵀ * (P * Q) * W := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (Uᵀ * P) V Vᵀ,
    hV, Matrix.mul_one, Matrix.mul_assoc Uᵀ P Q]

private lemma matrixLogFirst_trace_basis {U V : Mat k}
    (hU : U * Uᵀ = 1) (hV : V * Vᵀ = 1) (X Y : Mat k) :
    (X * Yᵀ).trace = ((Uᵀ * X * V) * (Uᵀ * Y * V)ᵀ).trace := by
  have ht : (Uᵀ * Y * V)ᵀ = Vᵀ * Yᵀ * U := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  rw [ht, matrixLogFirst_product hV, Matrix.trace_mul_cycle Uᵀ, hU, Matrix.one_mul]

private lemma matrixLogFirst_trace_sum (X Y : Mat k) :
    (X * Yᵀ).trace = ∑ i, ∑ j, X i j * Y i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]

private lemma matrixLogFirst_frob_trace (X : Mat k) : frobSq X = (X * Xᵀ).trace := by
  rw [matrixLogFirst_trace_sum]
  simp only [frobSq, pow_two]

private lemma matrixLogFirst_diff {A B U V : Mat k} {a b : Vec k}
    (hU : U * Uᵀ = 1) (hV : V * Vᵀ = 1)
    (ha : Uᵀ * A * U = diagonal a) (hb : Vᵀ * B * V = diagonal b) (i j : Fin k) :
    (Uᵀ * (A - B) * V) i j = (a i - b j) * (Uᵀ * V) i j := by
  have h₁ : diagonal a * (Uᵀ * V) = Uᵀ * A * V := by
    simpa only [ha, Matrix.mul_one] using matrixLogFirst_product hU U V A 1
  have h₂ : (Uᵀ * V) * diagonal b = Uᵀ * B * V := by
    simpa only [hb, Matrix.mul_one, Matrix.one_mul] using matrixLogFirst_product hV U V 1 B
  rw [Matrix.mul_sub, Matrix.sub_mul, ← h₁, ← h₂, Matrix.sub_apply,
    Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

-- The equation A * X * B = A - B determines each entry in the two eigenbases.
private lemma matrixLogFirst_scaled {A B U V X : Mat k} {a b : Vec k}
    (hU : U * Uᵀ = 1) (hV : V * Vᵀ = 1)
    (ha : Uᵀ * A * U = diagonal a) (hb : Vᵀ * B * V = diagonal b)
    (hX : A * X * B = A - B) (i j : Fin k) :
    a i * (Uᵀ * X * V) i j * b j = (a i - b j) * (Uᵀ * V) i j := by
  rw [← matrixLogFirst_diff hU hV ha hb, ← hX,
    ← matrixLogFirst_product hV U V (A * X) B,
    ← matrixLogFirst_product hU U V A X, ha, hb, Matrix.mul_diagonal, Matrix.diagonal_mul]

private lemma matrixLogFirst_frob_log {A : Mat k} (hA : A.IsHermitian) :
    frobSq (matLog A) = ∑ i, Real.log (hA.eigenvalues i) ^ 2 := by
  obtain ⟨U, _, hU, _, hlog⟩ := matrixLogFirst_spectral hA
  rw [matrixLogFirst_frob_trace, matrixLogFirst_trace_basis hU hU, hlog,
    Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  simp only [pow_two]

private lemma matrixLogFirst_sub_log {x R : ℝ} (hx : 0 < x) (hR : 1 ≤ R) (hxR : x ≤ R) :
    x - 1 - Real.log x ≤ R * Real.log x ^ 2 := by
  have h := Real.self_sub_one_le_mul_log hx.le
  calc
    x - 1 - Real.log x ≤ (x - 1) * Real.log x := by
      rw [sub_mul, one_mul]
      exact sub_le_sub h le_rfl
    _ ≤ R * Real.log x ^ 2 := by
      rcases le_total 0 (Real.log x) with hs | hs
      · rw [pow_two, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right hxR hs)) hs
      · calc
          _ ≤ Real.log x * Real.log x :=
            mul_le_mul_of_nonpos_right (Real.log_le_sub_one_of_pos hx) hs
          _ = 1 * Real.log x ^ 2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hR (sq_nonneg _)

private lemma matrixLogFirst_quad_dot (A : Mat k) (v : Vec k) :
    quad A v = v ⬝ᵥ (A *ᵥ v) := by
  simp only [quad, dotProduct, Matrix.mulVec_apply_eq_sum, Finset.mul_sum, mul_assoc]

private lemma matrixLogFirst_quad_basis (U A : Mat k) (v : Vec k) :
    quad A (U *ᵥ v) = v ⬝ᵥ ((Uᵀ * A * U) *ᵥ v) := by
  rw [matrixLogFirst_quad_dot, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec v, Matrix.vecMul_transpose]

private lemma matrixLogFirst_sq_basis {U : Mat k} (hu : Uᵀ * U = 1) (v : Vec k) :
    sqNorm (U *ᵥ v) = v ⬝ᵥ v := by
  have ho (w : Vec k) : sqNorm w = quad (1 : Mat k) w := by
    rw [matrixLogFirst_quad_dot, Matrix.one_mulVec]
    simp only [sqNorm, dotProduct, pow_two]
  rw [ho, matrixLogFirst_quad_basis, Matrix.mul_one, hu, Matrix.one_mulVec]

private lemma matrixLogFirst_quad_iff {A : Mat k} (hA : A.IsHermitian) (R : ℝ) :
    (∀ v, quad A v ≤ R * sqNorm v) ↔ ∀ i, hA.eigenvalues i ≤ R := by
  obtain ⟨U, hu, hU, ha, _⟩ := matrixLogFirst_spectral hA
  constructor
  · intro h i
    simpa only [matrixLogFirst_quad_basis, ha, matrixLogFirst_sq_basis hu,
      single_one_dotProduct, Matrix.mulVec_diagonal, Pi.single_eq_same, mul_one] using
      h (U *ᵥ (Pi.single i 1 : Vec k))
  · intro h v
    have hv : U *ᵥ (Uᵀ *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
    rw [← hv, matrixLogFirst_quad_basis, ha, matrixLogFirst_sq_basis hu]
    simp only [dotProduct, Matrix.mulVec_diagonal, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right (h i) (mul_self_nonneg _)

/-- The logarithm is Lipschitz for the relative size of the difference. In two
orthonormal eigenbases the entries of `log A - log B` and `A - B` are proportional,
and `|log a - log b| ≤ |a - b| / √(ab)`. -/
theorem frobSq_log_sub_le {A B : Mat k} (hA : A.PosDef) (hB : B.PosDef) :
    frobSq (matLog A - matLog B) ≤ (A⁻¹ * (A - B) * B⁻¹ * (A - B)).trace := by
  obtain ⟨U, _, hU, ha, hla⟩ := matrixLogFirst_spectral hA.isHermitian
  obtain ⟨V, _, hV, hb, hlb⟩ := matrixLogFirst_spectral hB.isHermitian
  let X := A⁻¹ * (A - B) * B⁻¹
  have hX : A * X * B = A - B := by
    dsimp only [X]
    rw [Matrix.mul_assoc A _ B, Matrix.nonsing_inv_mul_cancel_right B _
      (isUnit_iff_ne_zero.mpr hB.det_pos.ne'), Matrix.mul_nonsing_inv_cancel_left A _
      (isUnit_iff_ne_zero.mpr hA.det_pos.ne')]
  have hr := matrixLogFirst_trace_basis hU hV X (A - B)
  rw [Matrix.transpose_sub, hA.isHermitian.isSymm.eq, hB.isHermitian.isSymm.eq] at hr
  change frobSq (matLog A - matLog B) ≤ (X * (A - B)).trace
  rw [matrixLogFirst_frob_trace, matrixLogFirst_trace_basis hU hV, hr,
    matrixLogFirst_trace_sum, matrixLogFirst_trace_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  rw [← pow_two, matrixLogFirst_diff hU hV hla hlb, matrixLogFirst_diff hU hV ha hb]
  exact matrixLogFirst_entry (hA.eigenvalues_pos i) (hB.eigenvalues_pos j)
    (matrixLogFirst_scaled hU hV ha hb hX i j)

/-- The scalar function `tr(A - 1) - log det A` is controlled by the logarithm. -/
theorem trace_sub_logdet_le {A : Mat k} (hA : A.PosDef) {R : ℝ} (hR0 : 1 ≤ R)
    (hR : ∀ v, quad A v ≤ R * sqNorm v) :
    (A - 1).trace - Real.log A.det ≤ R * frobSq (matLog A) := by
  have he := (matrixLogFirst_quad_iff hA.isHermitian R).mp hR
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
    hA.isHermitian.trace_eq_sum_eigenvalues, hA.isHermitian.det_eq_prod_eigenvalues,
    matrixLogFirst_frob_log hA.isHermitian]
  change (∑ i, hA.isHermitian.eigenvalues i) - (k : ℝ) -
      Real.log (∏ i, hA.isHermitian.eigenvalues i) ≤
    R * ∑ i, Real.log (hA.isHermitian.eigenvalues i) ^ 2
  rw [Real.log_prod (fun i _ => (hA.eigenvalues_pos i).ne'), Finset.mul_sum]
  simpa only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one] using
    Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      matrixLogFirst_sub_log (hA.eigenvalues_pos i) hR0 (he i)

/-- `log A` controls the top eigenvalue: `quad A v ≤ e^h |v|²` when `‖log A‖ ≤ h`. -/
theorem quad_le_exp {A : Mat k} (hA : A.PosDef) {h : ℝ} (hh : 0 ≤ h)
    (hl : frobSq (matLog A) ≤ h ^ 2) : ∀ v, quad A v ≤ Real.exp h * sqNorm v := by
  rw [matrixLogFirst_frob_log hA.isHermitian] at hl
  refine (matrixLogFirst_quad_iff hA.isHermitian (Real.exp h)).mpr fun i => ?_
  apply (Real.log_le_iff_le_exp (hA.eigenvalues_pos i)).mp
  refine le_of_sq_le_sq ?_ hh
  exact (Finset.single_le_sum (f := fun j => Real.log (hA.isHermitian.eigenvalues j) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hl

theorem matLog_neg_symm {A : Mat k} (hA : A.PosDef) : (matLog A).IsHermitian := by
  exact (show IsSelfAdjoint (cfc Real.log A) from cfc_predicate Real.log A).isHermitian

/-- The difference to the identity is controlled by the logarithm. -/
theorem frobSq_sub_one_le {A : Mat k} (hA : A.PosDef) {R : ℝ} (hR0 : 1 ≤ R)
    (hR : ∀ v, quad A v ≤ R * sqNorm v) : frobSq (A - 1) ≤ R ^ 2 * frobSq (matLog A) := by
  have he := (matrixLogFirst_quad_iff hA.isHermitian R).mp hR
  obtain ⟨U, hu, hU, ha, -⟩ := matrixLogFirst_spectral hA.isHermitian
  have hd : Uᵀ * (A - 1) * U = diagonal fun i => hA.isHermitian.eigenvalues i - 1 := by
    rw [Matrix.mul_sub, Matrix.sub_mul, ha, Matrix.mul_one, hu, ← Matrix.diagonal_one,
      Matrix.diagonal_sub]
  rw [matrixLogFirst_frob_log hA.isHermitian, matrixLogFirst_frob_trace,
    matrixLogFirst_trace_basis hU hU, hd, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hx := hA.eigenvalues_pos i
  set x := hA.isHermitian.eigenvalues i with hxd
  have h1 := Real.self_sub_one_le_mul_log hx.le
  have h2 := Real.log_le_sub_one_of_pos hx
  have h3 : |x - 1| ≤ R * |Real.log x| := by
    rcases le_total 0 (Real.log x) with hs | hs
    · have h0 : 0 ≤ x - 1 := hs.trans h2
      rw [abs_of_nonneg h0, abs_of_nonneg hs]
      exact h1.trans (mul_le_mul_of_nonneg_right (he i) hs)
    · have h0 : x - 1 ≤ 0 := by
        by_contra hcon
        exact absurd (Real.log_pos (by linarith : 1 < x)) (not_lt.mpr hs)
      rw [abs_of_nonpos h0, abs_of_nonpos hs]
      nlinarith
  calc (x - 1) * (x - 1) = |x - 1| ^ 2 := by rw [sq_abs, sq]
    _ ≤ (R * |Real.log x|) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    _ = _ := by rw [mul_pow, sq_abs]

theorem matLog_one : matLog (1 : Mat k) = 0 := by
  have := cfc_algebraMap (A := Mat k) (1 : ℝ) Real.log
  rw [map_one, Real.log_one, map_zero] at this
  exact this

end CubeMarginal
