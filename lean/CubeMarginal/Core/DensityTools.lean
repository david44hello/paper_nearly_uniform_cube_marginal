-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.CompareTools
public import CubeMarginal.Core.ChordApprox
public import CubeMarginal.Core.PerturbDefs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ContDiff Topology ENNReal

namespace CubeMarginal

/-! # Tools for a log-concave density: moments, tails, white coordinates -/

open LogConcaveEntropy278 (Law)
open LogConcaveEntropy278.Affine (FiniteSecondMoments transform mat)

/-- The sections of a log-concave function over a segment. -/
theorem line_section {k : ℕ} {q : ℝ × Vec k → ℝ} (h : LineData q) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 2) : FiberDensity (lineFiber q s) ∧ Law volume (lineFiber q s) ∧
      FiniteSecondMoments (lineFiber q s) ∧ (cov (lineFiber q s)).PosDef := by
  have hm := chordApprox_mass_pos h hs
  obtain ⟨A, b, hb, hA⟩ := chordApprox_exponential_bound h
  have hn (y : Vec k) : 0 ≤ lineFiber q s y := div_nonneg (h.nonneg _) hm.le
  have hmeas : Measurable (lineFiber q s) :=
    (h.measurable.comp (measurable_const.prodMk measurable_id)).div_const _
  have hmass : (∫ y, lineFiber q s y) = 1 := by
    unfold lineFiber
    rw [integral_div]
    exact div_self hm.ne'
  have hle (y : Vec k) : lineFiber q s y ≤ Real.exp (A - b * ‖y‖) / lineMass q s := by
    refine div_le_div_of_nonneg_right ((hA (s, y)).trans (Real.exp_le_exp.mpr ?_)) hm.le
    have : ‖y‖ ≤ ‖((s, y) : ℝ × Vec k)‖ := norm_snd_le (s, y)
    nlinarith
  have h2 : FiniteSecondMoments (lineFiber q s) := by
    intro i
    refine ((chordApprox_integrable_envelope (k := k) A b hb).div_const (lineMass q s)).mono'
      (((measurable_pi_apply i).pow_const 2).mul hmeas).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hn y)), mul_div_assoc]
    refine mul_le_mul ?_ (hle y) (hn y) (by positivity)
    have := norm_le_pi_norm y i
    rw [Real.norm_eq_abs] at this
    calc y i ^ 2 = |y i| ^ 2 := (sq_abs _).symm
      _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  have hbound (y : Vec k) : lineFiber q s y ≤ Real.exp A / lineMass q s := by
    refine (hle y).trans (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) hm.le)
    have := mul_nonneg hb.le (norm_nonneg y)
    linarith
  have hl : Law volume (lineFiber q s) :=
    LogConcaveEntropy278.Affine.law_of_bounded_finiteSecondMoments hn hmass hbound h2
  refine ⟨⟨hn, hmeas, fun x y t h0 h1 => ?_, hmass⟩, hl, h2,
    LogConcaveEntropy278.Affine.cov_posDef hl h2⟩
  have hc := h.logConcave (s, x) (s, y) t h0 h1
  have he : (1 - t) • (s, x) + t • (s, y) = (s, (1 - t) • x + t • y) := by
    refine Prod.ext ?_ rfl
    simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
    ring
  rw [he] at hc
  simp only [lineFiber]
  rw [Real.div_rpow (h.nonneg _) hm.le, Real.div_rpow (h.nonneg _) hm.le, div_mul_div_comm,
    ← Real.rpow_add hm, show 1 - t + t = 1 by ring, Real.rpow_one]
  exact div_le_div_of_nonneg_right hc hm.le

section Density

variable {k : ℕ} {f : Vec k → ℝ}

/-- The product of a density with an interval. -/
private def slab (f : Vec k → ℝ) (z : ℝ × Vec k) : ℝ := (Ioo (-2 : ℝ) 3).indicator (fun _ => f z.2) z.1

private theorem slab_eq {s : ℝ} (hs : s ∈ Ioo (-2 : ℝ) 3) (y : Vec k) : slab f (s, y) = f y :=
  indicator_of_mem hs _

private theorem slab_nonneg (hf : FiberDensity f) (z : ℝ × Vec k) : 0 ≤ slab f z :=
  indicator_nonneg (fun _ _ => hf.nonneg _) _

private theorem slab_mass (hf : FiberDensity f) {s : ℝ} (hs : s ∈ Ioo (-2 : ℝ) 3) :
    lineMass (slab f) s = 1 := by
  rw [← hf.mass]
  exact integral_congr_ae (Eventually.of_forall fun y => slab_eq hs y)

theorem FiberDensity.integrable (hf : FiberDensity f) : Integrable f := by
  by_contra h
  have := hf.mass
  rw [integral_undef h] at this
  exact zero_ne_one this

private theorem slab_data (hf : FiberDensity f) : LineData (slab f) := by
  have hprod : slab f = fun z : ℝ × Vec k => (Ioo (-2 : ℝ) 3).indicator (fun _ => (1 : ℝ)) z.1 * f z.2 := by
    funext z
    by_cases hz : z.1 ∈ Ioo (-2 : ℝ) 3
    · simp only [slab, indicator_of_mem hz, one_mul]
    · simp only [slab, indicator_of_notMem hz, zero_mul]
  have hind : Measurable ((Ioo (-2 : ℝ) 3).indicator (fun _ => (1 : ℝ))) :=
    measurable_const.indicator measurableSet_Ioo
  refine ⟨slab_nonneg hf, ?_, fun x y t h0 h1 => ?_, ?_, 1 / 2, by norm_num, fun s hs => ?_⟩
  · rw [hprod]
    exact (hind.comp measurable_fst).mul (hf.measurable.comp measurable_snd)
  · have h1' : 0 < 1 - t := by linarith
    by_cases hx : x.1 ∈ Ioo (-2 : ℝ) 3
    · by_cases hy : y.1 ∈ Ioo (-2 : ℝ) 3
      · have hm : ((1 - t) • x + t • y).1 ∈ Ioo (-2 : ℝ) 3 :=
          (convex_Ioo (-2 : ℝ) 3) hx hy h1'.le h0.le (by ring)
        simp only [slab, indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem hm]
        exact hf.logConcave x.2 y.2 t h0 h1
      · have h2 : slab f y = 0 := indicator_of_notMem hy _
        rw [h2, Real.zero_rpow h0.ne', mul_zero]
        exact slab_nonneg hf _
    · have h2 : slab f x = 0 := indicator_of_notMem hx _
      rw [h2, Real.zero_rpow h1'.ne', zero_mul]
      exact slab_nonneg hf _
  · rw [hprod]
    have h1 : Integrable ((Ioo (-2 : ℝ) 3).indicator (fun _ => (1 : ℝ))) :=
      (integrable_indicator_iff measurableSet_Ioo).mpr (integrableOn_const (by simp) (by simp))
    exact h1.mul_prod hf.integrable
  · rw [slab_mass hf ⟨by linarith [hs.1], by linarith [hs.2]⟩]
    exact one_pos

private theorem slab_fiber (hf : FiberDensity f) : lineFiber (slab f) 0 = f := by
  have h0 : (0 : ℝ) ∈ Ioo (-2 : ℝ) 3 := by constructor <;> norm_num
  funext y
  rw [lineFiber, slab_mass hf h0, slab_eq h0, div_one]

/-- A log-concave density has finite entropy and second moments, and a positive covariance. -/
theorem FiberDensity.props (hf : FiberDensity f) :
    Law volume f ∧ FiniteSecondMoments f ∧ (cov f).PosDef := by
  have h := (line_section (slab_data hf) (s := 0) (by constructor <;> norm_num)).2
  rwa [slab_fiber hf] at h

/-- A log-concave density has exponential tails. -/
theorem FiberDensity.envelope (hf : FiberDensity f) :
    ∃ A b : ℝ, 0 < b ∧ ∀ y, f y ≤ Real.exp (A - b * ‖y‖) := by
  obtain ⟨A, b, hb, h⟩ := chordApprox_exponential_bound (slab_data hf)
  refine ⟨A, b, hb, fun y => ?_⟩
  have h1 := h (0, y)
  rw [slab_eq (by constructor <;> norm_num)] at h1
  refine h1.trans (Real.exp_le_exp.mpr ?_)
  have : ‖y‖ ≤ ‖((0 : ℝ), y)‖ := norm_snd_le ((0 : ℝ), y)
  nlinarith

end Density

/-! ### Functions of polynomial growth -/

/-- Continuous functions of at most polynomial growth. -/
def Tame {k : ℕ} (b : Vec k → ℝ) : Prop :=
  Continuous b ∧ ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ y, |b y| ≤ K * (1 + ‖y‖) ^ N

namespace Tame

variable {k : ℕ} {b c : Vec k → ℝ}

theorem const (a : ℝ) : Tame (fun _ : Vec k => a) :=
  ⟨continuous_const, |a|, 0, abs_nonneg a, fun y => by simp⟩

theorem coord (i : Fin k) : Tame (fun y : Vec k => y i) := by
  refine ⟨continuous_apply i, 1, 1, zero_le_one, fun y => ?_⟩
  have := norm_le_pi_norm y i
  rw [Real.norm_eq_abs] at this
  rw [pow_one, one_mul]
  linarith

theorem add (hb : Tame b) (hc : Tame c) : Tame (fun y => b y + c y) := by
  obtain ⟨b1, K, N, hK, hb⟩ := hb
  obtain ⟨c1, L, M, hL, hc⟩ := hc
  refine ⟨b1.add c1, K + L, N + M, by positivity, fun y => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have h2 : (1 + ‖y‖) ^ N ≤ (1 + ‖y‖) ^ (N + M) := pow_le_pow_right₀ h1 (by omega)
  have h3 : (1 + ‖y‖) ^ M ≤ (1 + ‖y‖) ^ (N + M) := pow_le_pow_right₀ h1 (by omega)
  calc |b y + c y| ≤ |b y| + |c y| := abs_add_le _ _
    _ ≤ K * (1 + ‖y‖) ^ N + L * (1 + ‖y‖) ^ M := add_le_add (hb y) (hc y)
    _ ≤ K * (1 + ‖y‖) ^ (N + M) + L * (1 + ‖y‖) ^ (N + M) :=
      add_le_add (mul_le_mul_of_nonneg_left h2 hK) (mul_le_mul_of_nonneg_left h3 hL)
    _ = _ := by ring

theorem mul (hb : Tame b) (hc : Tame c) : Tame (fun y => b y * c y) := by
  obtain ⟨b1, K, N, hK, hb⟩ := hb
  obtain ⟨c1, L, M, hL, hc⟩ := hc
  refine ⟨b1.mul c1, K * L, N + M, by positivity, fun y => ?_⟩
  rw [abs_mul]
  calc |b y| * |c y| ≤ (K * (1 + ‖y‖) ^ N) * (L * (1 + ‖y‖) ^ M) :=
        mul_le_mul (hb y) (hc y) (abs_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem const_mul (a : ℝ) (hb : Tame b) : Tame (fun y => a * b y) := (const a).mul hb

theorem sub (hb : Tame b) (hc : Tame c) : Tame (fun y => b y - c y) := by
  have h := hb.add (hc.const_mul (-1))
  have he : (fun y => b y - c y) = fun y => b y + -1 * c y := by funext y; ring
  rw [he]; exact h

theorem sq (hb : Tame b) : Tame (fun y => b y ^ 2) := by
  have h := hb.mul hb
  have he : (fun y => b y ^ 2) = fun y => b y * b y := by funext y; ring
  rw [he]; exact h

theorem sum {ι : Type*} (s : Finset ι) {F : ι → Vec k → ℝ} (h : ∀ i, Tame (F i)) :
    Tame (fun y => ∑ i ∈ s, F i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (k := k) 0
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

theorem abs (hb : Tame b) : Tame (fun y => |b y|) := by
  obtain ⟨b1, K, N, hK, hb⟩ := hb
  exact ⟨b1.abs, K, N, hK, fun y => by rw [abs_abs]; exact hb y⟩

theorem rpow (hb : Tame b) {q : ℝ} (hq : 0 ≤ q) : Tame (fun y => |b y| ^ q) := by
  obtain ⟨b1, K, N, hK, hb⟩ := hb
  refine ⟨b1.abs.rpow_const fun _ => Or.inr hq, K ^ q, ⌈N * q⌉₊, by positivity, fun y => ?_⟩
  have h1 : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
  have h0 : (0 : ℝ) ≤ 1 + ‖y‖ := by linarith
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
  calc |b y| ^ q ≤ (K * (1 + ‖y‖) ^ N) ^ q := Real.rpow_le_rpow (abs_nonneg _) (hb y) hq
    _ = K ^ q * (1 + ‖y‖) ^ (N * q) := by
      rw [Real.mul_rpow hK (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h0]
    _ ≤ K ^ q * (1 + ‖y‖) ^ ((⌈N * q⌉₊ : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1 (Nat.le_ceil _))
        (by positivity)
    _ = _ := by rw [Real.rpow_natCast]

/-- Functions of polynomial growth are integrable against a log-concave density. -/
theorem integrable {f : Vec k → ℝ} (hb : Tame b) (hf : FiberDensity f) :
    Integrable (fun y => b y * f y) := by
  obtain ⟨b1, K, N, hK, hb⟩ := hb
  obtain ⟨A, a, ha, hA⟩ := hf.envelope
  have hint := (chordApprox_integrable_envelope (k := k) (A + a / 2) (a / 2) (by positivity)).const_mul
    (K * ((N.factorial : ℝ) * (2 / a) ^ N))
  refine hint.mono' (b1.measurable.mul hf.measurable).aestronglyMeasurable
    (Eventually.of_forall fun y => ?_)
  have hn := norm_nonneg y
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf.nonneg y)]
  have h1 : (1 + ‖y‖) ^ N ≤ (N.factorial : ℝ) * (2 / a) ^ N * Real.exp (a / 2 * (1 + ‖y‖)) := by
    have h2 := Real.pow_div_factorial_le_exp (a / 2 * (1 + ‖y‖)) (by positivity) N
    rw [div_le_iff₀ (by positivity), mul_pow] at h2
    have h3 : (2 / a) ^ N * (a / 2) ^ N = 1 := by
      rw [← mul_pow, div_mul_div_comm, mul_comm 2 a, div_self (by positivity), one_pow]
    calc (1 + ‖y‖) ^ N = (2 / a) ^ N * ((a / 2) ^ N * (1 + ‖y‖) ^ N) := by
          rw [← mul_assoc, h3, one_mul]
      _ ≤ (2 / a) ^ N * (Real.exp (a / 2 * (1 + ‖y‖)) * N.factorial) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have h4 : Real.exp (a / 2 * (1 + ‖y‖)) * Real.exp (A - a * ‖y‖) =
      Real.exp (A + a / 2 - a / 2 * ‖y‖) := by
    rw [← Real.exp_add]; congr 1; ring
  have h5 : 1 ≤ (1 + ‖y‖) ^ 2 := one_le_pow₀ (by linarith)
  calc |b y| * f y ≤ (K * (1 + ‖y‖) ^ N) * Real.exp (A - a * ‖y‖) :=
        mul_le_mul (hb y) (hA y) (hf.nonneg y) (by positivity)
    _ ≤ (K * ((N.factorial : ℝ) * (2 / a) ^ N * Real.exp (a / 2 * (1 + ‖y‖)))) *
          Real.exp (A - a * ‖y‖) := by gcongr
    _ = K * ((N.factorial : ℝ) * (2 / a) ^ N) * Real.exp (A + a / 2 - a / 2 * ‖y‖) := by
        rw [← h4]; ring
    _ ≤ K * ((N.factorial : ℝ) * (2 / a) ^ N) *
          ((1 + ‖y‖) ^ 2 * Real.exp (A + a / 2 - a / 2 * ‖y‖)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact le_mul_of_one_le_left (Real.exp_pos _).le h5

end Tame

/-! ### White coordinates -/

variable {k : ℕ}

open scoped MatrixOrder Matrix.Norms.L2Operator in
private theorem exists_factor {O : Mat k} (hO : O.PosSemidef) : ∃ B : Mat k, O = B.transpose * B := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hO.nonneg
  refine ⟨B, ?_⟩
  rw [hB, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Coordinates in which a positive definite matrix is the identity. -/
theorem exists_whitening {O : Mat k} (hO : O.PosDef) :
    ∃ G : Vec k ≃ₗ[ℝ] Vec k, mat G * O * (mat G).transpose = 1 ∧ O⁻¹ = (mat G).transpose * mat G := by
  obtain ⟨B, hB⟩ := exists_factor hO.inv.posSemidef
  have h1 : B.transpose * (B * O) = 1 := by
    rw [← Matrix.mul_assoc, ← hB]
    exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hO.det_pos.ne')
  have h2 : B * O * B.transpose = 1 := mul_eq_one_comm.mp h1
  have hdet : B.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det h2
    rw [Matrix.det_mul, Matrix.det_mul, h0, Matrix.det_one, zero_mul, zero_mul] at this
    exact zero_ne_one this
  have hdet' : LinearMap.det (Matrix.toLin' B) ≠ 0 := by rwa [LinearMap.det_toLin']
  let G : Vec k ≃ₗ[ℝ] Vec k := LinearMap.equivOfDetNeZero (Matrix.toLin' B) hdet'
  have hG : mat G = B := by
    have : (G : Vec k →ₗ[ℝ] Vec k) = Matrix.toLin' B := by ext; rfl
    rw [mat, this, LinearMap.toMatrix'_toLin']
  exact ⟨G, by rw [hG]; exact h2, by rw [hG]; exact hB⟩

/-- The matrix of the inverse map. -/
theorem mat_symm_mul (G : Vec k ≃ₗ[ℝ] Vec k) : mat G.symm * mat G = 1 := by
  rw [mat, mat, ← LinearMap.toMatrix'_comp]
  have : (G.symm : Vec k →ₗ[ℝ] Vec k) ∘ₗ (G : Vec k →ₗ[ℝ] Vec k) = LinearMap.id := by
    ext x : 1
    simp
  rw [this, LinearMap.toMatrix'_id]

end CubeMarginal
