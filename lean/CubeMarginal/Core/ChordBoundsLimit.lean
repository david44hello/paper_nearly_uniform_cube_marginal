-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Core.ChordApprox
public import CubeMarginal.Core.ChordBoundsSmooth
public import CubeMarginal.Core.FiberMarginal
public import CubeMarginal.Core.FiberLaw
public import CubeMarginal.Core.FiberContinuity
public import CubeMarginal.Core.LineTools

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace CubeMarginal

open LogConcaveEntropy278 (Law)
open LogConcaveEntropy278.Affine (FiniteSecondMoments)

variable {k : ℕ}

/-! ### The two cost functions are continuous on the closed quadrant -/

private theorem defect_root {v : ℝ} (hv : 0 ≤ v) :
    defect v ≤ 16 * Real.sqrt (Real.exp 1 * v ^ 2 + v) := by
  rcases hv.eq_or_lt with rfl | hv
  · simp [defect]
  set x : ℝ := Real.exp 1 + 1 / v with hx
  have hx0 : 0 < x := by positivity
  have h1 : 0 ≤ Real.log x := Real.log_nonneg (by
    have := Real.add_one_le_exp 1
    have : 0 ≤ 1 / v := by positivity
    linarith)
  have h2 : Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx0))
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hx0.le] at this
    linarith
  have h3 : Real.log x ^ 2 ≤ 16 * Real.sqrt x := by
    calc _ ≤ (4 * Real.sqrt (Real.sqrt x)) ^ 2 := pow_le_pow_left₀ h1 h2 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; norm_num
  have h4 : v * Real.sqrt x = Real.sqrt (Real.exp 1 * v ^ 2 + v) := by
    rw [show Real.exp 1 * v ^ 2 + v = v ^ 2 * x by rw [hx]; field_simp,
      Real.sqrt_mul (sq_nonneg v), Real.sqrt_sq hv.le]
  calc defect v ≤ v * (16 * Real.sqrt x) := mul_le_mul_of_nonneg_left h3 hv.le
    _ = _ := by rw [← h4]; ring

private theorem defect_tendsto {v : ℕ → ℝ} {v₀ : ℝ} (h : Tendsto v atTop (𝓝 v₀))
    (h0 : ∀ n, 0 ≤ v n) : Tendsto (fun n => defect (v n)) atTop (𝓝 (defect v₀)) := by
  rcases (ge_of_tendsto' h h0).eq_or_lt with hz | hz
  · rw [← hz] at h ⊢
    have hd : defect 0 = 0 := by simp [defect]
    rw [hd]
    have hc : Continuous fun v : ℝ => 16 * Real.sqrt (Real.exp 1 * v ^ 2 + v) := by fun_prop
    have h1 := (hc.tendsto 0).comp h
    simp only [Function.comp_def, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, Real.sqrt_zero] at h1
    exact squeeze_zero (fun n => defect_nonneg (h0 n)) (fun n => defect_root (h0 n)) h1
  · have hc : ContinuousAt defect v₀ := by
      unfold defect
      have : Real.exp 1 + 1 / v₀ ≠ 0 := by positivity
      exact continuousAt_id.mul (((continuousAt_const.add
        (continuousAt_const.div continuousAt_id hz.ne')).log this).pow 2)
    exact hc.tendsto.comp h

private theorem chordCost_root {g t : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ t) :
    chordCost g t ≤ 2 * Real.sqrt (g ^ 2 + g * t / 2) := by
  rcases hg.eq_or_lt with rfl | hg
  · simp [chordCost]
  set x : ℝ := 1 + t / (2 * g) with hx
  have hx0 : 0 < x := by positivity
  have h2 : Real.log x ≤ 2 * Real.sqrt x := by
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx0)
    rw [Real.log_sqrt hx0.le] at this
    linarith
  have h4 : g * Real.sqrt x = Real.sqrt (g ^ 2 + g * t / 2) := by
    rw [show g ^ 2 + g * t / 2 = g ^ 2 * x by rw [hx]; field_simp,
      Real.sqrt_mul (sq_nonneg g), Real.sqrt_sq hg.le]
  calc chordCost g t ≤ g * (2 * Real.sqrt x) := mul_le_mul_of_nonneg_left h2 hg.le
    _ = _ := by rw [← h4]; ring

private theorem chordCost_tendsto {g t : ℕ → ℝ} {g₀ t₀ : ℝ} (hg : Tendsto g atTop (𝓝 g₀))
    (ht : Tendsto t atTop (𝓝 t₀)) (hg0 : ∀ n, 0 ≤ g n) (ht0 : ∀ n, 0 ≤ t n) :
    Tendsto (fun n => chordCost (g n) (t n)) atTop (𝓝 (chordCost g₀ t₀)) := by
  have htn : 0 ≤ t₀ := ge_of_tendsto' ht ht0
  rcases (ge_of_tendsto' hg hg0).eq_or_lt with hz | hz
  · rw [← hz] at hg ⊢
    have hd : chordCost 0 t₀ = 0 := by simp [chordCost]
    rw [hd]
    have h1 := ((((hg.pow 2).add ((hg.mul ht).div_const 2)).sqrt).const_mul 2)
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
      add_zero, Real.sqrt_zero, mul_zero] at h1
    exact squeeze_zero (fun n => chordCost_nonneg (hg0 n) (ht0 n))
      (fun n => chordCost_root (hg0 n) (ht0 n)) h1
  · have h1 : 1 + t₀ / (2 * g₀) ≠ 0 := by positivity
    exact hg.mul (((ht.div (hg.const_mul 2) (by positivity)).const_add 1).log h1)

/-- The chord bounds for all log-concave functions over a segment. -/
theorem chordBounds (hSZ : Inputs.SongZhang) : ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℕ) (q : ℝ × Vec k → ℝ), LineData q → ChordBounds C q := by
  obtain ⟨C, hC, hsm⟩ := chordBounds_smooth hSZ
  refine ⟨C, hC, fun k q h => ?_⟩
  obtain ⟨V, hV, hlim⟩ := exists_smooth_approx h
  have m0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 2 := by constructor <;> norm_num
  have m1 : (1 : ℝ) ∈ Icc (-1 : ℝ) 2 := by constructor <;> norm_num
  have mh : (1 / 2 : ℝ) ∈ Icc (-1 : ℝ) 2 := by constructor <;> norm_num
  have mn : (-1 : ℝ) ∈ Icc (-1 : ℝ) 2 := by constructor <;> norm_num
  have m2 : (2 : ℝ) ∈ Icc (-1 : ℝ) 2 := by constructor <;> norm_num
  have hcb (n : ℕ) : ChordBounds C (expPot (V n)) := by
    obtain ⟨α, β, hp⟩ := hV n; exact hsm k _ α β hp
  have hgt (n : ℕ) : 0 ≤ lineGamma (expPot (V n)) ∧ 0 ≤ lineTau (expPot (V n)) := by
    obtain ⟨α, β, hp⟩ := hV n
    exact ⟨(line_gamma_tau hp).1, (line_gamma_tau hp).2.1⟩
  have tl {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 2) :
      Tendsto (fun n => lineLog (expPot (V n)) s) atTop (𝓝 (lineLog q s)) :=
    (hlim s hs).1.log (chordApprox_mass_pos h hs).ne'
  have tL {s : ℝ} (hs : s ∈ Icc (-1 : ℝ) 2) :
      Tendsto (fun n => matLog (cov (lineFiber (expPot (V n)) s))) atTop
        (𝓝 (matLog (cov (lineFiber q s)))) := by
    have hpd := (line_section h hs).2.2.2
    have hev : ∀ᶠ n in atTop, (cov (lineFiber (expPot (V n)) s)).PosDef :=
      Eventually.of_forall fun n => by
        obtain ⟨α, β, hp⟩ := hV n; exact (smooth_section hp hs).2.2.2
    exact (matLog_continuousOn.continuousWithinAt hpd).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨(hlim s hs).2.2, hev⟩)
  have tγ : Tendsto (fun n => lineGamma (expPot (V n))) atTop (𝓝 (lineGamma q)) :=
    (tl mh).sub (((tl m0).add (tl m1)).div_const 2)
  have tτ : Tendsto (fun n => lineTau (expPot (V n))) atTop (𝓝 (lineTau q)) :=
    ((tl m0).sub (tl mn)).add ((tl m1).sub (tl m2))
  have tR : Tendsto (fun n => (C * Real.exp (C * lineTau (expPot (V n))) *
      defect (lineGamma (expPot (V n)))) ^ 2) atTop
      (𝓝 ((C * Real.exp (C * lineTau q) * defect (lineGamma q)) ^ 2)) :=
    (((tτ.const_mul C).rexp.const_mul C).mul (defect_tendsto tγ fun n => (hgt n).1)).pow 2
  refine ⟨?_, ?_, fun R hR hq => ?_⟩
  · exact le_of_tendsto_of_tendsto' ((continuous_frobSq.tendsto _).comp ((tL m0).sub (tL m1)))
      ((chordCost_tendsto tγ tτ (fun n => (hgt n).1) fun n => (hgt n).2).const_mul C)
      fun n => (hcb n).first
  · exact le_of_tendsto_of_tendsto' ((continuous_frobSq.tendsto _).comp
      (((tL m0).add (tL m1)).sub ((tL mh).const_smul (2 : ℝ)))) tR fun n => (hcb n).second
  · -- the largest eigenvalue converges
    have te : Tendsto (fun n => max (topEig (cov (lineFiber (expPot (V n)) 0))) 0) atTop
        (𝓝 (max (topEig (cov (lineFiber q 0))) 0)) := by
      have hc : ContinuousOn (fun M : Mat k => topEig M) univ := topEig_continuousOn continuousOn_id
      exact (((continuousOn_univ.mp hc).tendsto _).comp (hlim 0 m0).2.2).max tendsto_const_nhds
    have hle : max (topEig (cov (lineFiber q 0))) 0 ≤ R :=
      max_le (topEig_le hR fun v hv => by simpa [hv] using hq v) hR
    have hmain := le_of_tendsto_of_tendsto' (((continuous_sqNorm _).tendsto _).comp
      ((((hlim 0 m0).2.1).add (hlim 1 m1).2.1).sub ((hlim (1 / 2) mh).2.1.const_smul (2 : ℝ))))
      (te.mul tR) fun n => (hcb n).means _ (le_max_right _ _) fun v =>
        (quad_le_topEig_mul _ v).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sqNorm_nonneg v))
    exact hmain.trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))

end CubeMarginal
