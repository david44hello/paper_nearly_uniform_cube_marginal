/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module TauCeti.Analysis.Convex.Measure. Shortened: declarations that are not needed here are left out.
module
-- Adapted imports and extracted declarations for Lean 4.37.1. See NOTICE.

public import LogConcaveEntropy278.Prerequisites
import LogConcaveEntropy278.Port.TauCeti.Algebra.Order.Field.Basic
import LogConcaveEntropy278.Port.TauCeti.Analysis.Normed.Module.Ball
import LogConcaveEntropy278.Port.TauCeti.Analysis.Normed.Module.Convex

public section

open _root_.MeasureTheory _root_.MeasureTheory.Measure Set Metric Module Filter
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {s : Set E}

variable {μ : Measure E} [IsAddHaarMeasure μ]

/-- A convex set in a finite-dimensional real normed space has zero additive Haar measure exactly
when its interior is empty. -/
theorem Convex.addHaar_eq_zero_iff_interior_eq_empty (hs : Convex ℝ s) :
    μ s = 0 ↔ interior s = ∅ := by
  rw [← measure_interior_of_null_frontier (hs.addHaar_frontier μ)]
  exact isOpen_interior.measure_eq_zero_iff μ

/-- A convex set in a finite-dimensional real normed space has positive additive Haar measure
exactly when its interior is nonempty. -/
theorem Convex.addHaar_pos_iff_interior_nonempty (hs : Convex ℝ s) :
    0 < μ s ↔ (interior s).Nonempty := by
  simpa only [pos_iff_ne_zero, ← Set.ne_empty_iff_nonempty] using
    not_congr hs.addHaar_eq_zero_iff_interior_eq_empty

/-- **A convex set containing a ball and a point is large.** In a finite-dimensional real normed
space `E` of dimension `n`, if a convex set `s` contains the ball of radius `r > 0` about `x` and
the point `y`, then `dist y x * r ^ (n - 1) * μ (ball 0 1) ≤ 2 ^ (n + 1) * μ s` for every
additive Haar measure `μ`. -/
theorem Convex.ofReal_dist_mul_pow_mul_addHaar_ball_le [Nontrivial E] (hs : Convex ℝ s) {x y : E}
    {r : ℝ} (hr : 0 < r) (hball : ball x r ⊆ s) (hy : y ∈ s) :
    ENNReal.ofReal (dist y x * r ^ (finrank ℝ E - 1)) * μ (ball 0 1) ≤
      2 ^ (finrank ℝ E + 1) * μ s := by
  set n := finrank ℝ E
  set L := dist y x
  have hL₀ : 0 ≤ L := dist_nonneg
  rcases hL₀.eq_or_lt with hL | hL
  · rw [← hL, zero_mul, ENNReal.ofReal_zero, zero_mul]
    exact bot_le
  -- The set `s` contains the balls of radius `r / 2` about the points of the segment from `x` to
  -- the midpoint of `x` and `y`. The centres `c j = x + (j * r / L) • (y - x)` for
  -- `j ≤ m = ⌊L / (2 * r)⌋` lie on that half-segment at mutual distance at least `r`, so the
  -- `m + 1 > L / (2 * r)` balls about them are pairwise disjoint.
  set m := ⌊L / (2 * r)⌋₊
  set c : ℕ → E := fun j => x + ((j : ℝ) * r / L) • (y - x)
  have hsub : ∀ j ∈ Finset.range (m + 1), ball (c j) (r / 2) ⊆ s := fun j hj => by
    set t := (j : ℝ) * r / L
    have ht₀ : 0 ≤ t := by positivity
    have ht : t ≤ 1 / 2 := by
      have hj : (j : ℝ) ≤ L / (2 * r) :=
        (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))).trans
          (Nat.floor_le (by positivity))
      rw [div_le_iff₀ hL]
      rw [le_div_iff₀ (by positivity)] at hj
      linarith
    exact (ball_subset_ball (by nlinarith)).trans
      (hs.ball_add_smul_sub_subset hball hy ht₀ (by linarith))
  -- The centres are `x + j • v` with `v = (r / L) • (y - x)` of norm `r`.
  have hv : ‖(r / L) • (y - x)‖ = r := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), ← dist_eq_norm]
    exact div_mul_cancel₀ r hL.ne'
  have hdisj : (Finset.range (m + 1) : Set ℕ).PairwiseDisjoint fun j => ball (c j) (r / 2) := by
    have h := (TauCeti.pairwise_disjoint_ball_add_natCast_smul x ((r / L) • (y - x))).set_pairwise
      (Finset.range (m + 1) : Set ℕ)
    intro i hi j hj hij
    simpa only [hv, c, smul_smul, mul_div_assoc] using h hi hj hij
  have hm : L / (2 * r) < m + 1 := Nat.lt_floor_add_one _
  calc ENNReal.ofReal (L * r ^ (n - 1)) * μ (ball 0 1)
      ≤ ENNReal.ofReal (2 ^ (n + 1) * ((m + 1) * (r / 2) ^ n)) * μ (ball 0 1) := by
        gcongr ENNReal.ofReal ?_ * _
        exact TauCeti.mul_pow_le_two_pow_mul_succ_mul_pow hr finrank_pos hm
    _ = 2 ^ (n + 1) * ∑ j ∈ Finset.range (m + 1), μ (ball (c j) (r / 2)) := by
        simp only [addHaar_ball μ _ (by positivity : 0 ≤ r / 2), Finset.sum_const,
          Finset.card_range, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
        push_cast
        rw [ENNReal.ofReal_add (by positivity) zero_le_one]
        simp [mul_assoc, n]
    _ = 2 ^ (n + 1) * μ (⋃ j ∈ Finset.range (m + 1), ball (c j) (r / 2)) := by
        rw [measure_biUnion_finset hdisj fun _ _ => measurableSet_ball]
    _ ≤ 2 ^ (n + 1) * μ s := by
        gcongr
        exact iUnion₂_subset hsub

open Function
open scoped Pointwise

open Bornology

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [IsAddHaarMeasure μ] {s : Set E}

/-- A convex set with nonempty interior has finite Haar measure if and only if it is bounded.
The interior hypothesis is essential: an unbounded proper subspace has zero ambient measure. -/
theorem isBounded_iff_measure_ne_top_of_convex (hs : Convex ℝ s)
    (hi : (interior s).Nonempty) : IsBounded s ↔ μ s ≠ ∞ := by
  refine ⟨fun hb ↦ hb.measure_lt_top.ne, fun hfin ↦ ?_⟩
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact (Set.toFinite s).isBounded
  obtain ⟨x, hx⟩ := hi
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  have hunit : 0 < (μ (ball (0 : E) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_ne_top
  have hcoeff : 0 < r ^ (finrank ℝ E - 1) * (μ (ball (0 : E) 1)).toReal :=
    mul_pos (pow_pos hr _) hunit
  refine (isBounded_iff_subset_closedBall x).2
    ⟨(2 ^ (finrank ℝ E + 1) * (μ s).toReal) /
      (r ^ (finrank ℝ E - 1) * (μ (ball (0 : E) 1)).toReal), fun y hy ↦ ?_⟩
  rw [mem_closedBall, le_div_iff₀ hcoeff]
  have h := ENNReal.toReal_mono (by finiteness :
      (2 : ℝ≥0∞) ^ (finrank ℝ E + 1) * μ s ≠ ∞)
    (hs.ofReal_dist_mul_pow_mul_addHaar_ball_le hr hball hy)
  simpa [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal,
    dist_nonneg, le_of_lt hr, mul_assoc] using h

end MeasureTheory.Measure
