/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module TauCeti.Analysis.Normed.Module.Convex. Shortened: declarations that are not needed here are left out.
module
-- Adapted imports and extracted declarations for Lean 4.37.1. See NOTICE.

public import LogConcaveEntropy278.Prerequisites

public section

namespace TauCeti

open Bornology Metric Set

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- If `s` is star-convex with respect to every point of `ball x r`, then for every
`y ∈ closure s` and `0 ≤ t ≤ 1` the ball of radius `(1 - t) * r` about `x + t • (y - x)` lies in
`interior s`. -/
theorem ball_add_smul_sub_subset_interior_of_forall_starConvex {s : Set E} {x y : E} {r t : ℝ}
    (hs : ∀ w ∈ ball x r, StarConvex ℝ w s) (hy : y ∈ closure s) (ht₀ : 0 ≤ t) (ht : t ≤ 1) :
    ball (x + t • (y - x)) ((1 - t) * r) ⊆ interior s := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  intro p hp
  rw [mem_ball] at hp
  have h1t : 0 < 1 - t := sub_pos.2 ht
  set d := dist p (x + t • (y - x))
  set ε := ((1 - t) * r - d) / (2 * (1 + t))
  have hε : 0 < ε := div_pos (sub_pos.2 hp) (by linarith)
  obtain ⟨y', hy's, hyy'⟩ := Metric.mem_closure_iff.1 hy ε hε
  refine mem_interior.2 ⟨ball p ε, fun q hq => ?_, isOpen_ball, mem_ball_self hε⟩
  rw [mem_ball] at hq
  -- Express `q` as `(1 - t) • z + t • y'` with `z ∈ ball x r`.
  let z := x + (1 - t)⁻¹ • ((q - p) + (p - (x + t • (y - x))) + t • (y - y'))
  have hz : z ∈ ball x r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_inv,
      Real.norm_of_nonneg h1t.le, inv_mul_lt_iff₀ h1t]
    have hle : ‖(q - p) + (p - (x + t • (y - x))) + t • (y - y')‖ ≤
        dist q p + d + t * dist y y' := by
      refine norm_add₃_le.trans (le_of_eq ?_)
      rw [← dist_eq_norm, ← dist_eq_norm, norm_smul, Real.norm_of_nonneg ht₀, ← dist_eq_norm]
    have hε_eq : (1 + t) * ε = ((1 - t) * r - d) / 2 := by
      simp only [ε]
      field_simp
    linarith [mul_le_mul_of_nonneg_left hyy'.le ht₀]
  convert hs z hz hy's h1t.le ht₀ (by ring) using 1
  rw [smul_add, smul_smul, mul_inv_cancel₀ h1t.ne', one_smul]
  module

end TauCeti

/-- A convex set containing the ball `ball x r` and a point `y` contains the ball of radius
`(1 - t) * r` about `x + t • (y - x)` for every `0 ≤ t ≤ 1`. -/
theorem Convex.ball_add_smul_sub_subset {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : Convex ℝ s) {x y : E} {r t : ℝ} (hball : Metric.ball x r ⊆ s) (hy : y ∈ s)
    (ht₀ : 0 ≤ t) (ht : t ≤ 1) : Metric.ball (x + t • (y - x)) ((1 - t) * r) ⊆ s :=
  (TauCeti.ball_add_smul_sub_subset_interior_of_forall_starConvex
    (fun _ hz => hs.starConvex (hball hz)) (subset_closure hy) ht₀ ht).trans interior_subset
