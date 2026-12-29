/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module TauCeti.Analysis.Normed.Module.Ball. Shortened: declarations that are not needed here are left out.
module
-- Adapted imports and extracted declarations for Lean 4.37.1. See NOTICE.

public import LogConcaveEntropy278.Prerequisites

public section

namespace TauCeti

open Metric Set
open scoped Pointwise

section Disjoint

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The balls of radius `‖v‖ / 2` about the points `x + j • v`, `j : ℕ`, are pairwise disjoint. -/
theorem pairwise_disjoint_ball_add_natCast_smul (x v : E) :
    Pairwise (Function.onFun Disjoint fun j : ℕ => ball (x + (j : ℝ) • v) (‖v‖ / 2)) := by
  intro i j hij
  refine ball_disjoint_ball ?_
  have h : (1 : ℝ) ≤ |(i : ℝ) - j| := by
    simpa only [Nat.dist_eq] using Nat.pairwise_one_le_dist hij
  have hdist : dist (x + (i : ℝ) • v) (x + (j : ℝ) • v) = |(i : ℝ) - j| * ‖v‖ := by
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs]
  rw [hdist, add_halves]
  nlinarith [norm_nonneg v]

end Disjoint

end TauCeti
