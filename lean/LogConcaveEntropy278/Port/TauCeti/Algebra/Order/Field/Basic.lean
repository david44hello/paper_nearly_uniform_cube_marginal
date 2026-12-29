/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module TauCeti.Algebra.Order.Field.Basic. Shortened: declarations that are not needed here are left out.
module
-- Adapted imports and extracted declarations for Lean 4.37.1. See NOTICE.

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Tactic.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

public section

namespace TauCeti

/-- The inequality behind the volume bound for a convex set containing a ball and a point: if
`L / (2 r) < m + 1` then `L * r ^ (n - 1) ≤ 2 ^ (n + 1) * ((m + 1) * (r / 2) ^ n)`. -/
theorem mul_pow_le_two_pow_mul_succ_mul_pow {α : Type*} [Field α] [LinearOrder α]
    [IsStrictOrderedRing α] {L r : α} {m n : ℕ} (hr : 0 < r) (hn : 1 ≤ n)
    (hm : L / (2 * r) < m + 1) :
    L * r ^ (n - 1) ≤ 2 ^ (n + 1) * ((m + 1) * (r / 2) ^ n) := by
  have hrn : r ^ n = r * r ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
  have h2 : (2 : α) ^ (n + 1) * (r / 2) ^ n = 2 * r ^ n := by
    rw [div_pow, pow_succ]
    field_simp
  rw [div_lt_iff₀ (by positivity)] at hm
  calc L * r ^ (n - 1) ≤ (m + 1) * (2 * r) * r ^ (n - 1) := by gcongr
    _ = 2 ^ (n + 1) * ((m + 1) * (r / 2) ^ n) := by
      rw [mul_left_comm (2 ^ (n + 1) : α), h2, hrn]
      ring

end TauCeti
