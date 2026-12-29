/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
-- Adapted from TauCeti 8da081f38942, module TauCeti.Data.EReal.Operations.
-- Selected declarations and adjusted imports for Lean 4.37.1. See NOTICE.

public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.EReal.Inv

public section

open scoped ENNReal

namespace EReal

/-- A real subtrahend can be moved across an equation in `EReal`, for all extended-real `x` and
`y`: this is `sub_eq_iff_eq_add` for `EReal`, with no finiteness hypothesis. -/
theorem sub_coe_eq_iff_eq_add_coe {x y : EReal} {a : ℝ} :
    x - (a : EReal) = y ↔ x = y + (a : EReal) :=
  ⟨fun h => by rw [← h, sub_add_cancel], fun h => by rw [h, add_sub_cancel_right]⟩

end EReal

end
