/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
-- Adapted from TauCeti 8da081f38942, module TauCeti.Analysis.Convex.Recession.Constant.
-- Selected declarations and adjusted imports for Lean 4.37.1. See NOTICE.

public import Mathlib.Analysis.Convex.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Instances.EReal.Lemmas

public section

noncomputable section

open Filter Set
open scoped Topology

namespace TauCeti

/-- The *recession constant* `U'(∞) = lim_{s → ∞} U(s) / s` of a function `U : ℝ → ℝ`, as an
extended real. It is defined as the upper limit of `U(s) / s`, so it exists for every `U`; for `U`
convex on `[0, ∞)` it is a genuine limit (`ConvexOn.tendsto_div_recessionConstant`). -/
def recessionConstant (U : ℝ → ℝ) : EReal :=
  limsup (fun s : ℝ ↦ ((U s / s : ℝ) : EReal)) atTop

/-- If `U(s) / s` tends to `L` as `s → ∞`, then `L` is the recession constant of `U`. -/
theorem recessionConstant_eq_of_tendsto {U : ℝ → ℝ} {L : EReal}
    (h : Tendsto (fun s : ℝ ↦ ((U s / s : ℝ) : EReal)) atTop (𝓝 L)) :
    recessionConstant U = L :=
  h.limsup_eq

/-- The recession constant of `r ↦ r log r` is `⊤`: its slopes `log s` are unbounded. -/
theorem recessionConstant_mul_log : recessionConstant (fun r ↦ r * Real.log r) = ⊤ := by
  refine recessionConstant_eq_of_tendsto <|
    (EReal.tendsto_coe_atTop.comp Real.tendsto_log_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  simp [mul_div_cancel_left₀ _ hs.ne']

end TauCeti

open TauCeti

