/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
-- Adapted from https://github.com/kajitetsuya/lean-empirical-process/blob/4e877e526d31a52bf60042dcdfa171d808966210/EmpiricalProcess/Literature/DelBarrioLoubesPlanStability.lean
-- Apache-2.0, see NOTICE. Selected declarations and module form.
module

public import CubeMarginal.External.Duality.DelBarrioLoubesGradientStability

/-!
# Stability of optimal plans for the quadratic cost

Selected lemma `IsCoupling.isProbabilityMeasure_of_fst` from
`EmpiricalProcess.Literature.DelBarrioLoubesPlanStability`.
-/

@[expose] public section

namespace EmpiricalProcess.DelBarrioLoubes

open _root_.MeasureTheory Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem IsCoupling.isProbabilityMeasure_of_fst {π : Measure (E × E)} {Q P : Measure E}
    [IsProbabilityMeasure Q] (h : IsCoupling π Q P) : IsProbabilityMeasure π := by
  constructor
  have := congrArg (fun m : Measure E => m univ) h.map_fst
  rw [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ] at this
  rw [this]
  exact measure_univ

end EmpiricalProcess.DelBarrioLoubes
