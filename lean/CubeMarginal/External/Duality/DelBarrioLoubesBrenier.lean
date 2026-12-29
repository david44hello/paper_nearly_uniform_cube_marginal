/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
-- Adapted from https://github.com/kajitetsuya/lean-empirical-process/blob/4e877e526d31a52bf60042dcdfa171d808966210/EmpiricalProcess/Literature/DelBarrioLoubesBrenier.lean
-- Apache-2.0, see NOTICE. Selected declarations and module form.
module

public import CubeMarginal.External.Duality.DelBarrioLoubesPlanStability
public import CubeMarginal.External.Duality.DelBarrioLoubesRockafellar

/-!
# Basic coupling lemmas for quadratic optimal transport

Selected lemmas `isCoupling_prod` and `quadTransportCost_le` from
`EmpiricalProcess.Literature.DelBarrioLoubesBrenier`.
-/

@[expose] public section

namespace EmpiricalProcess.DelBarrioLoubes

open _root_.MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem isCoupling_prod (P Q : Measure E) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsCoupling (P.prod Q) P Q :=
  ⟨by rw [Measure.map_fst_prod, measure_univ, one_smul],
    by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩

omit [InnerProductSpace ℝ E] in
theorem quadTransportCost_le {π : Measure (E × E)} {P Q : Measure E} (hπ : IsCoupling π P Q) :
    quadTransportCost P Q ≤ quadPlanCost π :=
  iInf₂_le (f := fun π (_ : IsCoupling π P Q) => quadPlanCost π) π hπ

end EmpiricalProcess.DelBarrioLoubes
