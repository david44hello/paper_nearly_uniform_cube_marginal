-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic

@[expose] public section
noncomputable section
open Matrix

namespace CubeMarginal

variable {k : ℕ}

open scoped Matrix.Norms.L2Operator in
private lemma matrixLogContinuous_on_selfAdjoint_units :
    ContinuousOn (matLog (k := k)) {A | IsSelfAdjoint A ∧ IsUnit A} := by
  exact CFC.continuousOn_log (A := Mat k)

/-- Continuity of the logarithm on positive definite matrices. -/
theorem matLog_continuousOn : ContinuousOn (matLog (k := k)) {A | A.PosDef} := by
  refine (matrixLogContinuous_on_selfAdjoint_units (k := k)).mono ?_
  intro A hA
  change A.PosDef at hA
  exact ⟨hA.isHermitian.isSelfAdjoint, hA.isUnit⟩

end CubeMarginal
