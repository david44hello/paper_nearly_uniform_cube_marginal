/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
-- Adapted from https://github.com/kajitetsuya/lean-empirical-process/blob/4e877e526d31a52bf60042dcdfa171d808966210/EmpiricalProcess/Literature/DelBarrioLoubesGradientStability.lean
-- Apache-2.0, see NOTICE. Selected declarations and module form.
module

public import CubeMarginal.External.Duality.DelBarrioLoubesPotential

/-!
# del Barrio and Loubes (2019): Quadratic transport cost and optimal plans

Selected definitions from `EmpiricalProcess.Literature.DelBarrioLoubesGradientStability`.
-/

@[expose] public section

namespace EmpiricalProcess.DelBarrioLoubes

open _root_.MeasureTheory
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- Quadratic cost `∫⁻ ‖x − y‖ₑ² dπ` of a transport plan. -/
noncomputable def quadPlanCost (π : Measure (E × E)) : ℝ≥0∞ :=
  ∫⁻ p, ‖p.1 - p.2‖ₑ ^ 2 ∂π

/-- The quadratic transport cost `W₂²(Q, P) = inf_π ∫ ‖x − y‖² dπ` over couplings `π` of `Q`
and `P` (first marginal `Q`, second marginal `P`). -/
noncomputable def quadTransportCost (Q P : Measure E) : ℝ≥0∞ :=
  ⨅ (π : Measure (E × E)) (_ : IsCoupling π Q P), quadPlanCost π

/-- `π` is an optimal plan from `Q` to `P` for the quadratic cost: a coupling whose cost is the
transport cost. -/
def IsQuadOptimalPlan (π : Measure (E × E)) (Q P : Measure E) : Prop :=
  IsCoupling π Q P ∧ quadPlanCost π = quadTransportCost Q P

end EmpiricalProcess.DelBarrioLoubes
