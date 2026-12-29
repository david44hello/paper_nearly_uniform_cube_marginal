/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
-- Adapted from https://github.com/kajitetsuya/lean-empirical-process/blob/4e877e526d31a52bf60042dcdfa171d808966210/EmpiricalProcess/Literature/DelBarrioLoubesGraphical.lean
-- Apache-2.0, see NOTICE. Selected declarations and module form.
module

public import LogConcaveEntropy278.Prerequisites

/-!
# del Barrio and Loubes (2019), §2: Cyclical monotonicity of multivalued maps

Selected declaration `IsCyclicallyMonotone` from
`EmpiricalProcess.Literature.DelBarrioLoubesGraphical`.
-/

@[expose] public section

namespace EmpiricalProcess.DelBarrioLoubes

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cyclical monotonicity of a multivalued map `T : E → Set E`: along every finite cycle,
`∑ᵢ ⟪tᵢ, x_{i+1} − xᵢ⟫ ≤ 0`. -/
def IsCyclicallyMonotone (T : E → Set E) : Prop :=
  ∀ (m : ℕ) (x t : Fin (m + 1) → E), (∀ i, t i ∈ T (x i)) →
    ∑ i, ⟪t i, x (i + 1) - x i⟫ ≤ 0

end EmpiricalProcess.DelBarrioLoubes
