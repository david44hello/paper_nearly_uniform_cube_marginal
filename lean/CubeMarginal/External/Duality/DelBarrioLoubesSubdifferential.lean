/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
-- Adapted from https://github.com/kajitetsuya/lean-empirical-process/blob/4e877e526d31a52bf60042dcdfa171d808966210/EmpiricalProcess/Literature/DelBarrioLoubesSubdifferential.lean
-- Apache-2.0, see NOTICE. Selected declarations and module form.
module

public import CubeMarginal.External.Duality.DelBarrioLoubesGraphical
public import CubeMarginal.External.Duality.DelBarrioLoubesPotential

/-!
# del Barrio and Loubes (2019): Subdifferentials on effective domains

Selected declarations from `EmpiricalProcess.Literature.DelBarrioLoubesSubdifferential`.
-/

@[expose] public section

namespace EmpiricalProcess.DelBarrioLoubes

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Subdifferential at `x` of the function equal to `ψ` on `D` and `+∞` outside `D`. -/
def subdiffOn (D : Set E) (ψ : E → ℝ) (x : E) : Set E :=
  {s | x ∈ D ∧ ∀ z ∈ D, ψ x + ⟪s, z - x⟫ ≤ ψ z}

theorem mem_subdiffOn {D : Set E} {ψ : E → ℝ} {x s : E} :
    s ∈ subdiffOn D ψ x ↔ x ∈ D ∧ ∀ z ∈ D, ψ x + ⟪s, z - x⟫ ≤ ψ z :=
  Iff.rfl

/-- Proper, lower semicontinuous, convex function represented by its effective domain `D`
and a real function `ψ` on `D`. -/
def IsProperLSCConvex (D : Set E) (ψ : E → ℝ) : Prop :=
  D.Nonempty ∧ ConvexOn ℝ D ψ ∧ IsClosed {p : E × ℝ | p.1 ∈ D ∧ ψ p.1 ≤ p.2}

theorem isProperLSCConvex_halfSqNorm :
    IsProperLSCConvex (univ : Set E) (fun x => ‖x‖ ^ 2 / 2) := by
  refine ⟨univ_nonempty, convexOn_halfSqNorm univ convex_univ, ?_⟩
  have : {p : E × ℝ | p.1 ∈ (univ : Set E) ∧ ‖p.1‖ ^ 2 / 2 ≤ p.2} =
      {p : E × ℝ | ‖p.1‖ ^ 2 / 2 ≤ p.2} := by ext p; simp
  rw [this]
  exact isClosed_le (by fun_prop) continuous_snd

end EmpiricalProcess.DelBarrioLoubes
