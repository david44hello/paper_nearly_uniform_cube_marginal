/-
Copyright 2026 Tetsuya Kaji
SPDX-License-Identifier: Apache-2.0
-/
-- Adapted from https://github.com/kajitetsuya/lean-empirical-process/blob/4e877e526d31a52bf60042dcdfa171d808966210/EmpiricalProcess/Literature/DelBarrioLoubesPotential.lean
-- Apache-2.0, see NOTICE. Selected declarations and module form.
module

public import LogConcaveEntropy278.Prerequisites

/-!
# del Barrio and Loubes (2019): Couplings and Kantorovich dual feasibility

Selected declarations from `EmpiricalProcess.Literature.DelBarrioLoubesPotential`.
-/

@[expose] public section

namespace EmpiricalProcess.DelBarrioLoubes

open _root_.MeasureTheory Filter Set
open scoped Topology ENNReal InnerProductSpace RealInnerProductSpace

section Duality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- `π` is a coupling of `P` and `Q`: its marginals are `P` and `Q`. -/
structure IsCoupling (π : Measure (E × E)) (P Q : Measure E) : Prop where
  map_fst : π.map Prod.fst = P
  map_snd : π.map Prod.snd = Q

/-- Dual feasibility for the quadratic transport problem (the set `Φ` of p. 930):
`φ ∈ L¹(P)`, `ψ ∈ L¹(Q)` and `⟪x, y⟫ ≤ φ x + ψ y` for `x` in a set of full `P`-measure and `y`
in a set of full `Q`-measure. -/
structure IsQuadDualFeasible (P Q : Measure E) (φ ψ : E → ℝ) : Prop where
  integrable_left : Integrable φ P
  integrable_right : Integrable ψ Q
  le_add : ∃ SP SQ : Set E, P SPᶜ = 0 ∧ Q SQᶜ = 0 ∧ ∀ x ∈ SP, ∀ y ∈ SQ, ⟪x, y⟫ ≤ φ x + ψ y

/-- The dual objective `J(φ, ψ) = ∫ φ dP + ∫ ψ dQ` of display (1), p. 930. -/
noncomputable def quadDualValue (P Q : Measure E) (φ ψ : E → ℝ) : ℝ :=
  ∫ x, φ x ∂P + ∫ y, ψ y ∂Q

/-- **Kantorovich duality with attainment** for the quadratic cost (display (2), p. 930):
some coupling `π` of `P` and `Q` and some dual-feasible pair `(φ, ψ)` satisfy
`J(φ, ψ) = ∫ ⟪x, y⟫ dπ(x, y)`. -/
def QuadKantorovichDuality (P Q : Measure E) : Prop :=
  ∃ (π : Measure (E × E)) (φ ψ : E → ℝ), IsCoupling π P Q ∧
    Integrable (fun z : E × E => ⟪z.1, z.2⟫) π ∧ IsQuadDualFeasible P Q φ ψ ∧
      quadDualValue P Q φ ψ = ∫ z, ⟪z.1, z.2⟫ ∂π

variable {P Q : Measure E} {π : Measure (E × E)} {φ ψ : E → ℝ}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem IsCoupling.integral_fst (hπ : IsCoupling π P Q) (hφ : Integrable φ P) :
    Integrable (fun z : E × E => φ z.1) π ∧ ∫ z, φ z.1 ∂π = ∫ x, φ x ∂P := by
  rw [← hπ.map_fst] at hφ ⊢
  exact ⟨hφ.comp_measurable measurable_fst,
    (integral_map measurable_fst.aemeasurable hφ.aestronglyMeasurable).symm⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem IsCoupling.integral_snd (hπ : IsCoupling π P Q) (hψ : Integrable ψ Q) :
    Integrable (fun z : E × E => ψ z.2) π ∧ ∫ z, ψ z.2 ∂π = ∫ y, ψ y ∂Q := by
  rw [← hπ.map_snd] at hψ ⊢
  exact ⟨hψ.comp_measurable measurable_snd,
    (integral_map measurable_snd.aemeasurable hψ.aestronglyMeasurable).symm⟩

/-- The value of a feasible pair as an integral against a coupling. -/
theorem IsQuadDualFeasible.quadDualValue_eq (hf : IsQuadDualFeasible P Q φ ψ)
    (hπ : IsCoupling π P Q) :
    quadDualValue P Q φ ψ = ∫ z, (φ z.1 + ψ z.2) ∂π := by
  obtain ⟨h1, e1⟩ := hπ.integral_fst hf.integrable_left
  obtain ⟨h2, e2⟩ := hπ.integral_snd hf.integrable_right
  rw [quadDualValue, integral_add h1 h2, e1, e2]

/-- The half squared norm `‖y‖² / 2`, the optimal potential for transporting a law to itself. -/
noncomputable def halfSqNorm (y : E) : ℝ := ‖y‖ ^ 2 / 2

omit [MeasurableSpace E] in
theorem convexOn_halfSqNorm (s : Set E) (hs : Convex ℝ s) : ConvexOn ℝ s halfSqNorm := by
  have h := ((convexOn_norm hs).pow (fun _ _ => norm_nonneg _) 2).smul
    (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  refine h.congr fun y _ => ?_
  simp only [halfSqNorm, Pi.pow_apply, smul_eq_mul]
  ring

end Duality

end EmpiricalProcess.DelBarrioLoubes
