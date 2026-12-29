-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeLocal.Proofs.Face.Base

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace CubeMarginal

/-! # Basic facts about the cube -/

theorem cube_eq_local (d : ℕ) : cube d = CubeLocal.cube d := by
  ext x
  simp only [CubeLocal.cube, cube, mem_Icc, mem_setOf_eq, Pi.le_def, abs_le]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun ⟨h1, h2⟩ i => ⟨h1 i, h2 i⟩⟩

theorem cubeProb_eq_local (d : ℕ) : cubeProb d = CubeLocal.Face.μ d := by
  rw [CubeLocal.Face.μ_eq, cubeProb, ← ENNReal.inv_pow, cube_eq_local]

instance cubeProb_isProbability (d : ℕ) : IsProbabilityMeasure (cubeProb d) := by
  rw [cubeProb_eq_local]; infer_instance

theorem isCompact_cube (d : ℕ) : IsCompact (cube d) := by
  rw [cube_eq_local]; exact (CubeLocal.cube_body d).compact

theorem ae_mem_cube (d : ℕ) : ∀ᵐ x ∂cubeProb d, x ∈ cube d := by
  rw [cubeProb_eq_local, cube_eq_local]; exact CubeLocal.Face.ae_cube d

theorem isOpen_box (d : ℕ) (r : ℝ) : IsOpen (box d r) := by
  have h : box d r = ⋂ i : Fin d, {x : Vec d | |x i| < r} := by ext x; simp [box]
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_lt (continuous_apply i).abs continuous_const

theorem cube_subset_box {d : ℕ} {r : ℝ} (hr : 1 < r) : cube d ⊆ box d r :=
  fun _ hx i => (hx i).trans_lt hr

theorem openCube_subset_cube (d : ℕ) : openCube d ⊆ cube d := fun _ hx i => (hx i).le

/-- A function that is continuous on the closed cube is integrable. -/
theorem integrable_cube {d : ℕ} {f : Vec d → ℝ} (h : ContinuousOn f (cube d)) :
    Integrable f (cubeProb d) :=
  (h.integrableOn_compact (μ := volume) (isCompact_cube d)).smul_measure (by simp)

theorem EvenProfile.continuousOn {d : ℕ} {u : Vec d → ℝ} {ε r : ℝ} (h : EvenProfile u ε r) :
    ContinuousOn u (box d r) := h.concave.continuousOn (isOpen_box d r)

theorem EvenProfile.continuousOn_cube {d : ℕ} {u : Vec d → ℝ} {ε r : ℝ}
    (h : EvenProfile u ε r) : ContinuousOn u (cube d) :=
  h.continuousOn.mono (cube_subset_box h.one_lt)

/-- An even concave function is largest at the origin. -/
theorem EvenProfile.le_zero {d : ℕ} {u : Vec d → ℝ} {ε r : ℝ} (h : EvenProfile u ε r)
    {x : Vec d} (hx : x ∈ box d r) : u x ≤ u 0 := by
  have hneg : -x ∈ box d r := fun i => by simpa only [Pi.neg_apply, abs_neg] using hx i
  have hmid := h.concave.2 hx hneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hzero : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • -x = 0 := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]
    ring
  rw [hzero, h.even x hx] at hmid
  simp only [smul_eq_mul] at hmid
  linarith

theorem EvenProfile.boundedOnCube {d : ℕ} {u : Vec d → ℝ} {ε r : ℝ} (h : EvenProfile u ε r) :
    BoundedOnCube u := by
  refine ⟨max (u 0) ε, fun x hx => abs_le.mpr ?_⟩
  have hb := cube_subset_box h.one_lt (openCube_subset_cube d hx)
  exact ⟨(neg_le_neg (le_max_right _ _)).trans (h.lower x hb),
    (h.le_zero hb).trans (le_max_left _ _)⟩

end CubeMarginal
