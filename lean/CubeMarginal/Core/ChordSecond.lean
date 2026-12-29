-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.Kernel
public import CubeMarginal.Core.BaseFirst
public import CubeMarginal.Core.BaseTail
public import CubeMarginal.Core.BaseGap
public import CubeMarginal.Core.CubeTools

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

/-- Along a chord that extends inside the box the midpoint defect is at most `u + ε` at the
first point. -/
private theorem chordSecond_point {d : ℕ} {u : Vec d → ℝ} {ε r : ℝ} (hu : EvenProfile u ε r)
    {a b : Vec d} (h : ∀ s ∈ Icc (-2 : ℝ) 2, a + s • (b - a) ∈ openCube d) :
    0 ≤ midGap u a b ∧ midGap u a b ≤ u a + ε := by
  have hB (s : ℝ) (hs : s ∈ Icc (-2 : ℝ) 2) : a + s • (b - a) ∈ box d r :=
    cube_subset_box hu.one_lt (openCube_subset_cube d (h s hs))
  have ha : a ∈ box d r := by simpa using hB 0 (by norm_num)
  have hb : b ∈ box d r := by simpa using hB 1 (by norm_num)
  have hc := hB (-1) (by norm_num)
  have ho := hB (1 / 2) (by norm_num)
  have eo : a + (1 / 2 : ℝ) • (b - a) = mid (a, b) := by
    ext i; simp only [mid, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [eo] at ho
  have h1 := hu.concave.2 ha hb (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have e1 : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = mid (a, b) := by simp [mid, smul_add]
  rw [e1] at h1
  have h2 := hu.concave.2 ho hc (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)
  have e2 : (2 / 3 : ℝ) • mid (a, b) + (1 / 3 : ℝ) • (a + (-1 : ℝ) • (b - a)) = a := by
    ext i; simp only [mid, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  rw [e2] at h2
  have l1 := hu.lower _ hc
  have l2 := hu.lower _ hb
  simp only [smul_eq_mul] at h1 h2
  constructor <;> unfold midGap <;> linarith

/-- First and second moment of the midpoint defect on the random chord. -/
theorem gamma_moments (p₀ C₀ : ℝ) : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ (d : ℕ) (u : Vec d → ℝ) (ε r : ℝ) (π : Measure (Vec d × Vec d)),
      EvenProfile u ε r → ChordLaw p₀ C₀ d π → ε ≤ ε₀ →
        (∫ z, midGap u z.1 z.2 ∂π) ≤ 2 * deltaOf u ∧
        (∫ z, midGap u z.1 z.2 ^ 2 ∂π) ≤ C * ε * deltaOf u := by
  obtain ⟨ε₁, C₁, hε₁, hC₁, h₁⟩ := base_first
  obtain ⟨ε₂, C₂, hε₂, hC₂, h₂⟩ := base_exp 0 le_rfl 2
  refine ⟨min ε₁ ε₂, 4 + 8 * C₂, lt_min hε₁ hε₂, by positivity, fun d u ε r π hu hπ hε => ?_⟩
  obtain ⟨hD0, hD1, -⟩ := h₁ d u ε r hu (hε.trans (min_le_left _ _))
  have hb := h₂ d u ε r hu (hε.trans (min_le_right _ _))
  have hc := hu.continuousOn_cube
  have hbox := cube_subset_box (d := d) hu.one_lt
  have hγ : (∫ z, midGap u z.1 z.2 ∂π) ≤ 2 * deltaOf u :=
    hπ.defect_le u (hu.concave.subset ((openCube_subset_cube d).trans hbox)
      (by
        have e : openCube d = box d 1 := rfl
        have e' : box d 1 = ⋂ i : Fin d, {x : Vec d | |x i| < 1} := by ext x; simp [box]
        rw [e, e']
        refine convex_iInter fun i => ?_
        have : {x : Vec d | |x i| < 1} = (LinearMap.proj i : Vec d →ₗ[ℝ] ℝ) ⁻¹' Ioo (-1) 1 := by
          ext x; simp [abs_lt]
        rw [this]
        exact (convex_Ioo _ _).linear_preimage _)) hu.boundedOnCube
  refine ⟨hγ, ?_⟩
  have iu : Integrable u (cubeProb d) := integrable_cube hc
  have i1 : Integrable (fun z : Vec d × Vec d => u z.1) π := by
    have h : Integrable u (π.map Prod.fst) := by rw [hπ.fst]; exact iu
    exact h.comp_measurable measurable_fst
  have i2 : Integrable (fun z : Vec d × Vec d => u z.2) π := by
    have h : Integrable (fun z : Vec d × Vec d => u z.1) (π.map Prod.swap) := by
      rw [hπ.symm]; exact i1
    exact h.comp_measurable measurable_swap
  have hmid : Measurable (mid : Vec d × Vec d → Vec d) := by
    unfold mid; fun_prop
  have i3 : Integrable (fun z : Vec d × Vec d => u (mid z)) π := by
    obtain ⟨M, hM, hle⟩ := hπ.mid_le
    exact ((iu.smul_measure hM).mono_measure hle).comp_measurable hmid
  have ig : Integrable (fun z : Vec d × Vec d => midGap u z.1 z.2) π :=
    i3.sub ((i1.add i2).div_const 2)
  have iq : Integrable (fun x => max (u x) 0 ^ 2) (cubeProb d) :=
    integrable_cube ((hc.sup continuousOn_const).pow 2)
  have iq' : Integrable (fun z : Vec d × Vec d => max (u z.1) 0 ^ 2) π := by
    have h : Integrable (fun x => max (u x) 0 ^ 2) (π.map Prod.fst) := by rw [hπ.fst]; exact iq
    exact h.comp_measurable measurable_fst
  have eq : (∫ z : Vec d × Vec d, max (u z.1) 0 ^ 2 ∂π) = ∫ x, max (u x) 0 ^ 2 ∂cubeProb d := by
    have h := integral_map (μ := π) (φ := (Prod.fst : Vec d × Vec d → Vec d))
      measurable_fst.aemeasurable (f := fun x => max (u x) 0 ^ 2)
      (by rw [hπ.fst]; exact iq.aestronglyMeasurable)
    rw [hπ.fst] at h
    exact h.symm
  have hp : ∀ᵐ z ∂π, midGap u z.1 z.2 ^ 2 ≤
      2 * ε * midGap u z.1 z.2 + 4 * max (u z.1) 0 ^ 2 := by
    filter_upwards [hπ.chord] with z hz
    obtain ⟨g0, g1⟩ := chordSecond_point hu hz
    have he := hu.nonneg
    rcases le_total (u z.1) ε with h | h
    · nlinarith [sq_nonneg (max (u z.1) 0), mul_nonneg g0 (by linarith : 0 ≤ ε - u z.1)]
    · rw [max_eq_left (he.trans h)]
      nlinarith [mul_nonneg he g0, mul_nonneg g0 (by linarith : 0 ≤ u z.1 - ε)]
  have h := integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _)
    ((ig.const_mul (2 * ε)).add (iq'.const_mul 4)) hp
  simp only [Pi.add_apply] at h
  rw [integral_add (ig.const_mul _) (iq'.const_mul _), integral_const_mul, integral_const_mul,
    eq] at h
  simp only [zero_mul, Real.exp_zero, mul_one] at hb
  have he := hu.nonneg
  nlinarith [mul_le_mul_of_nonneg_left hγ (by linarith : 0 ≤ 2 * ε),
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD1 hD0) hC₂.le]

end CubeMarginal
