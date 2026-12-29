-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.CubeTools
public import CubeMarginal.Core.TvBasic

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise

namespace CubeMarginal

/-! # Basic facts about convex bodies -/

theorem ConvexBody.affine_image {m n : ℕ} {B : Set (Vec m)} (h : ConvexBody B)
    (T : Vec m ≃ₗ[ℝ] Vec n) (c : Vec n) : ConvexBody ((fun y => T y + c) '' B) := by
  let L : Vec m ≃L[ℝ] Vec n := T.toContinuousLinearEquiv
  let H : Vec m ≃ₜ Vec n := L.toHomeomorph.trans (Homeomorph.addRight c)
  have e : (fun y => T y + c) = H := rfl
  have e2 : (fun y => T y + c) '' B = (fun y => y + c) '' (T '' B) := by rw [image_image]
  refine ⟨?_, ?_, ?_⟩
  · rw [e]; exact h.compact.image H.continuous
  · rw [e2]
    have := (h.convex.linear_image T.toLinearMap).translate c
    simpa [add_comm] using this
  · rw [e, ← H.image_interior]; exact h.interior_nonempty.image _

theorem convexBody_cube (n : ℕ) : ConvexBody (cube n) := by
  refine ⟨isCompact_cube n, ?_, ⟨0, ?_⟩⟩
  · rw [cube_eq_local]; exact (CubeLocal.cube_body n).convex
  · refine mem_interior.mpr ⟨box n 1, fun x hx i => (hx i).le, isOpen_box n 1, fun i => by simp⟩

theorem boxDist_le_one {m : ℕ} {B : Set (Vec m)} (h : ConvexBody B) : boxDist B ≤ 1 := by
  have hb : BddBelow (range fun T : Vec m ≃ₗ[ℝ] Vec m =>
      tv (unif B) (unif ((fun x => T x + mean (unif B)) '' cube m))) :=
    ⟨0, by rintro _ ⟨T, rfl⟩; exact tv_nonneg _ _⟩
  exact (ciInf_le hb (LinearEquiv.refl ℝ _)).trans
    (tv_unif_le_one h ((convexBody_cube m).affine_image _ _))

/-- A linear change and a shear keep a family of moving bodies. -/
theorem MovingBody.adjust {d m : ℕ} {r : ℝ} {F : Vec d → Set (Vec m)} (h : MovingBody r F)
    (A : Vec m ≃ₗ[ℝ] Vec m) (L : Vec d →ₗ[ℝ] Vec m) : MovingBody r (adjust A L F) := by
  refine ⟨fun x hx => ?_, ?_, fun x hx y => ?_⟩
  · simpa only [CubeMarginal.adjust, sub_eq_add_neg] using (h.body x hx).affine_image A (-L x)
  · rintro a ha b hb t ht _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    refine ⟨(1 - t) • y + t • z, h.moving a ha b hb t ht y hy z hz, ?_⟩
    simp only [map_add, map_smul, smul_sub]
    abel
  · constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨-z, (h.symm x hx z).mp hz, ?_⟩
      change A (-z) - L (-x) = -(A z - L x)
      rw [map_neg, map_neg]
      abel
    · rintro ⟨z, hz, he⟩
      refine ⟨-z, (h.symm x hx (-z)).mpr (by simpa using hz), ?_⟩
      change A z - L (-x) = -y at he
      change A (-z) - L x = y
      rw [map_neg] at he
      rw [map_neg]
      calc
        -A z - L x = -(A z - -L x) := by abel
        _ = y := by rw [he, neg_neg]

theorem volume_adjust {d m : ℕ} (F : Vec d → Set (Vec m)) (A : Vec m ≃ₗ[ℝ] Vec m)
    (L : Vec d →ₗ[ℝ] Vec m) (x : Vec d) :
    volume.real (adjust A L F x) = |LinearMap.det A.toLinearMap| * volume.real (F x) := by
  have h1 : adjust A L F x = (fun y => y + -L x) '' (A '' F x) := by
    rw [image_image]; simp only [CubeMarginal.adjust, sub_eq_add_neg]
  have h2 := Measure.addHaar_image_linearMap (volume : Measure (Vec m)) A.toLinearMap (F x)
  have h3 : volume (A '' F x) = ENNReal.ofReal |LinearMap.det A.toLinearMap| * volume (F x) := h2
  rw [h1, image_add_right, Measure.real, measure_preimage_add_right, h3, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  rfl

/-- The skewness is invariant under invertible affine maps. -/
theorem skew_image (T : Vec 2 ≃ₗ[ℝ] Vec 2) (c : Vec 2) (B : Set (Vec 2)) :
    skew ((fun y => T y + c) '' B) = skew B := by
  have e : (1 / 2 : ℝ) • ((fun y => T y + c) '' B - (fun y => T y + c) '' B) =
      T '' ((1 / 2 : ℝ) • (B - B)) := by
    ext z
    simp only [mem_smul_set, Set.mem_sub, mem_image]
    constructor
    · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
      exact ⟨(1 / 2 : ℝ) • (a - b), ⟨a - b, ⟨a, ha, b, hb, rfl⟩, rfl⟩, by
        rw [map_smul, map_sub, add_sub_add_right_eq_sub]⟩
    · rintro ⟨_, ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩, rfl⟩
      exact ⟨T a - T b, ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, add_sub_add_right_eq_sub _ _ _⟩, by rw [map_smul, map_sub]⟩
  have hv (s : Set (Vec 2)) : volume.real (T '' s) = |LinearMap.det T.toLinearMap| * volume.real s := by
    have h := Measure.addHaar_image_linearMap (volume : Measure (Vec 2)) T.toLinearMap s
    have h' : volume (T '' s) = ENNReal.ofReal |LinearMap.det T.toLinearMap| * volume s := h
    simp only [Measure.real, h', ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  have hB : volume.real ((fun y => T y + c) '' B) = volume.real (T '' B) := by
    have : (fun y => T y + c) '' B = (fun y => y + c) '' (T '' B) := by rw [image_image]
    rw [this, image_add_right, Measure.real, measure_preimage_add_right, Measure.real]
  have hdet : |LinearMap.det T.toLinearMap| ≠ 0 :=
    abs_ne_zero.mpr (LinearEquiv.isUnit_det' T).ne_zero
  rw [skew, skew, e, hv, hB, hv, mul_div_mul_left _ _ hdet]

end CubeMarginal
