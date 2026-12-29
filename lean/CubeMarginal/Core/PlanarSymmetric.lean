-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import Fibers.Plane
public import Fibers.Slide

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

private theorem planar_gap (f : Vec 2 → ℝ) : Fibers.G f = gap f := by
  simp only [Fibers.G, LogConcaveEntropy278.gap, gap, Fintype.card_fin]
  rfl

private theorem centered_mean {B : Set (Vec 2)} (hs : ∀ y ∈ B, -y ∈ B) : mean (unif B) = 0 := by
  have he (y : Vec 2) : unif B (-y) = unif B y := by
    have hiff : -y ∈ B ↔ y ∈ B := ⟨fun h => by simpa using hs _ h, hs y⟩
    by_cases h : y ∈ B
    · simp only [unif, indicator_of_mem h, indicator_of_mem (hiff.mpr h)]
    · simp only [unif, indicator_of_notMem h, indicator_of_notMem (mt hiff.mp h)]
  funext i
  have h1 := integral_neg_eq_self (fun y : Vec 2 => y i * unif B y) volume
  simp only [he, Pi.neg_apply, neg_mul, integral_neg] at h1
  change (∫ y, y i * unif B y) = 0
  linarith

/-- Planar stability for bodies that are symmetric about the origin (the companion paper on
sections, Lemma 5.2). -/
theorem planar_symmetric : ∃ c : ℝ, 0 < c ∧ ∀ B : Set (Vec 2), ConvexBody B →
    (∀ y ∈ B, -y ∈ B) → c * boxDist B ≤ bodyGap B := by
  obtain ⟨C, hC, h⟩ := Fibers.Plane.planeClaim Fibers.Slide.meckesSlide
  refine ⟨C⁻¹, inv_pos.mpr hC, fun B hB hs => ?_⟩
  obtain ⟨-, hd⟩ := h B ⟨hB.compact, hB.convex, hB.interior_nonempty⟩
    fun x => ⟨hs x, fun hx => by simpa using hs _ hx⟩
  have hG : Fibers.G (Fibers.uniform B) = bodyGap B := planar_gap _
  rw [hG] at hd
  rw [inv_mul_le_iff₀ hC]
  refine le_trans (le_of_eq ?_) hd
  rw [boxDist, centered_mean hs, Fibers.distance, iInf]
  congr 1
  ext r
  constructor
  · rintro ⟨T, rfl⟩
    refine ⟨T '' cube 2, ⟨T, rfl⟩, ?_⟩
    simp only [add_zero]
    rfl
  · rintro ⟨K, ⟨T, rfl⟩, rfl⟩
    refine ⟨T, ?_⟩
    simp only [add_zero]
    rfl

end CubeMarginal
