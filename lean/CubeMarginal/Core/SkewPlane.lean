-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.PlanarNear
public import CubeMarginal.Core.NearSquareSkew
public import CubeMarginal.Core.NearSquareBox
public import CubeMarginal.Core.BodyTools

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

private theorem skewPlane_size (B : Set (Vec 2)) : 0 ≤ faceSize B :=
  Finset.sum_nonneg fun p _ => div_nonneg
    (intervalIntegral.integral_nonneg (by norm_num) fun z _ => abs_nonneg _) (by norm_num)

/-- The case of a body near the square. -/
private theorem skewPlane_near (η : ℝ) (hη : 0 < η) : ∃ δ c : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 0 < c ∧
    ∀ B : Set (Vec 2), NearSquare δ B → tv (unif B) (unif (cube 2)) ≤ 2 * boxDist B →
      c * boxDist B - η * skew B ≤ bodyGap B := by
  obtain ⟨δ₁, C₁, hδ₁, hC₁, h₁⟩ := near_square_gap
  obtain ⟨δ₂, c₂, C₂, hδ₂, hc₂, hC₂, h₂⟩ := near_square_skew
  obtain ⟨δ₃, C₃, hδ₃, hC₃, h₃⟩ := near_square_box
  obtain ⟨C', Φ, -, hΦ, -⟩ := planar_odd
  set e := min η (1 / (8 * C₂)) with he
  have he0 : 0 < e := lt_min hη (by positivity)
  have he1 : e * C₂ ≤ 1 / 8 := by
    calc e * C₂ ≤ 1 / (8 * C₂) * C₂ := mul_le_mul_of_nonneg_right (min_le_right _ _) hC₂.le
      _ = 1 / 8 := by field_simp
  set c₄ := min (3 / 8) (e * c₂) with hc₄
  have hc4 : 0 < c₄ := lt_min (by norm_num) (by positivity)
  set A := (c₄ + C₁ + 1) * (2 * C₁) with hA
  have hA0 : 0 < A := by positivity
  set δ := min (min δ₁ (min δ₂ 1)) (min δ₃ (c₄ / (2 * C₃ * A))) with hδ
  have hδ0 : 0 < δ := lt_min (lt_min hδ₁ (lt_min hδ₂ one_pos)) (lt_min hδ₃ (by positivity))
  refine ⟨δ, c₄ / (2 * C₃), hδ0,
    (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)), by positivity, fun B hB htv => ?_⟩
  obtain ⟨g1, -, g3, g4⟩ := h₁ δ B hδ0.le ((min_le_left _ _).trans (min_le_left _ _)) hB
  have s1 := h₂ δ B hδ0.le ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) hB
  have b1 := h₃ δ B hδ0.le ((min_le_right _ _).trans (min_le_left _ _)) hB
  have hs : 0 ≤ skew B := (hΦ B hB.1).2.2.2.1
  have hM := skewPlane_size B
  have hK : 0 ≤ ∑ p, faceCost B p := Finset.sum_nonneg fun p _ => g1 p
  have hS : 0 ≤ ∑ i : Fin 2, |faceSlope B (i, true) - faceSlope B (i, false)| :=
    Finset.sum_nonneg fun i _ => abs_nonneg _
  set K := ∑ p, faceCost B p
  set S := ∑ i : Fin 2, |faceSlope B (i, true) - faceSlope B (i, false)|
  set M := faceSize B
  set t := boxDist B
  have hM2 : M ≤ 2 * C₁ * t := by nlinarith
  have ht : 0 ≤ t := by nlinarith
  have hδM : 0 ≤ δ * M := mul_nonneg hδ0.le hM
  have k1 : e * skew B ≤ η * skew B := mul_le_mul_of_nonneg_right (min_le_left _ _) hs
  have k2 : e * (c₂ * S - C₂ * (K + δ * M)) ≤ e * skew B := mul_le_mul_of_nonneg_left s1 he0.le
  have k3 : c₄ * K ≤ 3 / 8 * K := mul_le_mul_of_nonneg_right (min_le_left _ _) hK
  have k4 : c₄ * S ≤ e * c₂ * S := mul_le_mul_of_nonneg_right (min_le_right _ _) hS
  have k5 : e * C₂ * (K + δ * M) ≤ 1 / 8 * (K + δ * M) :=
    mul_le_mul_of_nonneg_right he1 (by positivity)
  have k6 : c₄ * (K + S) - (C₁ + 1) * (δ * M) ≤ bodyGap B + η * skew B := by nlinarith
  have k7 : t / C₃ ≤ K + S + δ * M := by rw [div_le_iff₀ hC₃]; linarith
  have k8 : c₄ * (t / C₃) ≤ c₄ * (K + S + δ * M) := mul_le_mul_of_nonneg_left k7 hc4.le
  have k9 : (c₄ + C₁ + 1) * (δ * M) ≤ c₄ / (2 * C₃) * t := by
    have hd : δ ≤ c₄ / (2 * C₃ * A) := (min_le_right _ _).trans (min_le_right _ _)
    calc (c₄ + C₁ + 1) * (δ * M) ≤ (c₄ + C₁ + 1) * (δ * (2 * C₁ * t)) := by gcongr
      _ = δ * (A * t) := by rw [hA]; ring
      _ ≤ c₄ / (2 * C₃ * A) * (A * t) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = c₄ / (2 * C₃) * t := by field_simp
  have k10 : c₄ * (t / C₃) = 2 * (c₄ / (2 * C₃) * t) := by field_simp
  linarith

/-- Lemma 10.1. -/
theorem skew_plane (η : ℝ) (hη : 0 < η) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ B : Set (Vec 2),
    ConvexBody B → c * boxDist B - η * skew B - C * skew B ^ 2 ≤ bodyGap B := by
  obtain ⟨δ, c, hδ, hδ1, hc, h⟩ := skewPlane_near η hη
  obtain ⟨⟨M, hM⟩, hn⟩ := planar_near
  obtain ⟨κ, hκ, hk⟩ := hn δ hδ hδ1
  obtain ⟨C', Φ, -, hΦ, -⟩ := planar_odd
  refine ⟨min c κ, (|M| + κ) / κ ^ 2, lt_min hc hκ, by positivity, fun B hB => ?_⟩
  have hs : 0 ≤ skew B := (hΦ B hB).2.2.2.1
  have h0 := boxDist_nonneg B
  have h1 := boxDist_le_one hB
  have hC : 0 ≤ (|M| + κ) / κ ^ 2 * skew B ^ 2 := by positivity
  have hm : min c κ * boxDist B ≤ κ := by
    calc min c κ * boxDist B ≤ κ * 1 := mul_le_mul (min_le_right _ _) h1 h0 hκ.le
      _ = κ := mul_one κ
  rcases lt_or_ge κ (skew B) with h2 | h2
  · have h3 : |M| + κ ≤ (|M| + κ) / κ ^ 2 * skew B ^ 2 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hκ.le h2.le 2) (by positivity)
    have := hM B hB
    have := le_abs_self M
    nlinarith [mul_nonneg hη.le hs]
  rcases lt_or_ge κ (bodyGap B) with h3 | h3
  · nlinarith [mul_nonneg hη.le hs]
  rcases h0.eq_or_lt with h4 | h4
  · have h5 := (boxDist_eq_zero_iff hB).mp h4.symm
    rw [bodyGap_parallelepiped h5, ← h4]
    nlinarith [mul_nonneg hη.le hs]
  obtain ⟨T, a, hN, ht⟩ := hk B hB h3 h2 h4
  rw [← boxDist_image T a hB] at ht
  have h5 := h _ hN ht
  rw [boxDist_image T a hB, skew_image, bodyGap_image T a hB] at h5
  have : min c κ * boxDist B ≤ c * boxDist B := mul_le_mul_of_nonneg_right (min_le_left _ _) h0
  linarith

end CubeMarginal
