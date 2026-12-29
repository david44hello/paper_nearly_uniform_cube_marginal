-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Deficit
public import LogConcaveEntropy278.Blocks
public import LogConcaveEntropy278.Moments
public import LogConcaveEntropy278.Width
public import LogConcaveEntropy278.ConvexLift

@[expose] public section
noncomputable section

open MeasureTheory Filter LogConcaveEntropy278.Affine
open scoped Topology

namespace LogConcaveEntropy278.Cube

variable {n k : ℕ} {r : Vec n → ℝ} {f : Vec n → ℝ} {M : ℝ}

theorem det_jointCov (hk : 1 ≤ k) (hK : IsCompact (region r k)) :
    (jointCov (joint r k)).det = (cov (horizontal r k)).det * ((widthSq r k)^k / 3^k) := by
  rw [jointCov_joint hk hK, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow]

/-- Exact cancellation of the dimensional terms from the vertical cube.
The horizontal covariance is centered even for asymmetric sections. -/
theorem jointGap_eq (hk : 1 ≤ k) (hK : IsCompact (region r k))
    (hV : 0 < (volume.prod volume).real (region r k)) (hd : (cov (horizontal r k)).det ≠ 0)
    (hw : widthSq r k ^ k ≠ 0) :
    jointGap (joint r k) =
      2 * Real.log (mass r k) - (n:ℝ) * Real.log 12 -
      Real.log (cov (horizontal r k)).det - Real.log (widthSq r k ^ k) := by
  have h12 : Real.log 12 = 2 * Real.log 2 + Real.log 3 := by
    rw [show (12:ℝ) = 2^2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  have he : entropy (volume.prod volume) (joint r k) =
      Real.log ((volume.prod volume).real (region r k)) := entropy_uniform hK.measurableSet hV
  rw [jointGap, gap, he, volume_region hK, det_jointCov hk hK,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Nat.cast_add,
    Real.log_mul (by positivity) (mass_pos hK hV).ne', Real.log_pow,
    Real.log_mul hd (div_ne_zero hw (by positivity)), Real.log_div hw (by positivity),
    Real.log_pow, Real.log_pow, h12]
  ring

/-- Fradelizi–Marín Sola cube limit for bounded densities whose lifted regions are
eventually compact and of positive volume. The conclusion does not require symmetry. -/
theorem BoundedLaw.tendsto_jointGap (hf : BoundedLaw f M) (h2 : FiniteSecondMoments f)
    (hK : ∀ᶠ k : ℕ in atTop, IsCompact (region (roof f M k) k) ∧
      0 < (volume.prod volume).real (region (roof f M k) k)) :
    Tendsto (fun k => jointGap (joint (roof f M k) k)) atTop (𝓝 (cubeGap f)) := by
  have hd := hf.tendsto_cov_det h2
  have hw := hf.tendsto_widthSq_pow
  have hdet := (cov_posDef hf.toLaw h2).det_pos
  have ht := ((((hf.tendsto_mass.log (one_div_pos.mpr hf.pos).ne').const_mul 2).sub_const
    ((n:ℝ) * Real.log 12)).sub (hd.log hdet.ne')).sub (hw.log (Real.exp_pos _).ne')
  have he : 2 * Real.log (1 / M) - (n:ℝ) * Real.log 12 - Real.log (cov f).det -
      Real.log (Real.exp (-2 * (Real.log M + entropy volume f))) = cubeGap f := by
    rw [one_div, Real.log_inv, Real.log_exp, cubeGap, gap, Fintype.card_fin]
    ring
  rw [he] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hK, hd.eventually (lt_mem_nhds hdet),
    hw.eventually (lt_mem_nhds (Real.exp_pos _))] with k hk h hkdet hkw
  exact (jointGap_eq hk h.1 h.2 hkdet.ne' hkw.ne').symm

/-- Lift an upper-semicontinuous log-concave density into uniform convex bodies.
The potential is log M − log f on the positive set. The choice M = max f gives
minimum zero. We allow the horizontal mean to move with the dimension. -/
theorem tendsto_gap (hf : Law volume f) (hu : UpperSemicontinuous f)
    (hc : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x)))
    (hM : 0 < M) (hbound : ∀ x, f x ≤ M) (h2 : FiniteSecondMoments f) :
    Tendsto (fun k => jointGap (joint (roof f M k) k)) atTop (𝓝 (cubeGap f)) := by
  have hf' : BoundedLaw f M := ⟨hf, hu.measurable, hM, hbound⟩
  exact hf'.tendsto_jointGap h2
    ((eventually_region_roof_body hf hu hc hM hbound).mono fun _ h => ⟨h.1, h.2.2⟩)

end LogConcaveEntropy278.Cube
