-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Peak
public import LogConcaveEntropy278.Tail
public import LogConcaveEntropy278.Finiteness
public import LogConcaveEntropy278.LiftDistance

@[expose] public section
noncomputable section

open MeasureTheory Filter LogConcaveEntropy278.Affine
open scoped Topology

namespace LogConcaveEntropy278

/-- A representative of a log-concave density. No centering or symmetry conditions. -/
structure LogLaw {n : ℕ} (f : Vec n → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ f x
  mass : (∫ x, f x) = 1
  upper : UpperSemicontinuous f
  concave : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x))

namespace LogLaw

variable {n : ℕ} {f : Vec n → ℝ}

theorem mode (hf : LogLaw f) : ∃ z, 0 < f z ∧ ∀ x, f x ≤ f z :=
  exists_mode hf.nonneg hf.mass hf.upper hf.concave

theorem moments (hf : LogLaw f) : FiniteSecondMoments f := by
  obtain ⟨z,hz,hbound⟩ := hf.mode
  refine finiteSecondMoments_of_mode hf.nonneg hf.mass hf.upper hf.concave hz hbound ?_
  exact compact_superlevel hf.nonneg hf.mass hf.upper hf.concave (by positivity)

theorem law (hf : LogLaw f) : Law volume f := by
  obtain ⟨_,_,hb⟩ := hf.mode
  exact law_of_bounded_finiteSecondMoments hf.nonneg hf.mass hb hf.moments

theorem positive_covariance (hf : LogLaw f) : (cov f).PosDef := cov_posDef hf.law hf.moments

theorem gaussian_bound (hf : LogLaw f) :
    entropy volume f ≤ gaussianEntropy n + Real.log (cov f).det / 2 :=
  entropy_le_gaussian hf.law hf.moments

theorem affine (hf : LogLaw f) (A : Vec n ≃ₗ[ℝ] Vec n) (b : Vec n) :
    entropy volume (transform A b f) = entropy volume f + Real.log |(A : Vec n →ₗ[ℝ] Vec n).det| ∧
      cov (transform A b f) = mat A * cov f * (mat A).transpose ∧
      cubeGap (transform A b f) = cubeGap f :=
  ⟨entropy_transform A b hf.law, cov_transform A b hf.law hf.moments,
    cubeGap_affine A b hf.law hf.moments⟩

/-- The mode-centered cube lift. Each horizontal law is the actual marginal
of the uniform law once the lifted sets are bodies. The covariances in both
dimensions subtract the respective means. All limits use the full sequence. -/
theorem cube_lift (hf : LogLaw f) {z : Vec n} (hz : 0 < f z) (hb : ∀ x, f x ≤ f z) :
    let r := Cube.roof f (f z)
    (∀ᶠ k : ℕ in atTop, let K := Cube.region (r k) k
      IsCompact K ∧ Convex ℝ K ∧ 0 < (volume.prod volume).real K ∧
      marginal volume (Cube.joint (r k) k) = Cube.horizontal (r k) k) ∧
    Tendsto (fun k => tv volume (marginal volume (Cube.joint (r k) k)) f) atTop (𝓝 0) ∧
    Tendsto (fun k => (cov (Cube.horizontal (r k) k)).det) atTop (𝓝 (cov f).det) ∧
    Tendsto (fun k => jointGap (Cube.joint (r k) k)) atTop (𝓝 (cubeGap f)) := by
  have h : Cube.BoundedLaw f (f z) := ⟨hf.law, hf.upper.measurable, hz, hb⟩
  have hbody := Cube.eventually_region_roof_body hf.law hf.upper hf.concave hz hb
  refine ⟨hbody.mono (fun _ hK => ⟨hK.1,hK.2.1,hK.2.2,Cube.marginal_eq hK.1⟩),
    h.tendsto_tv.congr' ?_, h.tendsto_cov_det hf.moments,
    Cube.tendsto_gap hf.law hf.upper hf.concave hz hb hf.moments⟩
  filter_upwards [hbody] with k hK
  rw [Cube.marginal_eq hK.1]

end LogLaw
end LogConcaveEntropy278
