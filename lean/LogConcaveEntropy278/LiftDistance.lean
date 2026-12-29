-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.CubeLimit
public import LogConcaveEntropy278.Distance

@[expose] public section
noncomputable section
open MeasureTheory Set Filter LogConcaveEntropy278.Affine
open scoped Topology

namespace LogConcaveEntropy278.Cube

variable {n k : ℕ} {f : Vec n → ℝ} {M : ℝ} {r : Vec n → ℝ}

theorem sections (hk : k ≠ 0) (r : Vec n → ℝ) :
    HasCubeSections volume (region r k) (fun x => max (r x) 0) := by
  refine ae_of_all _ fun x => ⟨le_max_right _ _, ?_⟩
  dsimp only
  rcases le_or_gt 0 (r x) with h | h
  · left
    rw [max_eq_left h]
    rfl
  · refine Or.inr ⟨eq_empty_of_forall_notMem fun y hy => ?_, max_eq_right h.le⟩
    exact h.not_ge ((abs_nonneg _).trans (hy ⟨0, Nat.pos_of_ne_zero hk⟩))

theorem marginal_eq (hK : IsCompact (region r k)) :
    marginal volume (joint r k) = horizontal r k := funext (integral_joint hK)

/-- Exact total variation against a vertical rescaling of any prescribed base. -/
theorem exists_equal_volume_reference (hk : 1 ≤ k) (hK : IsCompact (region r k))
    (hV : 0 < (volume.prod volume).real (region r k)) {P : Set (Vec n)}
    (hp : MeasurableSet P) (hP : 0 < volume.real P) :
    ∃ b : ℝ, 0 < b ∧ b ^ k * volume.real P = mass r k ∧
      (volume.prod volume).real (region r k) = (volume.prod volume).real (P ×ˢ box k b) ∧
      tv (volume.prod volume) (joint r k) (uniform (volume.prod volume) (P ×ˢ box k b)) =
      tv volume (horizontal r k) (uniform volume P) :=
  exists_tv_uniform_cube_lift (sections (by omega : k ≠ 0) r) (by omega)
    hK.measurableSet (mass_pos hK hV) hp hP

/-- The projection retains at least the unnormalized mass M times the section weight. -/
theorem BoundedLaw.tendsto_tv (hf : BoundedLaw f M) :
    Tendsto (fun k => tv volume (horizontal (roof f M k) k) f) atTop (𝓝 0) := by
  let u := fun (k : ℕ) (x : Vec n) => M * weight (roof f M k) k x
  have hbound : ∀ᶠ k : ℕ in atTop, ∀ᵐ x, 0 ≤ u k x ∧ u k x ≤ f x := by
    filter_upwards [eventually_ge_atTop 1] with k hk
    refine ae_of_all _ fun x => ⟨mul_nonneg hf.pos.le (BoundedLaw.weight_nonneg _ _ _), ?_⟩
    exact (le_div_iff₀' hf.pos).mp (hf.weight_le hk x)
  have hmass : Tendsto (fun k => ∫ x, u k x) atTop (𝓝 1) := by
    have h := hf.tendsto_mass.const_mul M
    rw [mul_one_div_cancel hf.pos.ne'] at h
    simpa only [u, integral_const_mul, mass] using h
  refine (tendsto_tv_normalize hf.mass hbound hmass).congr (fun k => ?_)
  simp only [u, integral_const_mul, mul_div_mul_left _ _ hf.pos.ne']
  rfl

theorem BoundedLaw.tendsto_distance (hf : BoundedLaw f M)
    {A : Set (Set (Vec n))} (hA : References volume A) :
    Tendsto (fun k => distance volume A (horizontal (roof f M k) k)) atTop
      (𝓝 (distance volume A f)) := by
  refine LogConcaveEntropy278.tendsto_distance hA hf.integrable ?_ hf.tendsto_tv
  filter_upwards [hf.eventually_mass_pos] with k hk
  have hi : Integrable (weight (roof f M k) k) := Integrable.of_integral_ne_zero hk.ne'
  exact hi.div_const _

theorem distance_products_eq {A : Set (Set (Vec n))} (hA : References volume A)
    {C : Set (Set (Vec k))} (hC : References volume C)
    (hcube : ∀ b : ℝ, 0 < b → box k b ∈ C) (hk : 1 ≤ k)
    (hK : IsCompact (region r k)) (hV : 0 < (volume.prod volume).real (region r k)) :
    distance (volume.prod volume) (products A C) (joint r k) =
      distance volume A (horizontal r k) := by
  rw [← marginal_eq hK]
  exact distance_lift_products hA hC hcube (sections (by omega : k ≠ 0) r) (by omega)
    hK.measurableSet hV

/-- The exact limit of restricted distances holds for any base family of uniform
laws, with an arbitrary family of vertical product factors containing the cubes. -/
theorem tendsto_distance_products (hf : BoundedLaw f M) (hu : UpperSemicontinuous f)
    (hc : ConcaveOn ℝ {x | 0 < f x} (fun x => Real.log (f x)))
    {A : Set (Set (Vec n))} (hA : References volume A)
    {C : ∀ k, Set (Set (Vec k))} (hC : ∀ k, References volume (C k))
    (hcube : ∀ k, ∀ b : ℝ, 0 < b → box k b ∈ C k) :
    Tendsto (fun k => distance (volume.prod volume) (products A (C k))
      (joint (roof f M k) k)) atTop (𝓝 (distance volume A f)) := by
  refine (hf.tendsto_distance hA).congr' ?_
  filter_upwards [eventually_ge_atTop 1, eventually_region_roof_body hf.toLaw hu hc hf.pos hf.bound]
    with k hk hK
  exact (distance_products_eq hA (hC k) (hcube k) hk hK.1 hK.2.2).symm

end LogConcaveEntropy278.Cube
