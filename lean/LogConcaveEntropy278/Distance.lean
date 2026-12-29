-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.LiftTV

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace LogConcaveEntropy278

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {A : Set (Set X)} {B : Set (Set Y)}
  {f g : X → ℝ}

/-- A family of sets representing uniform reference laws. -/
structure References (μ : Measure X) (A : Set (Set X)) : Prop where
  nonempty : A.Nonempty
  measurable : ∀ P ∈ A, MeasurableSet P
  positive : ∀ P ∈ A, 0 < μ.real P

def distance (μ : Measure X) (A : Set (Set X)) (f : X → ℝ) : ℝ :=
  sInf ((fun P => tv μ f (uniform μ P)) '' A)

theorem distance_nonneg (hA : References μ A) (f : X → ℝ) : 0 ≤ distance μ A f := by
  refine le_csInf (hA.nonempty.image _) ?_
  rintro _ ⟨P, _, rfl⟩
  exact tv_nonneg _ _ _

theorem distance_le {P : Set X} (hP : P ∈ A) (μ : Measure X) (f : X → ℝ) :
    distance μ A f ≤ tv μ f (uniform μ P) := by
  refine csInf_le ?_ (mem_image_of_mem _ hP)
  refine ⟨0, ?_⟩
  rintro _ ⟨Q, _, rfl⟩
  exact tv_nonneg _ _ _

theorem le_distance (hA : References μ A) {b : ℝ}
    (h : ∀ P ∈ A, b ≤ tv μ f (uniform μ P)) : b ≤ distance μ A f := by
  refine le_csInf (hA.nonempty.image _) ?_
  rintro _ ⟨P, hp, rfl⟩
  exact h P hp

theorem distance_sub_le (hA : References μ A) (hf : Integrable f μ) (hg : Integrable g μ) :
    distance μ A f - distance μ A g ≤ tv μ f g := by
  rw [sub_le_comm]
  refine le_distance hA fun P hp => ?_
  rw [sub_le_iff_le_add']
  exact (distance_le hp μ f).trans (tv_triangle hf hg
    (law_uniform (hA.measurable P hp) (hA.positive P hp)).integrable)

theorem abs_distance_sub_le (hA : References μ A) (hf : Integrable f μ) (hg : Integrable g μ) :
    |distance μ A f - distance μ A g| ≤ tv μ f g := by
  refine abs_sub_le_iff.mpr ⟨distance_sub_le hA hf hg, ?_⟩
  rw [tv_comm]
  exact distance_sub_le hA hg hf

theorem tendsto_distance {ι : Type*} {l : Filter ι} {u : ι → X → ℝ}
    (hA : References μ A) (hf : Integrable f μ) (hu : ∀ᶠ i in l, Integrable (u i) μ)
    (ht : Tendsto (fun i => tv μ (u i) f) l (𝓝 0)) :
    Tendsto (fun i => distance μ A (u i)) l (𝓝 (distance μ A f)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [hu] with i hi
  rw [Real.dist_eq]
  exact abs_distance_sub_le hA hi hf

/-- Product references need not have identical vertical side lengths. -/
def products (A : Set (Set X)) (B : Set (Set Y)) : Set (Set (X × Y)) :=
  {R | ∃ P ∈ A, ∃ Q ∈ B, R = P ×ˢ Q}

theorem References.prod [SFinite ν] (hA : References μ A) (hB : References ν B) :
    References (μ.prod ν) (products A B) := by
  constructor
  · obtain ⟨P,hp⟩ := hA.nonempty
    obtain ⟨Q,hq⟩ := hB.nonempty
    exact ⟨_, P, hp, Q, hq, rfl⟩
  · rintro _ ⟨P,hp,Q,hq,rfl⟩
    exact (hA.measurable P hp).prod (hB.measurable Q hq)
  · rintro _ ⟨P,hp,Q,hq,rfl⟩
    rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
    exact mul_pos (hA.positive P hp) (hB.positive Q hq)

theorem distance_marginal_le [SFinite μ] [SFinite ν] (hA : References μ A) (hB : References ν B)
    {p : X × Y → ℝ} (hp : Integrable p (μ.prod ν)) :
    distance μ A (marginal ν p) ≤ distance (μ.prod ν) (products A B) p := by
  refine le_distance (hA.prod hB) ?_
  rintro _ ⟨P,hP,Q,hQ,rfl⟩
  exact (distance_le hP _ _).trans (tv_marginal_uniform_le hp
    (hA.measurable P hP) (hA.positive P hP) (hB.measurable Q hQ) (hB.positive Q hQ))

variable {k : ℕ} {K : Set (X × (Fin k → ℝ))} {w : X → ℝ} [SFinite μ]

/-- The joint family may contain nonproduct laws. For the upper bound it suffices
that every base reference can be extended by a centered cube of any positive width. -/
theorem distance_lift_le (hA : References μ A) {D : Set (Set (X × (Fin k → ℝ)))}
    (hD : ∀ P ∈ A, ∀ b : ℝ, 0 < b → P ×ˢ verticalCube k b ∈ D)
    (hs : HasCubeSections μ K w) (hk : k ≠ 0)
    (hK : MeasurableSet K) (hV : 0 < (μ.prod volume).real K) :
    distance (μ.prod volume) D (uniform (μ.prod volume) K) ≤
      distance μ A (marginal volume (uniform (μ.prod volume) K)) := by
  refine le_distance hA fun P hp => ?_
  obtain ⟨b,hb,_,he⟩ := exists_tv_uniform_cube_of_volume hs hk hK hV
    (hA.measurable P hp) (hA.positive P hp)
  exact (distance_le (hD P hp b hb) _ _).trans_eq he

/-- Exact preservation for block products with a vertical family containing all cubes. -/
theorem distance_lift_products (hA : References μ A)
    {C : Set (Set (Fin k → ℝ))} (hC : References volume C)
    (hcube : ∀ b : ℝ, 0 < b → verticalCube k b ∈ C)
    (hs : HasCubeSections μ K w) (hk : k ≠ 0)
    (hK : MeasurableSet K) (hV : 0 < (μ.prod volume).real K) :
    distance (μ.prod volume) (products A C) (uniform (μ.prod volume) K) =
      distance μ A (marginal volume (uniform (μ.prod volume) K)) :=
  le_antisymm
    (distance_lift_le hA (fun P hp b hb => ⟨P,hp,_,hcube b hb,rfl⟩) hs hk hK hV)
    (distance_marginal_le hA hC (law_uniform hK hV).integrable)

end LogConcaveEntropy278
