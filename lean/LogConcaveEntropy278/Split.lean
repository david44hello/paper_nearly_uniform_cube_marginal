-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Basic
public import LogConcaveEntropy278.Product

@[expose] public section
noncomputable section

open MeasureTheory

namespace LogConcaveEntropy278

open LogConcaveEntropy278.Affine

/-! # Splitting coordinates into two blocks

The integral identities below hold for the totalized Bochner integral. To interpret them
as entropy, means and covariances, assume `Law` and integrability of the relevant moments.
Finite second moments suffice for all the first and centered second moments.
-/

variable {n k : ℕ}

/-- Separate the first `n` coordinates from the last `k` coordinates. -/
def split (n k : ℕ) : Vec (n + k) ≃ᵐ Vec n × Vec k :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (n + k) => ℝ) finSumFinEquiv).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => ℝ))

theorem split_coord (x : Vec (n + k)) (i : Fin n ⊕ Fin k) :
    Sum.elim (split n k x).1 (split n k x).2 i = x (finSumFinEquiv i) := by
  cases i <;> rfl

theorem split_preserving (n k : ℕ) :
    MeasurePreserving (split n k) volume (volume.prod volume) :=
  (volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin n ⊕ Fin k => ℝ)).comp
    ((volume_measurePreserving_piCongrLeft (fun _ : Fin (n + k) => ℝ) finSumFinEquiv).symm _)

theorem integral_split (g : Vec n × Vec k → ℝ) :
    (∫ x, g (split n k x)) = ∫ z, g z ∂volume.prod volume :=
  (split_preserving n k).integral_comp' g

theorem integrable_split_iff (g : Vec n × Vec k → ℝ) :
    Integrable (g ∘ split n k) ↔ Integrable g (volume.prod volume) :=
  (split_preserving n k).integrable_comp_emb (split n k).measurableEmbedding

variable (p : Vec n × Vec k → ℝ)

/-- The split preserves all four conditions on a density, in either direction. -/
theorem law_split_iff :
    Law volume (p ∘ split n k) ↔ Law (volume.prod volume) p := by
  have hlog := integrable_split_iff (fun z => p z * Real.log (p z))
  constructor
  · intro h
    refine ⟨?_, (integrable_split_iff p).mp h.integrable,
      (integral_split p).symm.trans h.mass, hlog.mp h.logInt⟩
    intro z
    obtain ⟨x, rfl⟩ := (split n k).surjective z
    exact h.nonneg x
  · intro h
    exact ⟨fun x => h.nonneg (split n k x), (integrable_split_iff p).mpr h.integrable,
      (integral_split p).trans h.mass, hlog.mpr h.logInt⟩

theorem entropy_split :
    entropy volume (p ∘ split n k) = entropy (volume.prod volume) p :=
  congrArg Neg.neg (integral_split (fun z => p z * Real.log (p z)))

/-- A coordinate in either block has the same mean in the single vector. -/
theorem mean_split_apply (i : Fin n ⊕ Fin k) :
    mean (p ∘ split n k) (finSumFinEquiv i) = jointMean p i := by
  unfold mean jointMean
  rw [← integral_split]
  simp only [split_coord, Function.comp_apply]

theorem mean_split :
    mean (p ∘ split n k) ∘ finSumFinEquiv = jointMean p :=
  funext (mean_split_apply p)

/-- Reindexing both axes recovers the full joint covariance, including mixed entries. -/
theorem cov_split :
    (cov (p ∘ split n k)).submatrix finSumFinEquiv finSumFinEquiv = jointCov p := by
  ext i j
  simp only [cov, Matrix.submatrix_apply, jointCov, Matrix.of_apply]
  rw [← integral_split]
  simp only [Pi.sub_apply, split_coord, mean_split_apply, Function.comp_apply]

theorem det_cov_split :
    (cov (p ∘ split n k)).det = (jointCov p).det := by
  rw [← Matrix.det_submatrix_equiv_self (finSumFinEquiv (m := n) (n := k)), cov_split]

/-- The entropy gap is unchanged by grouping coordinates into two blocks. -/
theorem gap_split :
    gap (entropy volume (p ∘ split n k)) (cov (p ∘ split n k)) =
      gap (entropy (volume.prod volume) p) (jointCov p) := by
  simp only [gap, entropy_split, det_cov_split, Fintype.card_sum, Fintype.card_fin]

/-- The weighted coordinate squares must be integrable in each of the two blocks. -/
theorem finiteSecondMoments_split_iff :
    FiniteSecondMoments (p ∘ split n k) ↔
      (∀ i : Fin n, Integrable (fun z => z.1 i ^ 2 * p z) (volume.prod volume)) ∧
      (∀ j : Fin k, Integrable (fun z => z.2 j ^ 2 * p z) (volume.prod volume)) := by
  have h (i : Fin n ⊕ Fin k) :
      Integrable (fun x : Vec (n + k) => x (finSumFinEquiv i) ^ 2 * (p ∘ split n k) x) ↔
        Integrable (fun z => Sum.elim z.1 z.2 i ^ 2 * p z) (volume.prod volume) := by
    rw [← integrable_split_iff]
    simp only [Function.comp_def, split_coord]
  constructor
  · intro hm
    exact ⟨fun i => (h (.inl i)).mp (hm _), fun j => (h (.inr j)).mp (hm _)⟩
  · rintro ⟨hl, hr⟩ i
    obtain ⟨j, rfl⟩ := (finSumFinEquiv (m := n) (n := k)).surjective i
    apply (h j).mpr
    cases j with
    | inl a => exact hl a
    | inr b => exact hr b

end LogConcaveEntropy278
