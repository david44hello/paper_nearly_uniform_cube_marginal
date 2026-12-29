-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.PerturbDefs
public import CubeMarginal.Core.DensityTools

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal ContDiff

namespace CubeMarginal

open LogConcaveEntropy278.Affine (FiniteSecondMoments transform mat)

variable {k : ℕ} {f : Vec k → ℝ}

/-- The gradient of a function after a linear change of coordinates. -/
private theorem gradSq_turn {G : Vec k ≃ₗ[ℝ] Vec k} {O : Mat k}
    (hG : mat G.symm * (mat G.symm).transpose = O) {b : Vec k → ℝ} (hb : ContDiff ℝ ∞ b)
    (c z : Vec k) :
    Inputs.gradSq (fun z => b (G.symm (z - c))) z =
      quad O fun i => fderiv ℝ b (G.symm (z - c)) (Pi.single i 1) := by
  set T : Vec k →L[ℝ] Vec k := (G.symm.toContinuousLinearEquiv : Vec k →L[ℝ] Vec k) with hT
  set L := fderiv ℝ b (G.symm (z - c)) with hL
  have hd : HasFDerivAt (fun z => b (G.symm (z - c))) (L.comp T) z := by
    have h1 : HasFDerivAt b L (T (z - c)) :=
      ((hb.differentiable (by simp)) (G.symm (z - c))).hasFDerivAt
    have h2 : HasFDerivAt (fun z : Vec k => T (z - c)) T z := by
      have := T.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c)
      simpa using this
    exact h1.comp z h2
  have hcoord (i : Fin k) : L (T (Pi.single i 1)) = ∑ j, L (Pi.single j 1) * mat G.symm j i := by
    have h1 : T (Pi.single i 1) = ∑ j, mat G.symm j i • (Pi.single j (1 : ℝ) : Vec k) := by
      funext m
      have h2 := LogConcaveEntropy278.Affine.mat_apply G.symm (Pi.single i 1) m
      have h3 : T (Pi.single i 1) m = G.symm (Pi.single i 1) m := rfl
      rw [h3, h2]
      simp [Finset.sum_apply, Pi.single_apply]
    rw [h1, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]
  unfold Inputs.gradSq
  rw [hd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, hcoord]
  rw [← hG]
  simp only [quad, Matrix.mul_apply, Matrix.transpose_apply, sq, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- White coordinates of a log-concave density. -/
private theorem white_isotropic (hf : FiberDensity f) {G : Vec k ≃ₗ[ℝ] Vec k}
    (hG : mat G * cov f * (mat G).transpose = 1) :
    Inputs.Isotropic (transform G (-G (mean f)) f) := by
  obtain ⟨hl, h2, -⟩ := hf.props
  have hdet := LogConcaveEntropy278.Affine.abs_det_ne_zero G
  have hpos : 0 < |LinearMap.det (G : Vec k →ₗ[ℝ] Vec k)| := lt_of_le_of_ne (abs_nonneg _) hdet.symm
  refine ⟨fun x => div_nonneg (hf.nonneg _) (abs_nonneg _), ?_, fun x y t h0 h1 => ?_, ?_, ?_, ?_⟩
  · refine (hf.measurable.comp ?_).div_const _
    exact G.symm.toContinuousLinearEquiv.continuous.measurable.comp (measurable_id.sub_const _)
  · have h := hf.logConcave (G.symm (x - -G (mean f))) (G.symm (y - -G (mean f))) t h0 h1
    have he : (1 - t) • G.symm (x - -G (mean f)) + t • G.symm (y - -G (mean f)) =
        G.symm ((1 - t) • x + t • y - -G (mean f)) := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      module
    rw [he] at h
    simp only [transform]
    rw [Real.div_rpow (hf.nonneg _) hpos.le, Real.div_rpow (hf.nonneg _) hpos.le, div_mul_div_comm,
      ← Real.rpow_add hpos, show 1 - t + t = 1 by ring, Real.rpow_one]
    exact div_le_div_of_nonneg_right h hpos.le
  · rw [LogConcaveEntropy278.Affine.integral_transform, hf.mass]
  · have h := LogConcaveEntropy278.Affine.mean_transform G (-G (mean f)) hl h2
    have h3 : LogConcaveEntropy278.Affine.mean f = mean f := rfl
    rw [h3, add_neg_cancel] at h
    exact h
  · exact (LogConcaveEntropy278.Affine.cov_transform G (-G (mean f)) hl h2).trans hG

/-- Equation (4.6): the Poincaré inequality for a log-concave law with covariance at most `R`,
by whitening. -/
theorem poincare_of_cov (hSZ : Inputs.SongZhang) : ∃ C : ℝ, 0 < C ∧
    ∀ (k : ℕ) (f : Vec k → ℝ) (R : ℝ), FiberDensity f → 0 ≤ R →
      (∀ v, quad (cov f) v ≤ R * sqNorm v) → ∀ b : Vec k → ℝ, ContDiff ℝ ∞ b →
        (∃ B : ℝ, ∀ x, |b x| ≤ B ∧ Inputs.gradSq b x ≤ B) →
          (∫ y, (b y - ∫ z, b z * f z) ^ 2 * f y) ≤ C * R * ∫ y, Inputs.gradSq b y * f y := by
  obtain ⟨C, hC, hSZ⟩ := hSZ
  refine ⟨C, hC, fun k f R hf hR0 hR b hb ⟨B, hB⟩ => ?_⟩
  obtain ⟨hl, h2, hpd⟩ := hf.props
  obtain ⟨G, hG1, -⟩ := exists_whitening hpd
  obtain ⟨c, hc⟩ : ∃ c, c = -G (mean f) := ⟨_, rfl⟩
  have hiso := white_isotropic hf hG1
  rw [← hc] at hiso
  have hO : mat G.symm * (mat G.symm).transpose = cov f := by
    have h1 := mat_symm_mul G
    have h1' : (mat G).transpose * (mat G.symm).transpose = 1 := by
      rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
    calc _ = mat G.symm * 1 * (mat G.symm).transpose := by rw [Matrix.mul_one]
      _ = (mat G.symm * mat G) * cov f * ((mat G).transpose * (mat G.symm).transpose) := by
        rw [← hG1]; simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, h1', Matrix.one_mul, Matrix.mul_one]
  have hgrad (z : Vec k) : Inputs.gradSq (fun z => b (G.symm (z - c))) z ≤
      R * Inputs.gradSq b (G.symm (z - c)) := by
    rw [gradSq_turn hO hb]
    exact hR _
  have hsm : ContDiff ℝ ∞ (fun z => b (G.symm (z - c))) :=
    hb.comp (G.symm.toContinuousLinearEquiv.contDiff.comp (contDiff_id.sub contDiff_const))
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0).1
  have h := hSZ k _ hiso _ hsm ⟨max B (R * B), fun z => ⟨(hB _).1.trans (le_max_left _ _),
    (hgrad z).trans ((mul_le_mul_of_nonneg_left (hB _).2 hR0).trans (le_max_right _ _))⟩⟩
  have hback (x : Vec k) : G.symm (G x + c - c) = x := by
    rw [add_sub_cancel_right, G.symm_apply_apply]
  have e1 : (∫ y, b (G.symm (y - c)) * transform G c f y) = ∫ x, b x * f x := by
    rw [LogConcaveEntropy278.Affine.integral_mul_transform G c f (fun y => b (G.symm (y - c)))]
    simp only [hback]
  rw [e1, LogConcaveEntropy278.Affine.integral_mul_transform G c f
    (fun y => (b (G.symm (y - c)) - ∫ x, b x * f x) ^ 2),
    LogConcaveEntropy278.Affine.integral_mul_transform G c f
    (fun y => Inputs.gradSq (fun z => b (G.symm (z - c))) y)] at h
  simp only [hback] at h
  refine h.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  rw [← integral_const_mul]
  have hgm : Continuous (Inputs.gradSq b) := by
    unfold Inputs.gradSq
    exact continuous_finsetSum _ fun i _ =>
      ((hb.continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
  have hgn (x : Vec k) : 0 ≤ Inputs.gradSq b x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hi : Integrable (fun x => R * (Inputs.gradSq b x * f x)) := by
    refine Integrable.const_mul ?_ _
    exact hf.integrable.bdd_mul hgm.aestronglyMeasurable (c := B) (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hgn x)]; exact (hB x).2)
  refine integral_mono_of_nonneg (Eventually.of_forall fun x =>
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hf.nonneg x)) hi
    (Eventually.of_forall fun x => ?_)
  have h4 := hgrad (G x + c)
  rw [hback] at h4
  calc _ ≤ R * Inputs.gradSq b x * f x := mul_le_mul_of_nonneg_right h4 (hf.nonneg x)
    _ = _ := by ring

end CubeMarginal
