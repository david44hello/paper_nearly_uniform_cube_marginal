-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Definitions
public import CubeMarginal.Core.BodiesShear
public import CubeMarginal.Core.LossFinite
public import CubeMarginal.Core.LossIdentity
public import CubeMarginal.Core.LossZero

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CubeMarginal

variable {d k : ℕ} {K : Set (Vec d × Vec k)} {V : Vec d → ℝ}

open scoped ENNReal in
private lemma bodiesTransfer_ae_openCube (K : Set (Vec d × Vec k)) (V : Vec d → ℝ) :
    ∀ᵐ x ∂baseLaw (weighted K V), x ∈ openCube d := by
  have hopen : MeasurableSet (openCube d) := by
    have he : openCube d = ⋂ i : Fin d, {x : Vec d | |x i| < 1} := by
      ext x
      simp [openCube]
    rw [he]
    exact MeasurableSet.iInter fun i =>
      (isOpen_lt (continuous_apply i).abs continuous_const).measurableSet
  have hm (x : Vec d) (hx : x ∉ openCube d) :
      marginal (weighted K V) x = 0 := by
    have hw (y : Vec k) : weighted K V (x, y) = 0 := by
      have hn : (x, y) ∉ {z : Vec d × Vec k | z ∈ K ∧ z.1 ∈ openCube d} :=
        fun h => hx h.2
      unfold weighted rawWeight
      rw [Set.indicator_of_notMem hn, zero_div]
    simp [marginal, hw]
  rw [ae_iff]
  change baseLaw (weighted K V) (openCube d)ᶜ = 0
  unfold baseLaw densityLaw
  rw [withDensity_apply _ hopen.compl]
  calc
    _ = ∫⁻ _x in (openCube d)ᶜ, (0 : ℝ≥0∞) ∂volume := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hopen.compl] with x hx
      simp [hm x hx]
    _ = 0 := by simp

/-- Theorem 1.2 is Theorem 1.1 for the law of `Z`. -/
theorem transfer_of_lift (h : Theorem11) : Theorem12 := by
  obtain ⟨ε₀, C, hε₀, hε₁, hC, hlift⟩ := h
  refine ⟨ε₀, C, hε₀, hε₁, hC, ?_⟩
  intro d k hd hk K V hdata hnear
  obtain ⟨hp, hb, hsec, _⟩ := weighted_spec hd hk hdata
  have hl := hlift d k hd hk (weighted K V) hp hb hnear
  have hfin : nearness (weighted K V) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt hnear (by simp))
  have hfiber : ∀ᵐ x ∂baseLaw (weighted K V),
      fiber (weighted K V) x = unif (fiberSet K x) := by
    filter_upwards [bodiesTransfer_ae_openCube K V] with x hx
    exact (hsec x hx).2
  have hgap :
      (∫ x, bodyGap (fiberSet K x) ∂baseLaw (weighted K V)) =
        fiberGap (weighted K V) := by
    unfold fiberGap
    apply integral_congr_ae
    filter_upwards [hfiber] with x hx
    exact congrArg gap hx.symm
  have hloss :
      gap (marginal (weighted K V)) +
        (∫ x, bodyGap (fiberSet K x) ∂baseLaw (weighted K V)) -
          jointGap (weighted K V) = loss (weighted K V) := by
    rw [loss, hgap]
  have hlog :
      (∫ x, Real.log (cov (fiber (weighted K V) x)).det ∂baseLaw (weighted K V)) =
        ∫ x, Real.log (cov (unif (fiberSet K x))).det ∂baseLaw (weighted K V) := by
    apply integral_congr_ae
    filter_upwards [hfiber] with x hx
    exact congrArg (fun f : Vec k → ℝ => Real.log (cov f).det) hx
  refine ⟨?_, ?_, ?_, ?_, ?_, hl.delta_nonneg,
    hl.delta_zero.trans (uniformShear_iff hd hk hdata)⟩
  · rw [hloss]
    exact hl.loss_nonneg
  · rw [hloss]
    exact hl.loss_le
  · rw [hgap]
    exact hl.transfer
  · rw [hloss, loss_eq hd hk hp hb hfin, hlog]
  · rw [hloss, hl.loss_zero]
    unfold LinearMean ConstantCov
    constructor
    · rintro ⟨⟨L, hL⟩, ⟨S, hS⟩⟩
      refine ⟨⟨L, ?_⟩, ⟨S, ?_⟩⟩
      · filter_upwards [hfiber, hL] with x hx hmean
        exact (congrArg mean hx).symm.trans hmean
      · filter_upwards [hfiber, hS] with x hx hcov
        exact (congrArg cov hx).symm.trans hcov
    · rintro ⟨⟨L, hL⟩, ⟨S, hS⟩⟩
      refine ⟨⟨L, ?_⟩, ⟨S, ?_⟩⟩
      · filter_upwards [hfiber, hL] with x hx hmean
        exact (congrArg mean hx).trans hmean
      · filter_upwards [hfiber, hS] with x hx hcov
        exact (congrArg cov hx).trans hcov

end CubeMarginal
