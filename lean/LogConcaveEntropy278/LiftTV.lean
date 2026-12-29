-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Basic
public import LogConcaveEntropy278.Uniform

@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace LogConcaveEntropy278

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

/-- Total variation distance of two densities with respect to a common measure. -/
def tv (μ : Measure X) (f g : X → ℝ) : ℝ := (∫ x, |f x - g x| ∂μ) / 2

section Distance

variable {f g a : X → ℝ}

theorem tv_nonneg (μ : Measure X) (f g : X → ℝ) : 0 ≤ tv μ f g :=
  div_nonneg (integral_nonneg fun _ => abs_nonneg _) (by norm_num)

theorem tv_comm (μ : Measure X) (f g : X → ℝ) : tv μ f g = tv μ g f := by
  unfold tv
  exact congrArg (· / 2) (integral_congr_ae (ae_of_all _ fun _ => abs_sub_comm _ _))

theorem tv_congr (hf : f =ᵐ[μ] a) {b : X → ℝ} (hg : g =ᵐ[μ] b) :
    tv μ f g = tv μ a b := by
  unfold tv
  refine congrArg (· / 2) (integral_congr_ae ?_)
  filter_upwards [hf, hg] with x hx hy
  rw [hx, hy]

theorem tv_triangle (hf : Integrable f μ) (hg : Integrable g μ) (ha : Integrable a μ) :
    tv μ f a ≤ tv μ f g + tv μ g a := by
  rw [tv, tv, tv, ← add_div, ← integral_add (hf.sub' hg).abs (hg.sub' ha).abs]
  exact div_le_div_of_nonneg_right (integral_mono (hf.sub' ha).abs
    ((hf.sub' hg).abs.add (hg.sub' ha).abs) fun x => abs_sub_le _ _ _) (by norm_num)

/-- For densities of mass one, the distance is the complement of the overlap. -/
theorem tv_eq_one_sub_integral_min (hf : (∫ x, f x ∂μ) = 1) (hg : (∫ x, g x ∂μ) = 1) :
    tv μ f g = 1 - ∫ x, min (f x) (g x) ∂μ := by
  have fi : Integrable f μ := Integrable.of_integral_ne_zero (hf ▸ one_ne_zero)
  have gi : Integrable g μ := Integrable.of_integral_ne_zero (hg ▸ one_ne_zero)
  have mi : Integrable (fun x => min (f x) (g x)) μ := fi.inf gi
  have he : (fun x => |f x - g x|) = fun x => f x + g x - 2 * min (f x) (g x) := by
    funext x
    rcases le_total (f x) (g x) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have si : Integrable (fun x => f x + g x) μ := fi.add gi
  rw [tv, he, integral_sub si (mi.const_mul _), integral_add fi gi,
    integral_const_mul, hf, hg]
  ring

/-- Normalizing a nonnegative subdensity costs at most its missing mass. -/
theorem tv_normalize_le (ha : ∀ᵐ x ∂μ, 0 ≤ a x) (haf : a ≤ᵐ[μ] f)
    (hf : (∫ x, f x ∂μ) = 1) (hm : 0 < ∫ x, a x ∂μ) :
    tv μ (fun x => a x / (∫ t, a t ∂μ)) f ≤ 1 - ∫ x, a x ∂μ := by
  have ai : Integrable a μ := Integrable.of_integral_ne_zero hm.ne'
  have fi : Integrable f μ := Integrable.of_integral_ne_zero (hf ▸ one_ne_zero)
  have hle := (integral_mono_ae ai fi haf).trans_eq hf
  have hnorm : (∫ x, a x / (∫ t, a t ∂μ) ∂μ) = 1 := by
    rw [integral_div, div_self hm.ne']
  rw [tv_eq_one_sub_integral_min hnorm hf]
  refine sub_le_sub_left (integral_mono_ae ai ((ai.div_const _).inf fi) ?_) _
  filter_upwards [ha, haf] with x hx hxf
  exact le_min (le_div_iff₀ hm |>.mpr (mul_le_of_le_one_right hx hle)) hxf

/-- Convergence in total variation from convergence of the retained masses. -/
theorem tendsto_tv_normalize {ι : Type*} {l : Filter ι} {u : ι → X → ℝ}
    (hf : (∫ x, f x ∂μ) = 1)
    (hu : ∀ᶠ i in l, ∀ᵐ x ∂μ, 0 ≤ u i x ∧ u i x ≤ f x)
    (hm : Tendsto (fun i => ∫ x, u i x ∂μ) l (nhds 1)) :
    Tendsto (fun i => tv μ (fun x => u i x / (∫ t, u i t ∂μ)) f) l (nhds 0) := by
  have hlim : Tendsto (fun i => 1 - ∫ x, u i x ∂μ) l (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => tv_nonneg _ _ _) ?_
  filter_upwards [hu, hm.eventually (lt_mem_nhds zero_lt_one)] with i hi hpos
  exact tv_normalize_le (hi.mono fun _ h => h.1) (hi.mono fun _ h => h.2) hf hpos

/-- Either direction of the missing mass gives total variation. -/
theorem tv_eq_integral_posPart_sub (hf : (∫ x, f x ∂μ) = 1) (hg : (∫ x, g x ∂μ) = 1) :
    tv μ f g = ∫ x, max (f x - g x) 0 ∂μ := by
  have fi : Integrable f μ := Integrable.of_integral_ne_zero (hf ▸ one_ne_zero)
  have gi : Integrable g μ := Integrable.of_integral_ne_zero (hg ▸ one_ne_zero)
  have mi : Integrable (fun x => min (f x) (g x)) μ := fi.inf gi
  rw [tv_eq_one_sub_integral_min hf hg, ← hf, ← integral_sub fi mi]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rcases le_total (f x) (g x) with h | h
  · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

end Distance

/-- Density of the first coordinate, obtained by integrating in the second. -/
def marginal (ν : Measure Y) (f : X × Y → ℝ) (x : X) : ℝ := ∫ y, f (x, y) ∂ν

section Projection

variable [SFinite μ] [SFinite ν] {f g : X × Y → ℝ}

/-- Projection to the first coordinate contracts total variation. -/
theorem tv_marginal_le (hf : Integrable f (μ.prod ν)) (hg : Integrable g (μ.prod ν)) :
    tv μ (marginal ν f) (marginal ν g) ≤ tv (μ.prod ν) f g := by
  rw [tv, tv, integral_prod _ (hf.sub' hg).abs]
  refine div_le_div_of_nonneg_right (integral_mono_ae
    (hf.integral_prod_left.sub hg.integral_prod_left).abs
    (hf.sub hg).abs.integral_prod_left ?_) (by norm_num)
  filter_upwards [hf.prod_right_ae, hg.prod_right_ae] with x hfx hgx
  change |(∫ y, f (x, y) ∂ν) - ∫ y, g (x, y) ∂ν| ≤ ∫ y, |f (x, y) - g (x, y)| ∂ν
  rw [← integral_sub hfx hgx]
  exact abs_integral_le_integral_abs

/-- Equality holds if the sign of the difference depends only on the first coordinate
up to null sets. Different fibers may have opposite signs. -/
theorem tv_eq_marginal_of_fiberwise_le_or_ge (hf : Integrable f (μ.prod ν))
    (hg : Integrable g (μ.prod ν))
    (hs : ∀ᵐ x ∂μ, (∀ᵐ y ∂ν, f (x, y) ≤ g (x, y)) ∨ (∀ᵐ y ∂ν, g (x, y) ≤ f (x, y))) :
    tv (μ.prod ν) f g = tv μ (marginal ν f) (marginal ν g) := by
  rw [tv, tv, integral_prod _ (hf.sub' hg).abs]
  refine congrArg (· / 2) (integral_congr_ae ?_)
  filter_upwards [hf.prod_right_ae, hg.prod_right_ae, hs] with x hfx hgx hx
  unfold marginal
  rcases hx with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (integral_mono_ae hfx hgx h)), neg_sub,
      ← integral_sub hgx hfx]
    refine integral_congr_ae ?_
    filter_upwards [h] with y hy
    exact (abs_of_nonpos (sub_nonpos.mpr hy)).trans (neg_sub _ _)
  · rw [abs_of_nonneg (sub_nonneg.mpr (integral_mono_ae hgx hfx h)), ← integral_sub hfx hgx]
    refine integral_congr_ae ?_
    filter_upwards [h] with y hy
    exact abs_of_nonneg (sub_nonneg.mpr hy)

/-- Under the same sign hypothesis, the positive part commutes with projection. -/
theorem marginal_posPart_sub_eq_of_fiberwise_le_or_ge (hf : Integrable f (μ.prod ν))
    (hg : Integrable g (μ.prod ν))
    (hs : ∀ᵐ x ∂μ, (∀ᵐ y ∂ν, f (x, y) ≤ g (x, y)) ∨ (∀ᵐ y ∂ν, g (x, y) ≤ f (x, y))) :
    marginal ν (fun z => max (f z - g z) 0) =ᵐ[μ]
      fun x => max (marginal ν f x - marginal ν g x) 0 := by
  filter_upwards [hf.prod_right_ae, hg.prod_right_ae, hs] with x hfx hgx hx
  unfold marginal
  rcases hx with h | h
  · rw [max_eq_right (sub_nonpos.mpr (integral_mono_ae hfx hgx h))]
    exact integral_eq_zero_of_ae (h.mono fun _ hy => max_eq_right (sub_nonpos.mpr hy))
  · rw [max_eq_left (sub_nonneg.mpr (integral_mono_ae hgx hfx h)), ← integral_sub hfx hgx]
    exact integral_congr_ae (h.mono fun _ hy => max_eq_left (sub_nonneg.mpr hy))

end Projection

section Uniform

variable {K R : Set (X × Y)}

/-- The real integral identity at each point. The probabilistic reading uses finite
positive total volume and a finite section, as holds almost everywhere by Fubini.
An infinite section gives zero on both sides by the real integral conventions. -/
theorem marginal_uniform (μ : Measure X) (ν : Measure Y) (hK : MeasurableSet K) (x : X) :
    marginal ν (uniform (μ.prod ν) K) x =
      ν.real (Prod.mk x ⁻¹' K) / (μ.prod ν).real K := by
  have h : (fun y => uniform (μ.prod ν) K (x, y)) =
      (Prod.mk x ⁻¹' K).indicator (fun _ => ((μ.prod ν).real K)⁻¹) := by
    funext y
    exact (indicator_comp_right (Prod.mk x) (s := K)
      (g := fun _ => ((μ.prod ν).real K)⁻¹)).symm
  rw [marginal, h, integral_indicator_const _ (hK.preimage measurable_prodMk_left),
    smul_eq_mul, div_eq_mul_inv]

/-- Equal volumes give equal heights. Inclusion of sections then gives the pointwise
order of the two densities along the section. -/
theorem uniform_fiberwise_le_or_ge
    (hvol : (μ.prod ν).real K = (μ.prod ν).real R)
    (hs : ∀ᵐ x ∂μ, (Prod.mk x ⁻¹' K ⊆ Prod.mk x ⁻¹' R) ∨ (Prod.mk x ⁻¹' R ⊆ Prod.mk x ⁻¹' K)) :
    ∀ᵐ x ∂μ, (∀ᵐ y ∂ν, uniform (μ.prod ν) K (x, y) ≤ uniform (μ.prod ν) R (x, y)) ∨
      (∀ᵐ y ∂ν, uniform (μ.prod ν) R (x, y) ≤ uniform (μ.prod ν) K (x, y)) := by
  filter_upwards [hs] with x hx
  have h0 : 0 ≤ (fun _ : Y => ((μ.prod ν).real R)⁻¹) :=
    fun _ => inv_nonneg.mpr measureReal_nonneg
  unfold uniform
  rw [hvol]
  rcases hx with h | h
  · exact Or.inl (ae_of_all _ (indicator_le_indicator_of_subset h h0))
  · exact Or.inr (ae_of_all _ (indicator_le_indicator_of_subset h h0))

/-- For equal-volume sets with nested sections, projection preserves total variation. -/
theorem tv_uniform_eq_marginal [SFinite μ] [SFinite ν] (hK : MeasurableSet K)
    (hR : MeasurableSet R) (hV : 0 < (μ.prod ν).real K)
    (hvol : (μ.prod ν).real K = (μ.prod ν).real R)
    (hs : ∀ᵐ x ∂μ, (Prod.mk x ⁻¹' K ⊆ Prod.mk x ⁻¹' R) ∨ (Prod.mk x ⁻¹' R ⊆ Prod.mk x ⁻¹' K)) :
    tv (μ.prod ν) (uniform (μ.prod ν) K) (uniform (μ.prod ν) R) =
      tv μ (marginal ν (uniform (μ.prod ν) K)) (marginal ν (uniform (μ.prod ν) R)) :=
  tv_eq_marginal_of_fiberwise_le_or_ge (law_uniform hK hV).integrable
    (law_uniform hR (hV.trans_eq hvol)).integrable (uniform_fiberwise_le_or_ge hvol hs)

/-- Projecting a uniform product with a factor of positive finite measure gives the
uniform density on the base. -/
theorem marginal_uniform_prod [SFinite ν] {P : Set X} {Q : Set Y}
    (μ : Measure X) (hP : MeasurableSet P) (hQ : MeasurableSet Q) (hq : 0 < ν.real Q) :
    marginal ν (uniform (μ.prod ν) (P ×ˢ Q)) = uniform μ P := by
  funext x
  rw [marginal_uniform μ ν (hP.prod hQ), uniform]
  by_cases hx : x ∈ P
  · have he : Prod.mk x ⁻¹' (P ×ˢ Q) = Q := by ext y; simp [hx]
    rw [he, indicator_of_mem hx, Measure.real_def (μ.prod ν), Measure.prod_prod,
      ENNReal.toReal_mul, ← Measure.real_def ν Q, ← Measure.real_def μ P,
      div_eq_mul_inv, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hq.ne', one_mul]
  · have he : Prod.mk x ⁻¹' (P ×ˢ Q) = ∅ := by ext y; simp [hx]
    rw [he, indicator_of_notMem hx, measureReal_empty, zero_div]

/-- Overlap of a normalized weight with a uniform density, written in terms of the
unnormalized height `c` on the reference set. -/
theorem tv_normalize_uniform_eq {a : X → ℝ} {P : Set X} {c : ℝ}
    (ha : ∀ᵐ x ∂μ, 0 ≤ a x) (hm : 0 < ∫ x, a x ∂μ) (hP : MeasurableSet P)
    (hc : 0 < c) (he : c * μ.real P = ∫ x, a x ∂μ) :
    tv μ (fun x => a x / (∫ t, a t ∂μ)) (uniform μ P) =
      1 - (∫ x in P, min (a x) c ∂μ) / (∫ t, a t ∂μ) := by
  have hV : 0 < μ.real P := pos_of_mul_pos_right (hm.trans_eq he.symm) hc.le
  have hnorm : (∫ x, a x / (∫ t, a t ∂μ) ∂μ) = 1 := by
    rw [integral_div, div_self hm.ne']
  have hheight : (μ.real P)⁻¹ = c / (∫ t, a t ∂μ) := by
    rw [← he, div_eq_mul_inv, mul_inv, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [tv_eq_one_sub_integral_min hnorm (law_uniform hP hV).mass,
    ← integral_indicator hP, ← integral_div]
  refine congrArg (1 - ·) (integral_congr_ae ?_)
  filter_upwards [ha] with x hx
  by_cases hp : x ∈ P
  · rw [uniform, indicator_of_mem hp, indicator_of_mem hp, hheight, min_div_div_right hm.le]
  · rw [uniform, indicator_of_notMem hp, indicator_of_notMem hp, zero_div,
      min_eq_right (div_nonneg hx hm.le)]

/-- For any product reference, the base distance is a lower bound. -/
theorem tv_marginal_uniform_le [SFinite μ] [SFinite ν] {f : X × Y → ℝ}
    {P : Set X} {Q : Set Y} (hf : Integrable f (μ.prod ν)) (hP : MeasurableSet P)
    (hp : 0 < μ.real P) (hQ : MeasurableSet Q) (hq : 0 < ν.real Q) :
    tv μ (marginal ν f) (uniform μ P) ≤
      tv (μ.prod ν) f (uniform (μ.prod ν) (P ×ˢ Q)) := by
  have hV : 0 < (μ.prod ν).real (P ×ˢ Q) := by
    rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
    exact mul_pos hp hq
  rw [← marginal_uniform_prod μ hP hQ hq]
  exact tv_marginal_le hf (law_uniform (hP.prod hQ) hV).integrable

/-- Under the uniform probability on `P`, the L¹ change of the relative missing
density is at most the L¹ change of the two original densities. -/
theorem integral_missing_error_le {f g : X → ℝ} {P : Set X} (hp : 0 < μ.real P)
    (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x in P, |max (1 - μ.real P * f x) 0 - max (1 - μ.real P * g x) 0| ∂μ) /
        μ.real P ≤ 2 * tv μ f g := by
  have hi := (hf.sub' hg).abs
  rw [tv, mul_div_cancel₀ _ (two_ne_zero' ℝ), div_le_iff₀ hp, mul_comm _ (μ.real P),
    ← integral_const_mul]
  refine le_trans ?_ (setIntegral_le_integral (s := P) (hi.const_mul (μ.real P))
    (ae_of_all _ fun _ => mul_nonneg hp.le (abs_nonneg _)))
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (hi.const_mul (μ.real P)).integrableOn (ae_of_all _ fun x => ?_)
  refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
  rw [sub_sub_sub_cancel_left, ← mul_sub, abs_mul, abs_of_pos hp, abs_sub_comm]

end Uniform

section Cube

variable {k : ℕ} {K : Set (X × (Fin k → ℝ))} {w : X → ℝ} {P : Set X} {b : ℝ}

/-- Closed cube centered at the origin, of half-width `r`. -/
def verticalCube (k : ℕ) (r : ℝ) : Set (Fin k → ℝ) := {y | ∀ i, |y i| ≤ r}

theorem verticalCube_eq_Icc (k : ℕ) (r : ℝ) :
    verticalCube k r = Icc (fun _ => -r) (fun _ => r) := by
  ext y
  simp only [verticalCube, mem_ofPred_eq, abs_le, mem_Icc, Pi.le_def, forall_and]

theorem measurableSet_verticalCube (k : ℕ) (r : ℝ) : MeasurableSet (verticalCube k r) := by
  rw [verticalCube_eq_Icc]
  exact measurableSet_Icc

theorem verticalCube_mono (k : ℕ) {r s : ℝ} (h : r ≤ s) :
    verticalCube k r ⊆ verticalCube k s :=
  fun _ hy i => (hy i).trans h

theorem volume_verticalCube (k : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    volume (verticalCube k r) = ENNReal.ofReal (2 ^ k * r ^ k) := by
  rw [verticalCube_eq_Icc, Real.volume_Icc_pi, ← mul_pow, ENNReal.ofReal_pow (by positivity)]
  simp [sub_neg_eq_add, two_mul]

/-- Almost every vertical section is the cube of the indicated half-width, with
the empty section also permitted when the width is zero. -/
def HasCubeSections (μ : Measure X) (K : Set (X × (Fin k → ℝ))) (w : X → ℝ) : Prop :=
  ∀ᵐ x ∂μ, 0 ≤ w x ∧ (Prod.mk x ⁻¹' K = verticalCube k (w x) ∨
    (Prod.mk x ⁻¹' K = ∅ ∧ w x = 0))

/-- A support condition and a raw bound on the coordinates give cube sections,
even if the bound is negative on part of the support. -/
theorem hasCubeSections_of_bound (μ : Measure X) (hk : k ≠ 0)
    (p : X → Prop) [DecidablePred p] (r : X → ℝ) :
    HasCubeSections μ {z : X × (Fin k → ℝ) | p z.1 ∧ ∀ i, |z.2 i| ≤ r z.1}
      (fun x => if p x then max (r x) 0 else 0) := by
  refine ae_of_all _ fun x => ?_
  dsimp only
  by_cases hx : p x
  · rw [ite_eq_left hx]
    refine ⟨le_max_right _ _, ?_⟩
    rcases le_or_gt 0 (r x) with h | h
    · left
      ext y
      simp [verticalCube, hx, max_eq_left h]
    · refine Or.inr ⟨eq_empty_of_forall_notMem fun y hy => ?_, max_eq_right h.le⟩
      exact h.not_ge ((abs_nonneg _).trans (hy.2 ⟨0, Nat.pos_of_ne_zero hk⟩))
  · rw [ite_eq_right hx]
    exact ⟨le_rfl, Or.inr ⟨eq_empty_of_forall_notMem fun _ hy => hx hy.1, rfl⟩⟩

theorem measurableSet_cube_lift (k : ℕ) {p : X → Prop} {r : X → ℝ}
    (hp : MeasurableSet {x | p x}) (hr : Measurable r) :
    MeasurableSet {z : X × (Fin k → ℝ) | p z.1 ∧ ∀ i, |z.2 i| ≤ r z.1} := by
  simp only [ofPred_and, ofPred_forall]
  exact (hp.preimage measurable_fst).inter (MeasurableSet.iInter fun i =>
    measurableSet_le ((measurable_pi_apply i).comp measurable_snd).abs (hr.comp measurable_fst))

theorem HasCubeSections.volume_ae (hs : HasCubeSections μ K w) (hk : k ≠ 0) :
    ∀ᵐ x ∂μ, volume (Prod.mk x ⁻¹' K) = ENNReal.ofReal (2 ^ k * w x ^ k) := by
  filter_upwards [hs] with x hx
  rcases hx with ⟨h, he | ⟨he, hw⟩⟩
  · rw [he, volume_verticalCube k h]
  · simp [he, hw, zero_pow hk]

/-- The volume of the lift is the integral of its section volumes. -/
theorem HasCubeSections.measureReal (hs : HasCubeSections μ K w) (hk : k ≠ 0)
    (hK : MeasurableSet K) (hm : 0 < ∫ x, w x ^ k ∂μ) :
    (μ.prod volume).real K = 2 ^ k * ∫ x, w x ^ k ∂μ := by
  have hi : Integrable (fun x => w x ^ k) μ := Integrable.of_integral_ne_zero hm.ne'
  have h0 : 0 ≤ᵐ[μ] (fun x => (2 : ℝ) ^ k * w x ^ k) :=
    hs.mono fun _ hx => mul_nonneg (by positivity) (pow_nonneg hx.1 _)
  rw [Measure.real_def, Measure.prod_apply hK, lintegral_congr_ae (hs.volume_ae hk),
    ← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _) h0, integral_const_mul,
    ENNReal.toReal_ofReal (by positivity)]

theorem HasCubeSections.marginal_uniform (hs : HasCubeSections μ K w) (hk : k ≠ 0)
    (hK : MeasurableSet K) (hm : 0 < ∫ x, w x ^ k ∂μ) :
    marginal volume (uniform (μ.prod volume) K) =ᵐ[μ]
      fun x => w x ^ k / (∫ t, w t ^ k ∂μ) := by
  filter_upwards [hs, hs.volume_ae hk] with x hx hvol
  rw [LogConcaveEntropy278.marginal_uniform μ volume hK, hs.measureReal hk hK hm,
    Measure.real_def, hvol, ENNReal.toReal_ofReal (mul_nonneg (by positivity) (pow_nonneg hx.1 _)),
    mul_div_mul_left _ _ (by positivity)]

/-- A common scale in the section weights cancels on normalization. This allows
the vertical coordinates and the approximating density to use different units. -/
theorem HasCubeSections.marginal_uniform_of_scale (hs : HasCubeSections μ K w) (hk : k ≠ 0)
    (hK : MeasurableSet K) {a : X → ℝ} {c : ℝ} (hc : 0 < c)
    (hw : ∀ᵐ x ∂μ, w x ^ k = c * a x) (hm : 0 < ∫ x, a x ∂μ) :
    marginal volume (uniform (μ.prod volume) K) =ᵐ[μ]
      fun x => a x / (∫ t, a t ∂μ) := by
  have he : (∫ x, w x ^ k ∂μ) = c * ∫ x, a x ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae hw
  have hm' := (mul_pos hc hm).trans_eq he.symm
  filter_upwards [hs.marginal_uniform hk hK hm', hw] with x hx hx'
  rw [hx, hx', he, mul_div_mul_left _ _ hc.ne']

/-- Any fixed vertical cube gives nested sections over any horizontal base. -/
theorem HasCubeSections.nested (hs : HasCubeSections μ K w) (P : Set X) (b : ℝ) :
    ∀ᵐ x ∂μ, (Prod.mk x ⁻¹' K ⊆ Prod.mk x ⁻¹' (P ×ˢ verticalCube k b)) ∨
      (Prod.mk x ⁻¹' (P ×ˢ verticalCube k b) ⊆ Prod.mk x ⁻¹' K) := by
  filter_upwards [hs] with x hx
  by_cases hp : x ∈ P
  · have he : Prod.mk x ⁻¹' (P ×ˢ verticalCube k b) = verticalCube k b := by
      ext y
      simp [hp]
    rw [he]
    rcases hx.2 with hc | ⟨hc, _⟩
    · rw [hc]
      exact (le_total (w x) b).imp (verticalCube_mono k) (verticalCube_mono k)
    · exact Or.inl (hc ▸ empty_subset _)
  · right
    intro y hy
    exact (hp hy.1).elim

theorem measureReal_prod_verticalCube (μ : Measure X) (P : Set X) (k : ℕ) (hb : 0 ≤ b) :
    (μ.prod volume).real (P ×ˢ verticalCube k b) = 2 ^ k * (b ^ k * μ.real P) := by
  rw [Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul, volume_verticalCube k hb,
    ENNReal.toReal_ofReal (by positivity), Measure.real_def]
  ring

theorem measureReal_verticalCube_pos (k : ℕ) (hb : 0 < b) :
    0 < volume.real (verticalCube k b) := by
  rw [Measure.real_def, volume_verticalCube k hb.le, ENNReal.toReal_ofReal (by positivity)]
  positivity

theorem HasCubeSections.equal_volume (hs : HasCubeSections μ K w) (hk : k ≠ 0)
    (hK : MeasurableSet K) (hm : 0 < ∫ x, w x ^ k ∂μ) (hb : 0 ≤ b)
    (he : b ^ k * μ.real P = ∫ x, w x ^ k ∂μ) :
    (μ.prod volume).real K = (μ.prod volume).real (P ×ˢ verticalCube k b) := by
  rw [hs.measureReal hk hK hm, measureReal_prod_verticalCube μ P k hb, he]

variable [SFinite μ]

/-- At equal volume, the distance to a product with a vertical cube is exactly
the distance of the normalized horizontal weight to the uniform density on the base. -/
theorem tv_uniform_cube_lift (hs : HasCubeSections μ K w) (hk : k ≠ 0)
    (hK : MeasurableSet K) (hm : 0 < ∫ x, w x ^ k ∂μ) (hP : MeasurableSet P)
    (hb : 0 < b) (he : b ^ k * μ.real P = ∫ x, w x ^ k ∂μ) :
    tv (μ.prod volume) (uniform (μ.prod volume) K)
        (uniform (μ.prod volume) (P ×ˢ verticalCube k b)) =
      tv μ (fun x => w x ^ k / (∫ t, w t ^ k ∂μ)) (uniform μ P) := by
  have hV : 0 < (μ.prod volume).real K := by rw [hs.measureReal hk hK hm]; positivity
  have hQ := measurableSet_verticalCube k b
  rw [tv_uniform_eq_marginal hK (hP.prod hQ) hV (hs.equal_volume hk hK hm hb.le he)
    (hs.nested P b), marginal_uniform_prod μ hP hQ (measureReal_verticalCube_pos k hb)]
  exact tv_congr (hs.marginal_uniform hk hK hm) EventuallyEq.rfl

/-- The positive part of the missing density also projects exactly. -/
theorem marginal_missing_cube_lift (hs : HasCubeSections μ K w) (hk : k ≠ 0)
    (hK : MeasurableSet K) (hm : 0 < ∫ x, w x ^ k ∂μ) (hP : MeasurableSet P)
    (hb : 0 < b) (he : b ^ k * μ.real P = ∫ x, w x ^ k ∂μ) :
    marginal volume (fun z => max (uniform (μ.prod volume) (P ×ˢ verticalCube k b) z -
        uniform (μ.prod volume) K z) 0) =ᵐ[μ]
      fun x => max (uniform μ P x - w x ^ k / (∫ t, w t ^ k ∂μ)) 0 := by
  have hV : 0 < (μ.prod volume).real K := by rw [hs.measureReal hk hK hm]; positivity
  have hQ := measurableSet_verticalCube k b
  have hvol := hs.equal_volume hk hK hm hb.le he
  have hsign := uniform_fiberwise_le_or_ge hvol.symm ((hs.nested P b).mono fun _ h => h.symm)
  refine (marginal_posPart_sub_eq_of_fiberwise_le_or_ge
    (law_uniform (hP.prod hQ) (hV.trans_eq hvol)).integrable (law_uniform hK hV).integrable
    hsign).trans ?_
  rw [marginal_uniform_prod μ hP hQ (measureReal_verticalCube_pos k hb)]
  filter_upwards [hs.marginal_uniform hk hK hm] with x hx
  rw [hx]

/-- The common mass is obtained by clipping the section weight over the base. -/
theorem tv_uniform_cube_lift_eq_one_sub (hs : HasCubeSections μ K w) (hk : k ≠ 0)
    (hK : MeasurableSet K) (hm : 0 < ∫ x, w x ^ k ∂μ) (hP : MeasurableSet P)
    (hb : 0 < b) (he : b ^ k * μ.real P = ∫ x, w x ^ k ∂μ) :
    tv (μ.prod volume) (uniform (μ.prod volume) K)
        (uniform (μ.prod volume) (P ×ˢ verticalCube k b)) =
      1 - (∫ x in P, min (w x ^ k) (b ^ k) ∂μ) / (∫ t, w t ^ k ∂μ) := by
  rw [tv_uniform_cube_lift hs hk hK hm hP hb he]
  exact tv_normalize_uniform_eq (hs.mono fun _ hx => pow_nonneg hx.1 _) hm hP (pow_pos hb k) he

/-- The comparison width can also be chosen directly from the volume of the lift,
without first computing the integral of its width function. -/
theorem exists_tv_uniform_cube_of_volume (hs : HasCubeSections μ K w) (hk : k ≠ 0)
    (hK : MeasurableSet K) (hV : 0 < (μ.prod volume).real K)
    (hP : MeasurableSet P) (hp : 0 < μ.real P) :
    ∃ b : ℝ, 0 < b ∧ (μ.prod volume).real K = (μ.prod volume).real (P ×ˢ verticalCube k b) ∧
      tv (μ.prod volume) (uniform (μ.prod volume) K)
          (uniform (μ.prod volume) (P ×ˢ verticalCube k b)) =
        tv μ (marginal volume (uniform (μ.prod volume) K)) (uniform μ P) := by
  let b := ((μ.prod volume).real K / (2 ^ k * μ.real P)) ^ (k : ℝ)⁻¹
  have hd : 0 < 2 ^ k * μ.real P := by positivity
  have hb : 0 < b := Real.rpow_pos_of_pos (div_pos hV hd) _
  have he : b ^ k * (2 ^ k * μ.real P) = (μ.prod volume).real K := by
    rw [show b ^ k = _ from Real.rpow_inv_natCast_pow (div_pos hV hd).le hk,
      div_mul_cancel₀ _ hd.ne']
  have hvol : (μ.prod volume).real K = (μ.prod volume).real (P ×ˢ verticalCube k b) := by
    rw [measureReal_prod_verticalCube μ P k hb.le, ← he, mul_left_comm]
  refine ⟨b, hb, hvol, ?_⟩
  have hQ := measurableSet_verticalCube k b
  rw [tv_uniform_eq_marginal hK (hP.prod hQ) hV hvol (hs.nested P b),
    marginal_uniform_prod μ hP hQ (measureReal_verticalCube_pos k hb)]

/-- Every base of positive finite measure admits a positive comparison width. -/
theorem exists_tv_uniform_cube_lift (hs : HasCubeSections μ K w) (hk : k ≠ 0)
    (hK : MeasurableSet K) (hm : 0 < ∫ x, w x ^ k ∂μ) (hP : MeasurableSet P)
    (hp : 0 < μ.real P) :
    ∃ b : ℝ, 0 < b ∧ b ^ k * μ.real P = (∫ x, w x ^ k ∂μ) ∧
      (μ.prod volume).real K = (μ.prod volume).real (P ×ˢ verticalCube k b) ∧
      tv (μ.prod volume) (uniform (μ.prod volume) K)
          (uniform (μ.prod volume) (P ×ˢ verticalCube k b)) =
        tv μ (fun x => w x ^ k / (∫ t, w t ^ k ∂μ)) (uniform μ P) := by
  have hV : 0 < (μ.prod volume).real K := by rw [hs.measureReal hk hK hm]; positivity
  obtain ⟨b, hb, hvol, htv⟩ := exists_tv_uniform_cube_of_volume hs hk hK hV hP hp
  have he : b ^ k * μ.real P = ∫ x, w x ^ k ∂μ := by
    apply mul_left_cancel₀ (show (2 : ℝ) ^ k ≠ 0 by positivity)
    rw [← measureReal_prod_verticalCube μ P k hb.le, ← hvol, hs.measureReal hk hK hm]
  exact ⟨b, hb, he, hvol, htv.trans (tv_congr (hs.marginal_uniform hk hK hm) EventuallyEq.rfl)⟩

end Cube

section LogCube

variable {k : ℕ} {f : X → ℝ}

/-- Horizontal weight obtained after dividing the vertical coordinates by `k`. -/
def logCubeWeight (k : ℕ) (f : X → ℝ) (x : X) : ℝ :=
  if 0 < f x then max (1 + Real.log (f x) / k) 0 ^ k else 0

/-- Lift with unscaled vertical half-width `k + log (f x)` on the positive set. -/
def logCubeLift (k : ℕ) (f : X → ℝ) : Set (X × (Fin k → ℝ)) :=
  {z | 0 < f z.1 ∧ ∀ i, |z.2 i| ≤ k + Real.log (f z.1)}

theorem marginal_uniform_log_cube_lift (hk : k ≠ 0) (hf : Measurable f)
    (hm : 0 < ∫ x, logCubeWeight k f x ∂μ) :
    marginal volume (uniform (μ.prod volume) (logCubeLift k f)) =ᵐ[μ]
      fun x => logCubeWeight k f x / (∫ t, logCubeWeight k f t ∂μ) := by
  have hsec := hasCubeSections_of_bound μ hk (fun x => 0 < f x)
    (fun x => (k : ℝ) + Real.log (f x))
  have hK : MeasurableSet (logCubeLift k f) := measurableSet_cube_lift k
    (measurableSet_lt measurable_const hf) (measurable_const.add (Real.measurable_log.comp hf))
  have hpos : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  refine hsec.marginal_uniform_of_scale hk hK (pow_pos hpos k) (ae_of_all _ fun x => ?_) hm
  by_cases hx : 0 < f x
  · simp only [logCubeWeight, ite_eq_left hx]
    rw [← mul_pow, mul_max_of_nonneg _ _ hpos.le, mul_add, mul_one, mul_div_cancel₀ _ hpos.ne',
      mul_zero]
  · simp [logCubeWeight, hx, zero_pow hk]

omit [MeasurableSpace X] in
theorem logCubeWeight_nonneg_le (hk : 0 < k) {x : X} (hx : 0 ≤ f x) :
    0 ≤ logCubeWeight k f x ∧ logCubeWeight k f x ≤ f x := by
  rcases hx.eq_or_lt with h | h
  · simp [logCubeWeight, ← h]
  rw [logCubeWeight, ite_eq_left h]
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨pow_nonneg (le_max_right _ _) _, ?_⟩
  have hle : max (1 + Real.log (f x) / k) 0 ≤ Real.exp (Real.log (f x) / k) := by
    rw [add_comm]
    exact max_le (Real.add_one_le_exp _) (Real.exp_pos _).le
  have hp := pow_le_pow_left₀ (le_max_right _ _) hle k
  rwa [← Real.exp_natCast_mul, mul_div_cancel₀ _ hk'.ne', Real.exp_log h] at hp

omit [MeasurableSpace X] in
theorem tendsto_logCubeWeight {x : X} (hx : 0 ≤ f x) :
    Tendsto (fun k => logCubeWeight k f x) atTop (nhds (f x)) := by
  rcases hx.eq_or_lt with h | h
  · simp [logCubeWeight, ← h]
  have hlim := Real.tendsto_one_add_div_pow_exp (Real.log (f x))
  rw [Real.exp_log h] at hlim
  have hbase : Tendsto (fun k : ℕ => 1 + Real.log (f x) / k) atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := Real.log (f x))).div_atTop tendsto_natCast_atTop_atTop)
  refine hlim.congr' ?_
  filter_upwards [hbase.eventually (lt_mem_nhds zero_lt_one)] with k hk
  rw [logCubeWeight, ite_eq_left h, max_eq_left (le_of_lt hk)]

/-- The retained masses converge by domination by the original density. -/
theorem tendsto_integral_logCubeWeight (hf : Measurable f) (h0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hi : Integrable f μ) :
    Tendsto (fun k => ∫ x, logCubeWeight k f x ∂μ) atTop (nhds (∫ x, f x ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence f ?_ ?_ hi
    (h0.mono fun _ hx => tendsto_logCubeWeight hx)
  · exact Eventually.of_forall fun k =>
      (Measurable.ite (measurableSet_lt measurable_const hf)
        ((measurable_const.add ((Real.measurable_log.comp hf).div_const (k : ℝ))).max
          measurable_const |>.pow_const k) measurable_const).aestronglyMeasurable
  · filter_upwards [eventually_gt_atTop 0] with k hk
    filter_upwards [h0] with x hx
    obtain ⟨hn, hu⟩ := logCubeWeight_nonneg_le hk hx
    simpa [Real.norm_eq_abs, abs_of_nonneg hn] using hu

/-- The horizontal marginals of uniform log lifts converge in total variation.
This uses only measurability, nonnegativity and unit mass. -/
theorem tendsto_tv_marginal_log_cube_lift (hf : Measurable f) (h0 : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hf1 : (∫ x, f x ∂μ) = 1) :
    Tendsto (fun k => tv μ (marginal volume (uniform (μ.prod volume) (logCubeLift k f))) f)
      atTop (nhds 0) := by
  have hm := tendsto_integral_logCubeWeight hf h0
    (Integrable.of_integral_ne_zero (hf1 ▸ one_ne_zero))
  rw [hf1] at hm
  have hdom : ∀ᶠ k in atTop, ∀ᵐ x ∂μ, 0 ≤ logCubeWeight k f x ∧ logCubeWeight k f x ≤ f x := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact h0.mono fun _ hx => logCubeWeight_nonneg_le hk hx
  refine (tendsto_tv_normalize hf1 hdom hm).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ), hm.eventually (lt_mem_nhds zero_lt_one)]
    with k hk hm'
  exact tv_congr (marginal_uniform_log_cube_lift hk.ne' hf hm').symm EventuallyEq.rfl

end LogCube

end LogConcaveEntropy278
