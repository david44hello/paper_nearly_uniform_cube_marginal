-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Core.FiberMarginal
public import CubeMarginal.Core.FiberLaw
public import CubeMarginal.Core.FiberContinuity

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CubeMarginal

variable {d k : ℕ}

private lemma momentWidth_PL {f g h : Vec k → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (fn : ∀ y, 0 ≤ f y) (gn : ∀ y, 0 ≤ g y) (hn : ∀ y, 0 ≤ h y)
    (fm : Measurable f) (gm : Measurable g) (hm : Measurable h)
    (fi : Integrable f) (gi : Integrable g) (hi : Integrable h)
    (hc : ∀ y z, f y ^ a * g z ^ b ≤ h (a • y + b • z)) :
    (∫ y, f y) ^ a * (∫ y, g y) ^ b ≤ ∫ y, h y := by
  have he : b = 1 - a := by linarith
  subst b
  have ha' : a < 1 := by linarith
  have hpow (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) :
      ENNReal.ofReal u ^ a * ENNReal.ofReal v ^ (1 - a) =
        ENNReal.ofReal (u ^ a * v ^ (1 - a)) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hu _),
      ENNReal.ofReal_rpow_of_nonneg hu ha.le,
      ENNReal.ofReal_rpow_of_nonneg hv hb.le]
  have H := PDE.PrekopaLeindlerProof.ennreal_vec k ha ha'
    (f := fun y => ENNReal.ofReal (f y))
    (g := fun y => ENNReal.ofReal (g y))
    (k := fun y => ENNReal.ofReal (h y))
    fm.ennreal_ofReal gm.ennreal_ofReal hm.ennreal_ofReal
    (by
      intro y z
      rw [hpow _ _ (fn y) (gn z)]
      exact ENNReal.ofReal_le_ofReal (hc y z))
  rw [← ofReal_integral_eq_lintegral_ofReal fi (ae_of_all _ fn),
    ← ofReal_integral_eq_lintegral_ofReal gi (ae_of_all _ gn),
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),
    hpow _ _ (integral_nonneg fn) (integral_nonneg gn)] at H
  have H' := ENNReal.toReal_mono ENNReal.ofReal_ne_top H
  rw [ENNReal.toReal_ofReal (mul_nonneg
    (Real.rpow_nonneg (integral_nonneg fn) _)
    (Real.rpow_nonneg (integral_nonneg gn) _)),
    ENNReal.toReal_ofReal (integral_nonneg hn)] at H'
  exact H'

private lemma momentWidth_half {u v w : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    u ^ (1 / 2 : ℝ) * v ^ (1 / 2 : ℝ) ≤ w ↔ u * v ≤ w ^ 2 := by
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul hu,
    Real.sqrt_le_iff]
  simp only [hw, true_and]

private lemma momentWidth_sqPL {f g h : Vec k → ℝ}
    (fn : ∀ y, 0 ≤ f y) (gn : ∀ y, 0 ≤ g y) (hn : ∀ y, 0 ≤ h y)
    (fm : Measurable f) (gm : Measurable g) (hm : Measurable h)
    (fi : Integrable f) (gi : Integrable g) (hi : Integrable h)
    (hc : ∀ y z, f y * g z ≤
      h ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z) ^ 2) :
    (∫ y, f y) * (∫ y, g y) ≤ (∫ y, h y) ^ 2 := by
  apply (momentWidth_half (integral_nonneg fn) (integral_nonneg gn)
    (integral_nonneg hn)).mp
  apply momentWidth_PL (by norm_num) (by norm_num) (by norm_num)
    fn gn hn fm gm hm fi gi hi
  intro y z
  exact (momentWidth_half (fn y) (gn z) (hn _)).mpr (hc y z)

private def momentWidth_proj (v : Vec k) : Vec k →ₗ[ℝ] ℝ where
  toFun y := ∑ i, v i * y i
  map_add' := by
    intro x y
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' := by
    intro c y
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

private def momentWidth_cut (L : Vec k →ₗ[ℝ] ℝ) (s : ℝ)
    (f : Vec k → ℝ) (y : Vec k) : ℝ :=
  if s ≤ L y then f y else 0

private def momentWidth_tail (f : Vec k → ℝ) (L : Vec k →ₗ[ℝ] ℝ) (s : ℝ) : ℝ :=
  ∫ y, momentWidth_cut L s f y

private def momentWidth_level (D : ℝ) : ℝ :=
  Real.exp (-(D + 1024))

private def momentWidth_set (f : Vec k → ℝ) (L : Vec k →ₗ[ℝ] ℝ) (D : ℝ) :
    Set ℝ :=
  {s | momentWidth_level D ≤ momentWidth_tail f L s}

private def momentWidth_q (f : Vec k → ℝ) (L : Vec k →ₗ[ℝ] ℝ) (D : ℝ) : ℝ :=
  sSup (momentWidth_set f L D)

private def momentWidth_mom (f : Vec k → ℝ) (L : Vec k →ₗ[ℝ] ℝ)
    (m σ : ℝ) : Prop :=
  ∀ a : ℝ, Integrable (fun y => (L y - a) ^ 2 * f y) ∧
    (∫ y, (L y - a) ^ 2 * f y) = σ ^ 2 + (m - a) ^ 2

private lemma momentWidth_level_pos (D : ℝ) : 0 < momentWidth_level D :=
  Real.exp_pos _

private lemma momentWidth_level_le {D : ℝ} (hD : 0 ≤ D) :
    momentWidth_level D ≤ 1 / 1024 := by
  unfold momentWidth_level
  rw [Real.exp_neg, inv_eq_one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  linarith [Real.add_one_le_exp (D + 1024)]

private lemma momentWidth_cut_nonneg {f : Vec k → ℝ} (hn : ∀ y, 0 ≤ f y)
    (L : Vec k →ₗ[ℝ] ℝ) (s : ℝ) (y : Vec k) :
    0 ≤ momentWidth_cut L s f y := by
  unfold momentWidth_cut
  split
  · exact hn y
  · exact le_rfl

private lemma momentWidth_cut_measurable {f : Vec k → ℝ} (hm : Measurable f)
    (L : Vec k →ₗ[ℝ] ℝ) (s : ℝ) :
    Measurable (momentWidth_cut L s f) := by
  unfold momentWidth_cut
  exact Measurable.ite
    (measurableSet_le measurable_const L.continuous_of_finiteDimensional.measurable)
    hm measurable_const

private lemma momentWidth_cut_integrable {f : Vec k → ℝ} (hi : Integrable f)
    (L : Vec k →ₗ[ℝ] ℝ) (s : ℝ) :
    Integrable (momentWidth_cut L s f) := by
  have hs : MeasurableSet {y | s ≤ L y} :=
    measurableSet_le measurable_const L.continuous_of_finiteDimensional.measurable
  have he : momentWidth_cut L s f = {y | s ≤ L y}.indicator f := by
    funext y
    by_cases hy : s ≤ L y <;> simp [momentWidth_cut, hy]
  rw [he]
  exact hi.indicator hs

private lemma momentWidth_tail_antitone {f : Vec k → ℝ}
    (hn : ∀ y, 0 ≤ f y) (hi : Integrable f)
    (L : Vec k →ₗ[ℝ] ℝ) :
    Antitone (momentWidth_tail f L) := by
  intro s t hst
  apply integral_mono (momentWidth_cut_integrable hi L t)
    (momentWidth_cut_integrable hi L s)
  intro y
  by_cases h : t ≤ L y
  · simp [momentWidth_cut, h, hst.trans h]
  · simpa [momentWidth_cut, h] using momentWidth_cut_nonneg hn L s y

private lemma momentWidth_cover {f : Vec k → ℝ}
    (hn : ∀ y, 0 ≤ f y) (hi : Integrable f) (hmass : (∫ y, f y) = 1)
    (L : Vec k →ₗ[ℝ] ℝ) (a b : ℝ) (hab : a + b ≤ 0) :
    1 ≤ momentWidth_tail f L a + momentWidth_tail f (-L) b := by
  unfold momentWidth_tail
  rw [← integral_add (momentWidth_cut_integrable hi L a)
    (momentWidth_cut_integrable hi (-L) b), ← hmass]
  apply integral_mono hi
    ((momentWidth_cut_integrable hi L a).add (momentWidth_cut_integrable hi (-L) b))
  intro y
  change f y ≤ momentWidth_cut L a f y + momentWidth_cut (-L) b f y
  by_cases h : a ≤ L y
  · rw [show momentWidth_cut L a f y = f y by simp [momentWidth_cut, h]]
    exact le_add_of_nonneg_right (momentWidth_cut_nonneg hn _ _ _)
  · have h' : b ≤ -L y := by linarith
    simp [momentWidth_cut, h, h']

private lemma momentWidth_tail_PL {f g h : Vec k → ℝ} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (fn : ∀ y, 0 ≤ f y) (gn : ∀ y, 0 ≤ g y) (hn : ∀ y, 0 ≤ h y)
    (fm : Measurable f) (gm : Measurable g) (hm : Measurable h)
    (fi : Integrable f) (gi : Integrable g) (hi : Integrable h)
    (hc : ∀ y z, f y ^ a * g z ^ b ≤ h (a • y + b • z))
    (L : Vec k →ₗ[ℝ] ℝ) (s t : ℝ) :
    momentWidth_tail f L s ^ a * momentWidth_tail g L t ^ b ≤
      momentWidth_tail h L (a * s + b * t) := by
  apply momentWidth_PL ha hb hab
    (momentWidth_cut_nonneg fn L s) (momentWidth_cut_nonneg gn L t)
    (momentWidth_cut_nonneg hn L (a * s + b * t))
    (momentWidth_cut_measurable fm L s) (momentWidth_cut_measurable gm L t)
    (momentWidth_cut_measurable hm L (a * s + b * t))
    (momentWidth_cut_integrable fi L s) (momentWidth_cut_integrable gi L t)
    (momentWidth_cut_integrable hi L (a * s + b * t))
  intro y z
  by_cases hy : s ≤ L y
  · by_cases hz : t ≤ L z
    · have hcomb : a * s + b * t ≤ L (a • y + b • z) := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left hy ha.le)
          (mul_le_mul_of_nonneg_left hz hb.le)
      simpa only [momentWidth_cut, if_pos hy, if_pos hz, if_pos hcomb] using hc y z
    · rw [show momentWidth_cut L t g z = 0 by simp [momentWidth_cut, hz],
        Real.zero_rpow hb.ne', mul_zero]
      exact momentWidth_cut_nonneg hn _ _ _
  · rw [show momentWidth_cut L s f y = 0 by simp [momentWidth_cut, hy],
      Real.zero_rpow ha.ne', zero_mul]
    exact momentWidth_cut_nonneg hn _ _ _

private lemma momentWidth_tail_lc {f : Vec k → ℝ}
    (hn : ∀ y, 0 ≤ f y) (hm : Measurable f) (hc : LogConcave f)
    (hi : Integrable f) (L : Vec k →ₗ[ℝ] ℝ)
    (s t u : ℝ) (hu : 0 < u) (hu' : u < 1) :
    momentWidth_tail f L s ^ (1 - u) * momentWidth_tail f L t ^ u ≤
      momentWidth_tail f L ((1 - u) * s + u * t) := by
  exact momentWidth_tail_PL (sub_pos.mpr hu') hu (by ring)
    hn hn hn hm hm hm hi hi hi (fun y z => hc y z u hu hu') L s t

private lemma momentWidth_mom_neg {f : Vec k → ℝ} {L : Vec k →ₗ[ℝ] ℝ}
    {m σ : ℝ} (h : momentWidth_mom f L m σ) :
    momentWidth_mom f (-L) (-m) σ := by
  intro a
  have he : (fun y => ((-L) y - a) ^ 2 * f y) =
      fun y => (L y - -a) ^ 2 * f y := by
    funext y
    change (-L y - a) ^ 2 * f y = _
    ring
  rw [he, show (-m - a) ^ 2 = (m - -a) ^ 2 by ring]
  exact h (-a)

private lemma momentWidth_cheb {f : Vec k → ℝ} {L : Vec k →ₗ[ℝ] ℝ}
    {m σ : ℝ} (hn : ∀ y, 0 ≤ f y) (hi : Integrable f)
    (hσ : 0 < σ) (h : momentWidth_mom f L m σ) :
    momentWidth_tail f L (m + 4 * σ) ≤ 1 / 16 := by
  have H : (4 * σ) ^ 2 * momentWidth_tail f L (m + 4 * σ) ≤
      ∫ y, (L y - m) ^ 2 * f y := by
    unfold momentWidth_tail
    rw [← integral_const_mul]
    apply integral_mono
      ((momentWidth_cut_integrable hi L (m + 4 * σ)).const_mul _) (h m).1
    intro y
    change (4 * σ) ^ 2 * momentWidth_cut L (m + 4 * σ) f y ≤ _
    unfold momentWidth_cut
    split
    · rename_i hy
      apply mul_le_mul_of_nonneg_right _ (hn y)
      nlinarith [mul_nonneg (show 0 ≤ L y - m - 4 * σ by linarith)
        (show 0 ≤ L y - m + 4 * σ by linarith)]
    · rw [mul_zero]
      exact mul_nonneg (sq_nonneg _) (hn y)
  rw [(h m).2, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero] at H
  apply le_of_mul_le_mul_left _ (show 0 < (4 * σ) ^ 2 by positivity)
  linarith

private lemma momentWidth_near {f : Vec k → ℝ} {L : Vec k →ₗ[ℝ] ℝ}
    {m σ : ℝ} (hn : ∀ y, 0 ≤ f y) (hi : Integrable f)
    (hmass : (∫ y, f y) = 1) (hσ : 0 < σ) (h : momentWidth_mom f L m σ) :
    1 / 2 ≤ momentWidth_tail f L (m - 4 * σ) := by
  have H := momentWidth_cover hn hi hmass L (m - 4 * σ) (-m + 4 * σ)
    (by linarith)
  have H' := momentWidth_cheb hn hi hσ (momentWidth_mom_neg h)
  linarith

private lemma momentWidth_interp {D : ℝ} (hD : 0 ≤ D) :
    let t := 1 / (2 * (D + 1024))
    0 < t ∧ t < 1 ∧
      (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 - t) * momentWidth_level D ^ t := by
  let t := 1 / (2 * (D + 1024))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1 := by
    unfold t
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (D + 1024))]
    linarith
  refine ⟨ht, ht', ?_⟩
  have hleft : (1 / 2 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 - t) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge
        (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
        (show 1 - t ≤ 1 by linarith))
  have hright : (1 / 2 : ℝ) ≤ momentWidth_level D ^ t := by
    unfold momentWidth_level
    rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]
    have he : -(D + 1024) * t = -(1 / 2 : ℝ) := by
      have hd : D + 1024 ≠ 0 := by linarith
      unfold t
      field_simp
      <;> ring
    rw [he]
    linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
  change (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 - t) * momentWidth_level D ^ t
  nlinarith [mul_le_mul hleft hright (by norm_num)
    (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (1 - t))]

private lemma momentWidth_upper {f : Vec k → ℝ} {L : Vec k →ₗ[ℝ] ℝ}
    {m σ D : ℝ} (hn : ∀ y, 0 ≤ f y) (hm : Measurable f)
    (hc : LogConcave f) (hi : Integrable f) (hmass : (∫ y, f y) = 1)
    (hσ : 0 < σ) (h : momentWidth_mom f L m σ) (hD : 0 ≤ D)
    {s : ℝ} (hs : s ∈ momentWidth_set f L D) :
    s ≤ m + 16384 * (1 + D) * σ := by
  let t := 1 / (2 * (D + 1024))
  obtain ⟨ht, ht', hinterp⟩ := momentWidth_interp hD
  change 0 < t at ht
  change t < 1 at ht'
  change (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) ^ (1 - t) * momentWidth_level D ^ t at hinterp
  change momentWidth_level D ≤ momentWidth_tail f L s at hs
  have hnear := momentWidth_near hn hi hmass hσ h
  have H : (1 / 4 : ℝ) ≤
      momentWidth_tail f L ((1 - t) * (m - 4 * σ) + t * s) := by
    refine hinterp.trans (le_trans ?_
      (momentWidth_tail_lc hn hm hc hi L (m - 4 * σ) s t ht ht'))
    exact mul_le_mul
      (Real.rpow_le_rpow (by norm_num) hnear (by linarith))
      (Real.rpow_le_rpow (momentWidth_level_pos D).le hs ht.le)
      (Real.rpow_nonneg (momentWidth_level_pos D).le _)
      (Real.rpow_nonneg (by linarith) _)
  by_contra! hfar
  have hd : 0 < 2 * (D + 1024) := by positivity
  have H1 : 8 * σ ≤ (s - (m - 4 * σ)) / (2 * (D + 1024)) := by
    rw [le_div_iff₀ hd]
    nlinarith [mul_nonneg hD hσ.le]
  have H2 : m + 4 * σ ≤ (1 - t) * (m - 4 * σ) + t * s := by
    have he : (1 - t) * (m - 4 * σ) + t * s =
        m - 4 * σ + (s - (m - 4 * σ)) / (2 * (D + 1024)) := by
      unfold t
      ring
    rw [he]
    linarith
  have H3 := momentWidth_tail_antitone hn hi L H2
  have H4 := momentWidth_cheb hn hi hσ h
  linarith

private lemma momentWidth_set_bounds {f : Vec k → ℝ} {L : Vec k →ₗ[ℝ] ℝ}
    {m σ D : ℝ} (hn : ∀ y, 0 ≤ f y) (hm : Measurable f)
    (hc : LogConcave f) (hi : Integrable f) (hmass : (∫ y, f y) = 1)
    (hσ : 0 < σ) (h : momentWidth_mom f L m σ) (hD : 0 ≤ D) :
    (momentWidth_set f L D).Nonempty ∧ BddAbove (momentWidth_set f L D) ∧
      momentWidth_q f L D ≤ m + 16384 * (1 + D) * σ := by
  have he : (momentWidth_set f L D).Nonempty := by
    refine ⟨m - 4 * σ, ?_⟩
    change momentWidth_level D ≤ momentWidth_tail f L (m - 4 * σ)
    linarith [momentWidth_level_le hD, momentWidth_near hn hi hmass hσ h]
  have hb : ∀ s ∈ momentWidth_set f L D, s ≤ m + 16384 * (1 + D) * σ :=
    fun _ hs => momentWidth_upper hn hm hc hi hmass hσ h hD hs
  exact ⟨he, ⟨_, hb⟩, csSup_le he hb⟩

private lemma momentWidth_beyond {f : Vec k → ℝ} {L : Vec k →ₗ[ℝ] ℝ}
    {D a : ℝ} (hD : 0 ≤ D) (hb : BddAbove (momentWidth_set f L D))
    (ha : momentWidth_q f L D < a) :
    momentWidth_tail f L a ≤ 1 / 1024 := by
  have hnot : a ∉ momentWidth_set f L D := by
    intro h
    exact (not_le_of_gt ha) (le_csSup hb h)
  change ¬ momentWidth_level D ≤ momentWidth_tail f L a at hnot
  exact (lt_of_not_ge hnot).le.trans (momentWidth_level_le hD)

private lemma momentWidth_mid_arithmetic {u v D : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ 2 * v) (hD : 0 ≤ D) :
    u ^ 2 * (1024 * D) ≤ (v ^ 2 + 1024 * D) ^ 2 := by
  have hv : 0 ≤ v := by linarith
  have h1 : u ^ 2 ≤ (2 * v) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr huv) (show 0 ≤ 2 * v + u by linarith)]
  calc
    u ^ 2 * (1024 * D) ≤ (2 * v) ^ 2 * (1024 * D) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ (v ^ 2 + 1024 * D) ^ 2 := by
      nlinarith only [sq_nonneg (v ^ 2 - 1024 * D)]

private lemma momentWidth_weighted_point {f : Vec k → ℝ}
    (hn : ∀ y, 0 ≤ f y) (hc : LogConcave f)
    (L : Vec k →ₗ[ℝ] ℝ) (a b D : ℝ) (hD : 0 ≤ D) (y z : Vec k) :
    momentWidth_cut L (a + (a + b))
        (fun x => (L x - (a + (a + b))) ^ 2 * f x) y *
      (1024 * D * momentWidth_cut L (-b) f z) ≤
      ((L ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z) - a) ^ 2 *
        f ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z) +
        1024 * D * momentWidth_cut L a f
          ((1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z)) ^ 2 := by
  let x := (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z
  have hx : L x = (1 / 2 : ℝ) * L y + (1 / 2 : ℝ) * L z := by
    unfold x
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  change momentWidth_cut L (a + (a + b))
      (fun w => (L w - (a + (a + b))) ^ 2 * f w) y *
      (1024 * D * momentWidth_cut L (-b) f z) ≤
    ((L x - a) ^ 2 * f x + 1024 * D * momentWidth_cut L a f x) ^ 2
  by_cases hy : a + (a + b) ≤ L y
  · by_cases hz : -b ≤ L z
    · have hxa : a ≤ L x := by linarith
      have hlog : f y * f z ≤ f x ^ 2 := by
        apply (momentWidth_half (hn y) (hn z) (hn x)).mp
        have H := hc y z (1 / 2) (by norm_num) (by norm_num)
        norm_num at H
        exact H
      have har := momentWidth_mid_arithmetic
        (u := L y - (a + (a + b))) (v := L x - a)
        (by linarith) (by linarith) hD
      simp only [momentWidth_cut, if_pos hy, if_pos hz, if_pos hxa]
      calc
        _ = ((L y - (a + (a + b))) ^ 2 * (1024 * D)) * (f y * f z) := by ring
        _ ≤ ((L x - a) ^ 2 + 1024 * D) ^ 2 * f x ^ 2 :=
          mul_le_mul har hlog (mul_nonneg (hn y) (hn z)) (sq_nonneg _)
        _ = _ := by ring
    · rw [show momentWidth_cut L (-b) f z = 0 by simp [momentWidth_cut, hz],
        mul_zero, mul_zero]
      exact sq_nonneg _
  · rw [show momentWidth_cut L (a + (a + b))
        (fun w => (L w - (a + (a + b))) ^ 2 * f w) y = 0 by
          simp [momentWidth_cut, hy], zero_mul]
    exact sq_nonneg _

private lemma momentWidth_weighted_numeric {A D P Q : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hP : 1 / 2 ≤ P)
    (hQ : 0 ≤ Q) (hQ' : Q ≤ 1 / 1024)
    (H : D * (1024 * D * P) ≤ (A + 1024 * D * Q) ^ 2) :
    15 * D ≤ A := by
  have h1 : 16 ^ 2 * D ^ 2 ≤ D * (1024 * D * P) := by
    nlinarith only [mul_nonneg (sq_nonneg D) (sub_nonneg.mpr hP), sq_nonneg D]
  have h2 : 1024 * D * Q ≤ D := by
    nlinarith only [mul_le_mul_of_nonneg_left hQ' hD]
  have h3 : 0 ≤ A + 1024 * D * Q := by positivity
  have h4 : (16 * D) ^ 2 ≤ (A + 1024 * D * Q) ^ 2 := by
    nlinarith only [h1, H]
  have h5 : 16 * D ≤ A + 1024 * D * Q := by
    by_contra! ht
    nlinarith only [h4, mul_pos (sub_pos.mpr ht)
      (show 0 < 16 * D + (A + 1024 * D * Q) by linarith)]
  linarith

private lemma momentWidth_weighted_tail {f : Vec k → ℝ} {L : Vec k →ₗ[ℝ] ℝ}
    {m σ : ℝ} (hn : ∀ y, 0 ≤ f y) (hm : Measurable f)
    (hc : LogConcave f) (hi : Integrable f) (hmass : (∫ y, f y) = 1)
    (h : momentWidth_mom f L m σ) (a b : ℝ)
    (ha : momentWidth_tail f L a ≤ 1 / 1024)
    (hb : momentWidth_tail f (-L) b ≤ 1 / 1024) :
    15 * (∫ y, momentWidth_cut L (a + (a + b))
      (fun x => (L x - (a + (a + b))) ^ 2 * f x) y) ≤
      σ ^ 2 + (m - a) ^ 2 := by
  let c := a + (a + b)
  let F := momentWidth_cut L c (fun x => (L x - c) ^ 2 * f x)
  let D := ∫ y, F y
  let G := fun y => 1024 * D * momentWidth_cut L (-b) f y
  let H := fun y => (L y - a) ^ 2 * f y + 1024 * D * momentWidth_cut L a f y
  have hL : Measurable L := L.continuous_of_finiteDimensional.measurable
  have Fn : ∀ y, 0 ≤ F y :=
    momentWidth_cut_nonneg (fun y => mul_nonneg (sq_nonneg _) (hn y)) L c
  have Dn : 0 ≤ D := integral_nonneg Fn
  have Gn : ∀ y, 0 ≤ G y := fun y =>
    mul_nonneg (by positivity) (momentWidth_cut_nonneg hn L (-b) y)
  have Hn : ∀ y, 0 ≤ H y := fun y =>
    add_nonneg (mul_nonneg (sq_nonneg _) (hn y))
      (mul_nonneg (by positivity) (momentWidth_cut_nonneg hn L a y))
  have Fm : Measurable F :=
    momentWidth_cut_measurable (((hL.sub measurable_const).pow_const 2).mul hm) L c
  have Gm : Measurable G :=
    measurable_const.mul (momentWidth_cut_measurable hm L (-b))
  have Hm : Measurable H :=
    (((hL.sub measurable_const).pow_const 2).mul hm).add
      (measurable_const.mul (momentWidth_cut_measurable hm L a))
  have Fi : Integrable F := momentWidth_cut_integrable (h c).1 L c
  have Gi : Integrable G :=
    (momentWidth_cut_integrable hi L (-b)).const_mul _
  have Hi : Integrable H :=
    (h a).1.add ((momentWidth_cut_integrable hi L a).const_mul _)
  have hPL := momentWidth_sqPL Fn Gn Hn Fm Gm Hm Fi Gi Hi
    (fun y z => momentWidth_weighted_point hn hc L a b D Dn y z)
  have hG : (∫ y, G y) = 1024 * D * momentWidth_tail f L (-b) := by
    unfold G momentWidth_tail
    rw [integral_const_mul]
  have hH : (∫ y, H y) =
      σ ^ 2 + (m - a) ^ 2 + 1024 * D * momentWidth_tail f L a := by
    unfold H momentWidth_tail
    rw [integral_add (h a).1 ((momentWidth_cut_integrable hi L a).const_mul _),
      (h a).2, integral_const_mul]
  rw [hG, hH] at hPL
  have hbase : 1 / 2 ≤ momentWidth_tail f L (-b) := by
    have hcov := momentWidth_cover hn hi hmass L (-b) b (by linarith)
    linarith
  exact momentWidth_weighted_numeric
    (A := σ ^ 2 + (m - a) ^ 2) (D := D)
    (P := momentWidth_tail f L (-b)) (Q := momentWidth_tail f L a)
    (by positivity) Dn hbase
    (integral_nonneg (momentWidth_cut_nonneg hn L a)) ha hPL

private lemma momentWidth_two_sides (u a b : ℝ) (hw : 0 ≤ a + b) :
    (u - a) ^ 2 + (-u - b) ^ 2 ≤
      4 * ((if a + (a + b) ≤ u then (u - (a + (a + b))) ^ 2 else 0) +
        (if b + (b + a) ≤ -u then (-u - (b + (b + a))) ^ 2 else 0)) +
      16 * (a + b) ^ 2 := by
  by_cases h1 : a + (a + b) ≤ u
  · rw [if_pos h1]
    have hz : 0 ≤ (if b + (b + a) ≤ -u then (-u - (b + (b + a))) ^ 2 else 0) := by
      split
      · exact sq_nonneg _
      · exact le_rfl
    nlinarith only [hz, sq_nonneg (u - (a + (a + b)) - (a + b)),
      sq_nonneg (u - (a + (a + b)) - 2 * (a + b)), sq_nonneg (a + b)]
  · rw [if_neg h1]
    by_cases h2 : b + (b + a) ≤ -u
    · rw [if_pos h2]
      nlinarith only [sq_nonneg (-u - (b + (b + a)) - (a + b)),
        sq_nonneg (-u - (b + (b + a)) - 2 * (a + b)), sq_nonneg (a + b)]
    · rw [if_neg h2]
      have hu : (u - a) ^ 2 ≤ (2 * (a + b)) ^ 2 := by
        nlinarith only [mul_nonneg
          (show 0 ≤ 2 * (a + b) - (u - a) by linarith)
          (show 0 ≤ 2 * (a + b) + (u - a) by linarith)]
      have hv : (-u - b) ^ 2 ≤ (2 * (a + b)) ^ 2 := by
        nlinarith only [mul_nonneg
          (show 0 ≤ 2 * (a + b) - (-u - b) by linarith)
          (show 0 ≤ 2 * (a + b) + (-u - b) by linarith)]
      nlinarith only [hu, hv, sq_nonneg (a + b)]

private lemma momentWidth_two_sides_integral {f : Vec k → ℝ}
    {L : Vec k →ₗ[ℝ] ℝ} {m σ : ℝ}
    (hn : ∀ y, 0 ≤ f y) (hi : Integrable f) (hmass : (∫ y, f y) = 1)
    (h : momentWidth_mom f L m σ) (a b : ℝ) (hw : 0 ≤ a + b) :
    (σ ^ 2 + (m - a) ^ 2) + (σ ^ 2 + (-m - b) ^ 2) ≤
      4 * ((∫ y, momentWidth_cut L (a + (a + b))
        (fun x => (L x - (a + (a + b))) ^ 2 * f x) y) +
        (∫ y, momentWidth_cut (-L) (b + (b + a))
        (fun x => ((-L) x - (b + (b + a))) ^ 2 * f x) y)) +
      16 * (a + b) ^ 2 := by
  let A := fun y => (L y - a) ^ 2 * f y
  let B := fun y => ((-L) y - b) ^ 2 * f y
  let F := momentWidth_cut L (a + (a + b))
    (fun x => (L x - (a + (a + b))) ^ 2 * f x)
  let G := momentWidth_cut (-L) (b + (b + a))
    (fun x => ((-L) x - (b + (b + a))) ^ 2 * f x)
  have h' := momentWidth_mom_neg h
  have Ai : Integrable A := (h a).1
  have Bi : Integrable B := (h' b).1
  have Fi : Integrable F :=
    momentWidth_cut_integrable (h (a + (a + b))).1 L _
  have Gi : Integrable G :=
    momentWidth_cut_integrable (h' (b + (b + a))).1 (-L) _
  have H : (∫ y, A y + B y) ≤
      ∫ y, 4 * (F y + G y) + (16 * (a + b) ^ 2) * f y := by
    apply integral_mono (Ai.add Bi)
      (((Fi.add Gi).const_mul 4).add (hi.const_mul _))
    intro y
    change A y + B y ≤ 4 * (F y + G y) + 16 * (a + b) ^ 2 * f y
    have hp := mul_le_mul_of_nonneg_right (momentWidth_two_sides (L y) a b hw) (hn y)
    unfold A B F G momentWidth_cut
    simp only [LinearMap.neg_apply]
    split_ifs at hp ⊢ <;> nlinarith only [hp]
  have hFG : Integrable (fun y => F y + G y) := Fi.add Gi
  have hFG4 : Integrable (fun y => 4 * (F y + G y)) := hFG.const_mul 4
  rw [integral_add Ai Bi,
    integral_add hFG4 (hi.const_mul (16 * (a + b) ^ 2)),
    integral_const_mul, integral_add Fi Gi, integral_const_mul, hmass, mul_one] at H
  have hA : (∫ y, A y) = σ ^ 2 + (m - a) ^ 2 := (h a).2
  have hB : (∫ y, B y) = σ ^ 2 + (-m - b) ^ 2 := (h' b).2
  rw [hA, hB] at H
  exact H

private lemma momentWidth_lower_at {f : Vec k → ℝ} {L : Vec k →ₗ[ℝ] ℝ}
    {m σ : ℝ} (hn : ∀ y, 0 ≤ f y) (hm : Measurable f)
    (hc : LogConcave f) (hi : Integrable f) (hmass : (∫ y, f y) = 1)
    (hσ : 0 < σ) (h : momentWidth_mom f L m σ) (a b : ℝ)
    (ha : momentWidth_tail f L a ≤ 1 / 1024)
    (hb : momentWidth_tail f (-L) b ≤ 1 / 1024) :
    (1 / 4 : ℝ) * σ ≤ a + b := by
  have hw : 0 < a + b := by
    by_contra! hbad
    linarith [momentWidth_cover hn hi hmass L a b hbad]
  have H1 := momentWidth_weighted_tail hn hm hc hi hmass h a b ha hb
  have H2 := momentWidth_weighted_tail hn hm hc hi hmass
    (momentWidth_mom_neg h) b a hb (by simpa using ha)
  have H3 := momentWidth_two_sides_integral hn hi hmass h a b hw.le
  have hsq : σ ^ 2 ≤ 16 * (a + b) ^ 2 := by
    linarith [sq_nonneg (m - a), sq_nonneg (-m - b), sq_nonneg (a + b)]
  by_contra! hbad
  have hpos : 0 < (σ - 4 * (a + b)) * (σ + 4 * (a + b)) :=
    mul_pos (by linarith) (by linarith)
  nlinarith only [hpos, hsq]

private lemma momentWidth_lower {f : Vec k → ℝ} {L : Vec k →ₗ[ℝ] ℝ}
    {m σ D : ℝ} (hn : ∀ y, 0 ≤ f y) (hm : Measurable f)
    (hc : LogConcave f) (hi : Integrable f) (hmass : (∫ y, f y) = 1)
    (hσ : 0 < σ) (h : momentWidth_mom f L m σ) (hD : 0 ≤ D)
    (hp : BddAbove (momentWidth_set f L D))
    (hn' : BddAbove (momentWidth_set f (-L) D)) :
    (1 / 4 : ℝ) * σ ≤ momentWidth_q f L D + momentWidth_q f (-L) D := by
  by_contra! hbad
  let η := ((1 / 4 : ℝ) * σ - (momentWidth_q f L D + momentWidth_q f (-L) D)) / 4
  have hη : 0 < η := by unfold η; linarith
  have ha := momentWidth_beyond hD hp
    (show momentWidth_q f L D < momentWidth_q f L D + η by linarith)
  have hb := momentWidth_beyond hD hn'
    (show momentWidth_q f (-L) D < momentWidth_q f (-L) D + η by linarith)
  have H := momentWidth_lower_at hn hm hc hi hmass hσ h _ _ ha hb
  unfold η at H
  linarith

private lemma momentWidth_sum {ι : Type*} (s : Finset ι)
    (F : ι → Vec k → ℝ) (h : ∀ i, Integrable (F i)) :
    Integrable (fun y => ∑ i ∈ s, F i y) ∧
    (∫ y, ∑ i ∈ s, F i y) = ∑ i ∈ s, ∫ y, F i y := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨(h i).add ih.1, by rw [integral_add (h i) ih.1, ih.2]⟩

private lemma momentWidth_projected_first {f : Vec k → ℝ}
    (hf : LogConcaveEntropy278.Law volume f)
    (h2 : LogConcaveEntropy278.Affine.FiniteSecondMoments f) (v : Vec k) :
    Integrable (fun y => (momentWidth_proj v y - momentWidth_proj v (mean f)) * f y) ∧
      (∫ y, (momentWidth_proj v y - momentWidth_proj v (mean f)) * f y) = 0 := by
  let F := fun (i : Fin k) (y : Vec k) => v i * ((y - mean f) i * f y)
  have hF : ∀ i, Integrable (F i) := by
    intro i
    exact (LogConcaveEntropy278.Affine.integrable_centered_coord hf h2 i).const_mul _
  have he : (fun y => (momentWidth_proj v y - momentWidth_proj v (mean f)) * f y) =
      fun y => ∑ i, F i y := by
    funext y
    change ((∑ i, v i * y i) - ∑ i, v i * mean f i) * f y = _
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    unfold F
    rw [Pi.sub_apply]
    ring
  rw [he]
  obtain ⟨hi, heq⟩ := momentWidth_sum Finset.univ F hF
  refine ⟨hi, heq.trans ?_⟩
  apply Finset.sum_eq_zero
  intro i _
  unfold F
  rw [integral_const_mul]
  have hz : (∫ y, (y - mean f) i * f y) = 0 :=
    LogConcaveEntropy278.Affine.integral_centered_coord hf h2 i
  rw [hz, mul_zero]

private lemma momentWidth_projected_second {f : Vec k → ℝ}
    (hf : LogConcaveEntropy278.Law volume f)
    (h2 : LogConcaveEntropy278.Affine.FiniteSecondMoments f) (v : Vec k) :
    Integrable (fun y => (momentWidth_proj v y - momentWidth_proj v (mean f)) ^ 2 * f y) ∧
      (∫ y, (momentWidth_proj v y - momentWidth_proj v (mean f)) ^ 2 * f y) =
        quad (cov f) v := by
  let F := fun (i j : Fin k) (y : Vec k) =>
    v i * ((y - mean f) i * (y - mean f) j * f y) * v j
  have hF : ∀ i j, Integrable (F i j) := by
    intro i j
    exact ((LogConcaveEntropy278.Affine.integrable_shifted_mul hf h2
      (mean f) i j).const_mul (v i)).mul_const (v j)
  have he : (fun y => (momentWidth_proj v y - momentWidth_proj v (mean f)) ^ 2 * f y) =
      fun y => ∑ i, ∑ j, F i j y := by
    funext y
    have hp : momentWidth_proj v y - momentWidth_proj v (mean f) =
        ∑ i, v i * (y - mean f) i := by
      change (∑ i, v i * y i) - ∑ i, v i * mean f i = _
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hp, pow_two, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    unfold F
    ring
  rw [he]
  have hrow (i : Fin k) := momentWidth_sum Finset.univ (F i) (hF i)
  have htotal := momentWidth_sum Finset.univ
    (fun i y => ∑ j, F i j y) (fun i => (hrow i).1)
  refine ⟨htotal.1, htotal.2.trans ?_⟩
  unfold quad
  apply Finset.sum_congr rfl
  intro i _
  rw [(hrow i).2]
  apply Finset.sum_congr rfl
  intro j _
  unfold F
  rw [integral_mul_const, integral_const_mul]
  rfl

private lemma momentWidth_quad_pos {A : Mat k} (hA : A.PosDef)
    {v : Vec k} (hv : sqNorm v = 1) : 0 < quad A v := by
  have hv0 : v ≠ 0 := by
    intro he
    subst v
    simp [sqNorm] at hv
  have H : 0 < dotProduct (star v) (Matrix.mulVec A v) := by
    first
    | exact hA.dotProduct_mulVec_pos hv0
    | exact hA.dotProduct_mulVec_pos v hv0
    | exact hA.2 v hv0
  have hs : star v = v := by
    funext i
    change star (v i) = v i
    simp
  rw [hs] at H
  simpa only [quad, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using H

private lemma momentWidth_projection_mom {f : Vec k → ℝ}
    (hf : LogConcaveEntropy278.Law volume f)
    (h2 : LogConcaveEntropy278.Affine.FiniteSecondMoments f)
    (v : Vec k) (hq : 0 < quad (cov f) v) :
    momentWidth_mom f (momentWidth_proj v) (momentWidth_proj v (mean f))
      (Real.sqrt (quad (cov f) v)) := by
  let L := momentWidth_proj v
  let m := L (mean f)
  have h1 := momentWidth_projected_first hf h2 v
  have hsq := momentWidth_projected_second hf h2 v
  intro a
  have he : (fun y => (L y - a) ^ 2 * f y) =
      fun y => (L y - m) ^ 2 * f y +
        (2 * (m - a)) * ((L y - m) * f y) + (m - a) ^ 2 * f y := by
    funext y
    ring
  change Integrable (fun y => (L y - a) ^ 2 * f y) ∧
    (∫ y, (L y - a) ^ 2 * f y) =
      Real.sqrt (quad (cov f) v) ^ 2 + (m - a) ^ 2
  rw [he]
  have hi1 : Integrable (fun y => (L y - m) * f y) := h1.1
  have hi2 : Integrable (fun y => (L y - m) ^ 2 * f y) := hsq.1
  have he1 : (∫ y, (L y - m) * f y) = 0 := h1.2
  have he2 : (∫ y, (L y - m) ^ 2 * f y) = quad (cov f) v := hsq.2
  have hi3 := hi1.const_mul (2 * (m - a))
  have hi4 := hf.integrable.const_mul ((m - a) ^ 2)
  have hi23 : Integrable (fun y => (L y - m) ^ 2 * f y +
      (2 * (m - a)) * ((L y - m) * f y)) := hi2.add hi3
  refine ⟨hi23.add hi4, ?_⟩
  rw [integral_add hi23 hi4, integral_add hi2 hi3,
    integral_const_mul, integral_const_mul, he1, he2, hf.mass,
    Real.sq_sqrt hq.le]
  ring

private lemma momentWidth_fiber_data {p : Vec d × Vec k → ℝ} {r : ℝ}
    (hp : Regular p r) {x : Vec d} (hx : x ∈ box d r)
    (v : Vec k) (hv : sqNorm v = 1) :
    let f := fiber p x
    let L := momentWidth_proj v
    let σ := Real.sqrt (quad (cov f) v)
    (∀ y, 0 ≤ f y) ∧ Measurable f ∧ LogConcave f ∧ Integrable f ∧
      (∫ y, f y) = 1 ∧ 0 < σ ∧ momentWidth_mom f L (L (mean f)) σ := by
  obtain ⟨hn, hm, hc, hmass, hmom, ⟨B, hB⟩, hpd⟩ := hp.fiber_law hx
  have h2 : LogConcaveEntropy278.Affine.FiniteSecondMoments (fiber p x) := by
    intro i
    have hh : Integrable (fun y => sqNorm y * fiber p x y) := by
      simpa only [pow_one] using hmom 1
    apply hh.mono' (((measurable_pi_apply i).pow_const 2).mul hm).aestronglyMeasurable
    filter_upwards with y
    change ‖y i ^ 2 * fiber p x y‖ ≤ sqNorm y * fiber p x y
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg (y i)) (hn y))]
    apply mul_le_mul_of_nonneg_right _ (hn y)
    exact Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
  have hf : LogConcaveEntropy278.Law volume (fiber p x) :=
    LogConcaveEntropy278.Affine.law_of_bounded_finiteSecondMoments hn hmass hB h2
  have hq := momentWidth_quad_pos hpd hv
  exact ⟨hn, hm, hc, hf.integrable, hmass, Real.sqrt_pos.2 hq,
    momentWidth_projection_mom hf h2 v hq⟩

private lemma momentWidth_section_integrable {p : Vec d × Vec k → ℝ} {r : ℝ}
    (hp : Regular p r) {x : Vec d} (hx : x ∈ box d r) :
    Integrable (fun y => p (x, y)) := by
  by_contra h
  have hz : marginal p x = 0 := integral_undef h
  exact (hp.positive x hx).ne' hz

private def momentWidth_threshold (p : Vec d × Vec k → ℝ) (ε : ℝ) : ℝ :=
  Real.exp ((∫ z, Real.log (relDensity p z) ∂cubeProb d) - ε - 1024) / 2 ^ d

private lemma momentWidth_threshold_pos (p : Vec d × Vec k → ℝ) (ε : ℝ) :
    0 < momentWidth_threshold p ε := by
  unfold momentWidth_threshold
  positivity

private lemma momentWidth_threshold_eq {p : Vec d × Vec k → ℝ} {r : ℝ}
    (hp : Regular p r) {x : Vec d} (hx : x ∈ box d r) (ε : ℝ) :
    momentWidth_level (logRatio p x + ε) * marginal p x =
      momentWidth_threshold p ε := by
  have hm := hp.positive x hx
  have hr : 0 < relDensity p x := by
    unfold relDensity
    positivity
  unfold momentWidth_level momentWidth_threshold logRatio
  rw [eq_div_iff (by positivity : (2 : ℝ) ^ d ≠ 0)]
  calc
    _ = Real.exp (-(Real.log (relDensity p x) -
          (∫ z, Real.log (relDensity p z) ∂cubeProb d) + ε + 1024)) *
          relDensity p x := by
      unfold relDensity
      ring
    _ = Real.exp (-(Real.log (relDensity p x) -
          (∫ z, Real.log (relDensity p z) ∂cubeProb d) + ε + 1024)) *
          Real.exp (Real.log (relDensity p x)) := by rw [Real.exp_log hr]
    _ = _ := by
      rw [← Real.exp_add]
      congr 1
      ring

private lemma momentWidth_set_iff {p : Vec d × Vec k → ℝ} {r : ℝ}
    (hp : Regular p r) {x : Vec d} (hx : x ∈ box d r)
    (L : Vec k →ₗ[ℝ] ℝ) (ε s : ℝ) :
    s ∈ momentWidth_set (fiber p x) L (logRatio p x + ε) ↔
      momentWidth_threshold p ε ≤ momentWidth_tail (fun y => p (x, y)) L s := by
  have htail : momentWidth_tail (fiber p x) L s =
      momentWidth_tail (fun y => p (x, y)) L s / marginal p x := by
    have he : momentWidth_cut L s (fiber p x) =
        fun y => momentWidth_cut L s (fun z => p (x, z)) y / marginal p x := by
      funext y
      by_cases h : s ≤ L y <;> simp [momentWidth_cut, fiber, h]
    unfold momentWidth_tail
    rw [he]
    simp only [div_eq_mul_inv, integral_mul_const]
  change momentWidth_level (logRatio p x + ε) ≤
    momentWidth_tail (fiber p x) L s ↔ _
  rw [htail, le_div_iff₀ (hp.positive x hx), momentWidth_threshold_eq hp hx]

private lemma momentWidth_combo {p : Vec d × Vec k → ℝ} {r ε : ℝ}
    (hp : Regular p r) (L : Vec k →ₗ[ℝ] ℝ)
    {x y : Vec d} (hx : x ∈ box d r) (hy : y ∈ box d r)
    {a b s t : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    (hs : s ∈ momentWidth_set (fiber p x) L (logRatio p x + ε))
    (ht : t ∈ momentWidth_set (fiber p y) L (logRatio p y + ε)) :
    a * s + b * t ∈ momentWidth_set (fiber p (a • x + b • y)) L
      (logRatio p (a • x + b • y) + ε) := by
  let z := a • x + b • y
  have hz : z ∈ box d r := hp.logRatio_concave.1 hx hy ha.le hb.le hab
  have hpx := (momentWidth_set_iff hp hx L ε s).mp hs
  have hpy := (momentWidth_set_iff hp hy L ε t).mp ht
  apply (momentWidth_set_iff hp hz L ε (a * s + b * t)).mpr
  have hmeas (w : Vec d) : Measurable (fun u => p (w, u)) :=
    hp.measurable.comp (measurable_const.prodMk measurable_id)
  have hcomb : ∀ u v : Vec k, p (x, u) ^ a * p (y, v) ^ b ≤
      p (z, a • u + b • v) := by
    intro u v
    have H := hp.logConcave (x, u) (y, v) b hb (by linarith)
    rw [show 1 - b = a by linarith] at H
    exact H
  have H := momentWidth_tail_PL
    (f := fun u => p (x, u)) (g := fun u => p (y, u)) (h := fun u => p (z, u))
    ha hb hab (fun u => hp.nonneg _) (fun u => hp.nonneg _) (fun u => hp.nonneg _)
    (hmeas x) (hmeas y) (hmeas z)
    (momentWidth_section_integrable hp hx) (momentWidth_section_integrable hp hy)
    (momentWidth_section_integrable hp hz) hcomb L s t
  have hpos := momentWidth_threshold_pos p ε
  calc
    momentWidth_threshold p ε =
        momentWidth_threshold p ε ^ a * momentWidth_threshold p ε ^ b := by
      rw [← Real.rpow_add hpos, hab, Real.rpow_one]
    _ ≤ _ := (mul_le_mul
      (Real.rpow_le_rpow hpos.le hpx ha.le)
      (Real.rpow_le_rpow hpos.le hpy hb.le)
      (Real.rpow_nonneg hpos.le _)
      (Real.rpow_nonneg (hpos.le.trans hpx) _)).trans H

private lemma momentWidth_sup_concave {S : Vec d → Set ℝ} {r : ℝ}
    (hbox : Convex ℝ (box d r))
    (he : ∀ x ∈ box d r, (S x).Nonempty)
    (hb : ∀ x ∈ box d r, BddAbove (S x))
    (hc : ∀ x ∈ box d r, ∀ y ∈ box d r, ∀ a b : ℝ,
      0 < a → 0 < b → a + b = 1 →
      ∀ s ∈ S x, ∀ t ∈ S y, a * s + b * t ∈ S (a • x + b • y)) :
    ConcaveOn ℝ (box d r) (fun x => sSup (S x)) := by
  refine ⟨hbox, ?_⟩
  intro x hx y hy a b ha hb' hab
  rcases ha.eq_or_lt with hzero | ha'
  · subst a
    have hb1 : b = 1 := by linarith
    subst b
    simp
  rcases hb'.eq_or_lt with hzero | hb''
  · subst b
    have ha1 : a = 1 := by linarith
    subst a
    simp
  simp only [smul_eq_mul]
  have hz := hbox hx hy ha hb' hab
  by_contra! hbad
  let η := (a * sSup (S x) + b * sSup (S y) - sSup (S (a • x + b • y))) / 2
  have hη : 0 < η := by unfold η; linarith
  obtain ⟨s, hs, hs'⟩ := exists_lt_of_lt_csSup (he x hx)
    (show sSup (S x) - η < sSup (S x) by linarith)
  obtain ⟨t, ht, ht'⟩ := exists_lt_of_lt_csSup (he y hy)
    (show sSup (S y) - η < sSup (S y) by linarith)
  have H := le_csSup (hb _ hz) (hc x hx y hy a b ha' hb'' hab s hs t ht)
  have H1 := mul_lt_mul_of_pos_left hs' ha'
  have H2 := mul_lt_mul_of_pos_left ht' hb''
  have H3 : a * η + b * η = η := by rw [← add_mul, hab, one_mul]
  have H4 : 2 * η = a * sSup (S x) + b * sSup (S y) -
      sSup (S (a • x + b • y)) := by unfold η; ring
  linarith

private lemma momentWidth_concave {p : Vec d × Vec k → ℝ} {r ε : ℝ}
    (hp : Regular p r) (L : Vec k →ₗ[ℝ] ℝ)
    (he : ∀ x ∈ box d r, (momentWidth_set (fiber p x) L (logRatio p x + ε)).Nonempty)
    (hb : ∀ x ∈ box d r, BddAbove (momentWidth_set (fiber p x) L (logRatio p x + ε))) :
    ConcaveOn ℝ (box d r)
      (fun x => momentWidth_q (fiber p x) L (logRatio p x + ε)) := by
  apply momentWidth_sup_concave
    (S := fun x => momentWidth_set (fiber p x) L (logRatio p x + ε))
    hp.logRatio_concave.1 he hb
  intro x hx y hy a b ha hb' hab s hs t ht
  exact momentWidth_combo hp L hx hy ha hb' hab hs ht

/-- For every direction there is a positive concave function comparable to the
conditional standard deviation: the length between two quantiles of the projection. -/
theorem exists_width : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (d k : ℕ) (p : Vec d × Vec k → ℝ) (r ε : ℝ), Regular p r → 0 ≤ ε → ε ≤ 1 / 4 →
      (∀ x ∈ box d r, -ε ≤ logRatio p x) → ∀ v : Vec k, sqNorm v = 1 →
        ∃ w : Vec d → ℝ, ConcaveOn ℝ (box d r) w ∧ ∀ x ∈ box d r, 0 < w x ∧
          c * Real.sqrt (quad (cov (fiber p x)) v) ≤ w x ∧
          w x ≤ C * (1 + logRatio p x + ε) * Real.sqrt (quad (cov (fiber p x)) v) := by
  refine ⟨1 / 4, 32768, by norm_num, by norm_num, ?_⟩
  intro d k p r ε hp _ _ hl v hv
  let L := momentWidth_proj v
  let D := fun x => logRatio p x + ε
  let m := fun x => L (mean (fiber p x))
  let σ := fun x => Real.sqrt (quad (cov (fiber p x)) v)
  let q₁ := fun x => momentWidth_q (fiber p x) L (D x)
  let q₂ := fun x => momentWidth_q (fiber p x) (-L) (D x)
  have hD (x : Vec d) (hx : x ∈ box d r) : 0 ≤ D x := by
    unfold D
    linarith [hl x hx]
  have hplus (x : Vec d) (hx : x ∈ box d r) :
      (momentWidth_set (fiber p x) L (D x)).Nonempty ∧
      BddAbove (momentWidth_set (fiber p x) L (D x)) ∧
      q₁ x ≤ m x + 16384 * (1 + D x) * σ x := by
    obtain ⟨hn, hm, hc, hi, hmass, hσ, h⟩ := momentWidth_fiber_data hp hx v hv
    exact momentWidth_set_bounds hn hm hc hi hmass hσ h (hD x hx)
  have hminus (x : Vec d) (hx : x ∈ box d r) :
      (momentWidth_set (fiber p x) (-L) (D x)).Nonempty ∧
      BddAbove (momentWidth_set (fiber p x) (-L) (D x)) ∧
      q₂ x ≤ -m x + 16384 * (1 + D x) * σ x := by
    obtain ⟨hn, hm, hc, hi, hmass, hσ, h⟩ := momentWidth_fiber_data hp hx v hv
    exact momentWidth_set_bounds hn hm hc hi hmass hσ (momentWidth_mom_neg h) (hD x hx)
  have hc₁ : ConcaveOn ℝ (box d r) q₁ :=
    momentWidth_concave (ε := ε) hp L
      (fun x hx => (hplus x hx).1) (fun x hx => (hplus x hx).2.1)
  have hc₂ : ConcaveOn ℝ (box d r) q₂ :=
    momentWidth_concave (ε := ε) hp (-L)
      (fun x hx => (hminus x hx).1) (fun x hx => (hminus x hx).2.1)
  refine ⟨fun x => q₁ x + q₂ x, hc₁.add hc₂, ?_⟩
  intro x hx
  obtain ⟨hn, hm, hc, hi, hmass, hσ, h⟩ := momentWidth_fiber_data hp hx v hv
  have hlow : (1 / 4 : ℝ) * σ x ≤ q₁ x + q₂ x :=
    momentWidth_lower hn hm hc hi hmass hσ h (hD x hx)
      (hplus x hx).2.1 (hminus x hx).2.1
  have hσ' : 0 < σ x := hσ
  refine ⟨lt_of_lt_of_le (mul_pos (by norm_num) hσ') hlow, hlow, ?_⟩
  change q₁ x + q₂ x ≤ 32768 * (1 + logRatio p x + ε) * σ x
  have H1 := (hplus x hx).2.2
  have H2 := (hminus x hx).2.2
  unfold D at H1 H2
  linarith

end CubeMarginal
