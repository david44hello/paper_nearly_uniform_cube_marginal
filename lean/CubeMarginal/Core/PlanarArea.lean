-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

/-- The support function of a planar set in the direction `(cos θ, sin θ)`. -/
def planarSupport (B : Set (Vec 2)) (θ : ℝ) : ℝ :=
  sSup ((fun y : Vec 2 => y 0 * Real.cos θ + y 1 * Real.sin θ) '' B)

-- We use vertical sections and an absolutely continuous area primitive.
-- The estimates below allow the supporting point to jump along a flat edge.

private theorem planarArea_bound {B : Set (Vec 2)} (h : ConvexBody B) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ p ∈ B, |p 0| + |p 1| ≤ R := by
  have hc : Continuous (fun p : Vec 2 => |p 0| + |p 1|) := by
    fun_prop
  obtain ⟨R, hR⟩ := (h.compact.image hc).bddAbove
  refine ⟨|R|, abs_nonneg _, fun p hp => ?_⟩
  have hpR : |p 0| + |p 1| ≤ R := hR ⟨p, hp, rfl⟩
  exact hpR.trans (le_abs_self R)

private theorem planarArea_attains {B : Set (Vec 2)} (h : ConvexBody B) (t : ℝ) :
    ∃ p ∈ B, p 0 * Real.cos t + p 1 * Real.sin t = planarSupport B t ∧
      ∀ q ∈ B, q 0 * Real.cos t + q 1 * Real.sin t ≤ planarSupport B t := by
  let w := fun p : Vec 2 => p 0 * Real.cos t + p 1 * Real.sin t
  have hc : Continuous w := by
    unfold w
    fun_prop
  have hn : B.Nonempty := h.interior_nonempty.mono interior_subset
  obtain ⟨m, hm⟩ := (h.compact.image hc).exists_isGreatest (hn.image w)
  have he : planarSupport B t = m := hm.csSup_eq
  obtain ⟨p, hp, hpm⟩ := hm.1
  refine ⟨p, hp, hpm.trans he.symm, fun q hq => ?_⟩
  rw [he]
  exact hm.2 ⟨q, hq, rfl⟩

private theorem planarArea_rot_bound {x y R : ℝ} (h : |x| + |y| ≤ R) (t : ℝ) :
    |x * Real.cos t + y * Real.sin t| ≤ R ∧
    |y * Real.cos t - x * Real.sin t| ≤ R := by
  have hc (z : ℝ) : |z * Real.cos t| ≤ |z| := by
    rw [abs_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (abs_nonneg z)
  have hs (z : ℝ) : |z * Real.sin t| ≤ |z| := by
    rw [abs_mul]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one t) (abs_nonneg z)
  constructor
  · exact (abs_add_le _ _).trans ((add_le_add (hc x) (hs y)).trans h)
  · exact (abs_sub _ _).trans
      ((add_le_add (hc y) (hs x)).trans (by rwa [add_comm]))

private theorem planarArea_rot_deriv (x y t : ℝ) :
    HasDerivAt (fun r => x * Real.cos r + y * Real.sin r)
      (y * Real.cos t - x * Real.sin t) t ∧
    HasDerivAt (fun r => y * Real.cos r - x * Real.sin r)
      (-(x * Real.cos t + y * Real.sin t)) t := by
  constructor
  · refine (((Real.hasDerivAt_cos t).const_mul x).add
      ((Real.hasDerivAt_sin t).const_mul y)).congr_deriv ?_
    ring
  · refine (((Real.hasDerivAt_cos t).const_mul y).sub
      ((Real.hasDerivAt_sin t).const_mul x)).congr_deriv ?_
    ring

private theorem planarArea_mvt {f v : ℝ → ℝ} {R : ℝ}
    (hd : ∀ t, HasDerivAt f (v t) t) (hb : ∀ t, |v t| ≤ R) (s t : ℝ) :
    f s - f t ≤ R * dist s t := by
  have hh := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := v) (C := R) (s := (univ : Set ℝ))
    (fun x _ => (hd x).hasDerivWithinAt)
    (fun x _ => by simpa only [Real.norm_eq_abs] using hb x)
    convex_univ (mem_univ t) (mem_univ s)
  apply (le_abs_self _).trans
  simpa only [Real.norm_eq_abs, Real.dist_eq] using hh

private theorem planarArea_lipschitz {B : Set (Vec 2)} (h : ConvexBody B)
    {R : ℝ} (hR : ∀ p ∈ B, |p 0| + |p 1| ≤ R) :
    LipschitzWith (Real.toNNReal R) (planarSupport B) := by
  apply LipschitzWith.of_le_add_mul' R
  intro s t
  obtain ⟨p, hp, he, _⟩ := planarArea_attains h s
  obtain ⟨_, _, _, hm⟩ := planarArea_attains h t
  have hd : ∀ r, HasDerivAt
      (fun u => p 0 * Real.cos u + p 1 * Real.sin u)
      (p 1 * Real.cos r - p 0 * Real.sin r) r :=
    fun r => (planarArea_rot_deriv (p 0) (p 1) r).1
  have hb : ∀ r, |p 1 * Real.cos r - p 0 * Real.sin r| ≤ R :=
    fun r => (planarArea_rot_bound (hR p hp) r).2
  have hh := planarArea_mvt hd hb s t
  apply sub_le_iff_le_add'.mp
  rw [← he]
  exact (sub_le_sub_left (hm p hp) _).trans hh

private theorem planarArea_energy_integrable {H : ℝ → ℝ} {C : NNReal}
    (hH : LipschitzWith C H) {a b : ℝ} (hab : a ≤ b) :
    IntervalIntegrable (fun t => H t ^ 2 - deriv H t ^ 2) volume a b := by
  refine ((hH.continuous.pow 2).intervalIntegrable a b).sub ?_
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  refine IntegrableOn.of_bound measure_Ioo_lt_top
    ((measurable_deriv H).pow_const (2 : ℕ)).aestronglyMeasurable
    ((C : ℝ) ^ 2) ?_
  filter_upwards with t
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_le_of_lipschitz hH) _

-- The coordinate projection of a nonempty compact convex set is a closed interval.

private theorem planarArea_projection {A : Set (Vec 2)} (hc : IsCompact A)
    (hv : Convex ℝ A) (hn : A.Nonempty) (i : Fin 2) :
    ∃ a b : ℝ, a ≤ b ∧ (fun p : Vec 2 => p i) '' A = Icc a b := by
  let w := fun p : Vec 2 => p i
  have hw : IsLinearMap ℝ w := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hk : IsCompact (w '' A) := hc.image (continuous_apply i)
  have ho : (w '' A).OrdConnected := (hv.is_linear_image hw).ordConnected
  obtain ⟨a, ha⟩ := hk.exists_isLeast (hn.image w)
  obtain ⟨b, hb⟩ := hk.exists_isGreatest (hn.image w)
  refine ⟨a, b, hb.2 ha.1, Subset.antisymm ?_ (ho.out ha.1 hb.1)⟩
  exact fun x hx => ⟨ha.2 hx, hb.2 hx⟩

private theorem planarArea_sections {B : Set (Vec 2)} (h : ConvexBody B) :
    ∃ (a b : ℝ) (f g : ℝ → ℝ), a ≤ b ∧
      (∀ x ∈ Icc a b, -g x ≤ f x) ∧
      ∀ p : Vec 2, p ∈ B ↔ p 0 ∈ Icc a b ∧ p 1 ∈ Icc (-g (p 0)) (f (p 0)) := by
  have hn : B.Nonempty := h.interior_nonempty.mono interior_subset
  obtain ⟨a, b, hab, hD⟩ := planarArea_projection h.compact h.convex hn 0
  have hs : ∀ x ∈ Icc a b, ∃ c d : ℝ, c ≤ d ∧
      (fun p : Vec 2 => p 1) '' (B ∩ {p : Vec 2 | p 0 = x}) = Icc c d := by
    intro x hx
    have hx' : x ∈ (fun p : Vec 2 => p 0) '' B := by
      rw [hD]
      exact hx
    obtain ⟨p, hp, hpx⟩ := hx'
    have hc : IsClosed {q : Vec 2 | q 0 = x} :=
      isClosed_eq (continuous_apply 0) continuous_const
    have hw : IsLinearMap ℝ (fun q : Vec 2 => q 0) :=
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    have hv : Convex ℝ {q : Vec 2 | q 0 = x} := convex_hyperplane hw x
    exact planarArea_projection (h.compact.inter_right hc) (h.convex.inter hv)
      ⟨p, hp, hpx⟩ 1
  choose! l f hlf hsec using hs
  refine ⟨a, b, f, fun x => -l x, hab, ?_, ?_⟩
  · intro x hx
    simpa only [neg_neg] using hlf x hx
  · intro p
    simp only [neg_neg]
    constructor
    · intro hp
      have hx : p 0 ∈ Icc a b := by
        rw [← hD]
        exact ⟨p, hp, rfl⟩
      refine ⟨hx, ?_⟩
      rw [← hsec (p 0) hx]
      exact ⟨p, ⟨hp, rfl⟩, rfl⟩
    · rintro ⟨hx, hy⟩
      rw [← hsec (p 0) hx] at hy
      obtain ⟨q, ⟨hq, hq0⟩, hq1⟩ := hy
      have he : q = p := by
        funext i
        fin_cases i
        · exact hq0
        · exact hq1
      exact he ▸ hq

private theorem planarArea_volume {B : Set (Vec 2)} (h : ConvexBody B)
    {a b : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b)
    (hle : ∀ x ∈ Icc a b, -g x ≤ f x)
    (hB : ∀ p : Vec 2, p ∈ B ↔ p 0 ∈ Icc a b ∧
      p 1 ∈ Icc (-g (p 0)) (f (p 0)))
    (hf : IntervalIntegrable f volume a b)
    (hg : IntervalIntegrable g volume a b) :
    volume.real B = (∫ x in a..b, f x) + ∫ x in a..b, g x := by
  let e : (ℝ × ℝ) ≃ᵐ Vec 2 := MeasurableEquiv.finTwoArrow.symm
  have hp : MeasurePreserving e volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm _
  let S := e ⁻¹' B
  have hS : MeasurableSet S := hp.measurable h.compact.measurableSet
  have he : ((volume : Measure ℝ).prod (volume : Measure ℝ)) S = volume B :=
    hp.measure_preimage h.compact.measurableSet.nullMeasurableSet
  have hfin : ((volume : Measure ℝ).prod (volume : Measure ℝ)) S ≠ ⊤ := by
    rw [he]
    exact h.compact.measure_ne_top
  have hsec : ∀ x : ℝ, volume.real (Prod.mk x ⁻¹' S) =
      (Icc a b).indicator (fun z => f z + g z) x := by
    intro x
    have hx : ∀ y : ℝ, y ∈ Prod.mk x ⁻¹' S ↔
        x ∈ Icc a b ∧ y ∈ Icc (-g x) (f x) :=
      fun y => hB (e (x, y))
    by_cases hmem : x ∈ Icc a b
    · have hs : Prod.mk x ⁻¹' S = Icc (-g x) (f x) := by
        ext y
        rw [hx]
        simp only [hmem, true_and]
      rw [hs, Real.volume_real_Icc_of_le (hle x hmem), indicator_of_mem hmem]
      ring
    · have hs : Prod.mk x ⁻¹' S = ∅ := by
        ext y
        rw [hx]
        simp [hmem]
      rw [hs, measureReal_empty, indicator_of_notMem hmem]
  rw [measureReal_def, ← he, Measure.prod_apply hS,
    ← integral_toReal (measurable_measure_prodMk_left hS).aemeasurable
      (Measure.ae_measure_lt_top hS hfin)]
  change (∫ x : ℝ, volume.real (Prod.mk x ⁻¹' S)) = _
  simp_rw [hsec]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_add hf hg]

private theorem planarArea_concave_integrable {a b R : ℝ} {f : ℝ → ℝ}
    (hab : a ≤ b) (hc : ConcaveOn ℝ (Icc a b) f)
    (hb : ∀ x ∈ Icc a b, |x| + |f x| ≤ R) :
    IntervalIntegrable f volume a b := by
  have hcont := hc.continuousOn_interior
  rw [interior_Icc] at hcont
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  refine IntegrableOn.of_bound measure_Ioo_lt_top
    (hcont.aestronglyMeasurable measurableSet_Ioo) R ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  rw [Real.norm_eq_abs]
  exact (le_add_of_nonneg_left (abs_nonneg x)).trans (hb x ⟨hx.1.le, hx.2.le⟩)

-- A bound on the determinants of the triangles with a fixed chord bounds
-- the error in the trapezoidal formula, including for reversed intervals.

private theorem planarArea_trapezoid {f : ℝ → ℝ} {x y C : ℝ}
    (hf : IntervalIntegrable f volume x y)
    (hb : ∀ z ∈ uIcc x y,
      |(y - x) * f z - (f y - f x) * z + (x * f y - y * f x)| ≤ C) :
    |(∫ z in x..y, f z) - (f x + f y) * (y - x) / 2| ≤ C := by
  by_cases hxy : y = x
  · subst y
    simpa using hb x left_mem_uIcc
  let J := fun z => (y - x) * f z - (f y - f x) * z + (x * f y - y * f x)
  have hi : (∫ z in x..y, J z) =
      ((∫ z in x..y, f z) - (f x + f y) * (y - x) / 2) * (y - x) := by
    have hz : IntervalIntegrable (fun z : ℝ => z) volume x y :=
      continuous_id.intervalIntegrable x y
    have hc : IntervalIntegrable (fun _ : ℝ => x * f y - y * f x) volume x y :=
      intervalIntegrable_const
    unfold J
    rw [intervalIntegral.integral_add
          ((hf.const_mul (y - x)).sub (hz.const_mul (f y - f x))) hc,
        intervalIntegral.integral_sub (hf.const_mul (y - x)) (hz.const_mul (f y - f x)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, integral_id]
    ring
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := x) (b := y) (f := J) (C := C)
    (fun z hz => by
      rw [Real.norm_eq_abs]
      exact hb z (uIoc_subset_uIcc hz))
  rw [hi, Real.norm_eq_abs, abs_mul] at hn
  exact le_of_mul_le_mul_right hn (abs_pos.mpr (sub_ne_zero.mpr hxy))

private theorem planarArea_triangle {ux uy uz vx vy vz R : ℝ}
    (hR : 0 ≤ R) (hx : |vx| ≤ R) (hy : |vy| ≤ R) (hz : |vz| ≤ R)
    (h₁ : ux ≤ uz) (h₂ : uz ≤ uy) :
    |(uy - ux) * (vz - vx) - (vy - vx) * (uz - ux)| ≤ 4 * R * (uy - ux) := by
  have hxy : 0 ≤ uy - ux := sub_nonneg.mpr (h₁.trans h₂)
  have hxz : 0 ≤ uz - ux := sub_nonneg.mpr h₁
  have hvz : |vz - vx| ≤ 2 * R := by
    exact (abs_sub _ _).trans (by linarith)
  have hvy : |vy - vx| ≤ 2 * R := by
    exact (abs_sub _ _).trans (by linarith)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hxy, abs_of_nonneg hxz]
  calc
    _ ≤ (uy - ux) * (2 * R) + (2 * R) * (uy - ux) := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left hvz hxy
      · exact mul_le_mul hvy (sub_le_sub_right h₂ ux) hxz (by positivity)
    _ = _ := by ring

private theorem planarArea_cross (x y z w t : ℝ) :
    (x * Real.cos t + y * Real.sin t) * (w * Real.cos t - z * Real.sin t) -
      (z * Real.cos t + w * Real.sin t) * (y * Real.cos t - x * Real.sin t) =
        x * w - z * y := by
  linear_combination (x * w - z * y) * Real.cos_sq_add_sin_sq t

private theorem planarArea_rot_concave {f : ℝ → ℝ} {a b t : ℝ}
    (hf : ConcaveOn ℝ (Icc a b) f) (ht : t ∈ Icc (0 : ℝ) Real.pi) :
    ConcaveOn ℝ (Icc a b) (fun x => x * Real.cos t + f x * Real.sin t) := by
  refine ⟨hf.1, ?_⟩
  intro x hx y hy r s hr hs hrs
  have hh := mul_le_mul_of_nonneg_right (hf.2 hx hy hr hs hrs)
    (Real.sin_nonneg_of_mem_Icc ht)
  simp only [smul_eq_mul] at hh ⊢
  linarith only [hh]

-- Write u and v for the normal and tangential coordinates of the graph.
-- At a maximizer y of u, the primitive evaluated at y differs from its
-- value at any x by at most a constant times the support gap u y - u x.

private theorem planarArea_gap {a b R x y : ℝ} {f u v : ℝ → ℝ}
    (hab : a ≤ b) (hR : 0 ≤ R) (hf : IntervalIntegrable f volume a b)
    (hu : ConcaveOn ℝ (Icc a b) u)
    (hv : ∀ z ∈ Icc a b, |v z| ≤ R)
    (hdet : ∀ p q, u p * v q - u q * v p = p * f q - q * f p)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hm : ∀ z ∈ Icc a b, u z ≤ u y) :
    (y * f y - 2 * (∫ z in a..y, f z)) - u y * v y ≤
      (x * f x - 2 * (∫ z in a..x, f z)) - u x * v x +
        10 * R * (u y - u x) := by
  have hxy := hm x hx
  have hI : ∀ p ∈ Icc a b, ∀ q ∈ Icc a b, IntervalIntegrable f volume p q := by
    intro p hp q hq
    apply hf.mono_set
    rw [uIcc_of_le hab]
    exact uIcc_subset_Icc hp hq
  have htri : ∀ z ∈ uIcc x y,
      |(y - x) * f z - (f y - f x) * z + (x * f y - y * f x)| ≤
        4 * R * (u y - u x) := by
    intro z hz
    have hz' := uIcc_subset_Icc hx hy hz
    have hlo : u x ≤ u z := by
      have hh := hu.ge_on_segment hx hy (z := z) (by
        rw [segment_eq_uIcc]
        exact hz)
      rwa [min_eq_left hxy] at hh
    have he :
        (y - x) * f z - (f y - f x) * z + (x * f y - y * f x) =
          (u y - u x) * (v z - v x) - (v y - v x) * (u z - u x) := by
      calc
        _ = (y * f z - z * f y) + (x * f y - y * f x) -
            (x * f z - z * f x) := by ring
        _ = (u y * v z - u z * v y) + (u x * v y - u y * v x) -
            (u x * v z - u z * v x) := by
              rw [hdet y z, hdet x y, hdet x z]
        _ = _ := by ring
    rw [he]
    exact planarArea_triangle hR (hv x hx) (hv y hy) (hv z hz') hlo (hm z hz')
  have herr := (abs_le.mp (planarArea_trapezoid (hI x hx y hy) htri)).1
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  rw [← intervalIntegral.integral_interval_sub_left (hI a ha y hy) (hI a ha x hx)] at herr
  have hvsum : |v x + v y| ≤ 2 * R :=
    (abs_add_le _ _).trans (by linarith only [hv x hx, hv y hy])
  have hprod : |(v x + v y) * (u y - u x)| ≤ 2 * R * (u y - u x) := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact mul_le_mul_of_nonneg_right hvsum (sub_nonneg.mpr hxy)
  have hlow := (abs_le.mp hprod).1
  linarith only [herr, hlow, hdet x y]

-- A differentiable function lying below a differentiable touching function
-- has the same derivative at the point of contact.

private theorem planarArea_touch_deriv {f g : ℝ → ℝ} {p q t : ℝ}
    (ht : Icc (0 : ℝ) Real.pi ∈ 𝓝 t)
    (hf : HasDerivAt f p t) (hg : HasDerivAt g q t)
    (he : f t = g t)
    (hle : ∀ r ∈ Icc (0 : ℝ) Real.pi, f r ≤ g r) :
    p = q := by
  have hm : IsMaxOn (f - g) (Icc (0 : ℝ) Real.pi) t := by
    rw [isMaxOn_iff]
    intro r hr
    simp only [Pi.sub_apply, he, sub_self]
    exact sub_nonpos.mpr (hle r hr)
  exact sub_eq_zero.mp ((hm.isLocalMax ht).hasDerivAt_eq_zero (hf.sub hg))

private theorem planarArea_ac {f : ℝ → ℝ} {C : ℝ}
    (hl : ∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
      f s - f t ≤ C * dist s t) :
    AbsolutelyContinuousOnInterval f 0 Real.pi := by
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := Real.toNNReal C)
  rw [uIcc_of_le Real.pi_pos.le]
  exact LipschitzOnWith.of_le_add_mul' C
    (fun s hs t ht => sub_le_iff_le_add'.mp (hl s hs t ht))

private theorem planarArea_energy_bound {u v R : ℝ} (hu : |u| ≤ R) (hv : |v| ≤ R) :
    |u ^ 2 - v ^ 2| ≤ R ^ 2 := by
  have hu' : u ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (hu.trans (le_abs_self _))
  have hv' : v ^ 2 ≤ R ^ 2 := sq_le_sq.mpr (hv.trans (le_abs_self _))
  exact abs_le.mpr ⟨by linarith [sq_nonneg u], by linarith [sq_nonneg v]⟩

-- At each angle t, u is the projection of a fixed supporting point,
-- v its tangential coordinate, and d the primitive with that point fixed.

private theorem planarArea_envelope {H P : ℝ → ℝ} {R K : ℝ} (hK : 0 ≤ K)
    (htouch : ∀ t ∈ Icc (0 : ℝ) Real.pi, ∃ u v d : ℝ → ℝ,
      u t = H t ∧ d t = P t ∧
      (∀ r, HasDerivAt u (v r) r) ∧
      (∀ r, HasDerivAt d (u r ^ 2 - v r ^ 2) r) ∧
      (∀ r, |u r| ≤ R) ∧ (∀ r, |v r| ≤ R) ∧
      ∀ r ∈ Icc (0 : ℝ) Real.pi,
        u r ≤ H r ∧ P r ≤ d r + K * (H r - u r)) :
    (∫ t in (0 : ℝ)..Real.pi, H t ^ 2 - deriv H t ^ 2) =
      P Real.pi - P 0 := by
  have hLip : ∀ s ∈ Icc (0 : ℝ) Real.pi, ∀ t ∈ Icc (0 : ℝ) Real.pi,
      H s - H t ≤ R * dist s t := by
    intro s hs t ht
    obtain ⟨u, v, d, he, _, hu, _, _, hv, hm⟩ := htouch s hs
    rw [← he]
    exact (sub_le_sub_left (hm t ht).1 _).trans (planarArea_mvt hu hv s t)
  have hH := planarArea_ac hLip
  have hP : AbsolutelyContinuousOnInterval P 0 Real.pi := by
    apply planarArea_ac (C := R ^ 2 + K * (2 * R))
    intro s hs t ht
    obtain ⟨u, v, d, heu, hed, hu, hd, hbu, hbv, hm⟩ := htouch t ht
    have hu' := planarArea_mvt hu hbv t s
    rw [dist_comm t s] at hu'
    have hgap : H s - u s ≤ 2 * R * dist s t := by
      linarith only [heu, hu', hLip s hs t ht]
    have hd' := planarArea_mvt hd
      (fun r => planarArea_energy_bound (hbu r) (hbv r)) s t
    have hkg := mul_le_mul_of_nonneg_left hgap hK
    linarith only [hed, hd', hkg, (hm s hs).2]
  rw [← hP.integral_deriv_eq_sub]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hH.ae_differentiableAt, hP.ae_differentiableAt,
    Measure.ae_ne volume Real.pi] with t hht hpt hne ht
  have ht' := uIoc_subset_uIcc ht
  rw [uIoc_of_le Real.pi_pos.le] at ht
  have hmem : t ∈ Icc (0 : ℝ) Real.pi := ⟨ht.1.le, ht.2⟩
  have hnhds : Icc (0 : ℝ) Real.pi ∈ 𝓝 t :=
    Icc_mem_nhds ht.1 (lt_of_le_of_ne ht.2 hne)
  obtain ⟨u, v, d, heu, hed, hu, hd, _, _, hm⟩ := htouch t hmem
  have hH' := (hht ht').hasDerivAt
  have hP' := (hpt ht').hasDerivAt
  have hv : v t = deriv H t :=
    planarArea_touch_deriv hnhds (hu t) hH' heu (fun r hr => (hm r hr).1)
  have heq : P t = (d + (fun r => K * (H r - u r))) t := by
    simp only [Pi.add_apply, heu, hed, sub_self, mul_zero, add_zero]
  have hder := planarArea_touch_deriv hnhds hP'
    ((hd t).add ((hH'.sub (hu t)).const_mul K)) heq
    (fun r hr => (hm r hr).2)
  rw [heu, hv] at hder
  simpa only [sub_self, mul_zero, add_zero] using hder.symm

-- The formula for one half-circle, for the graph of a bounded concave function.
-- The primitive is xy - 2∫f - uv, evaluated at a supporting point (x,y).

private theorem planarArea_half {a b R : ℝ} {f H : ℝ → ℝ}
    (hab : a ≤ b) (hR : 0 ≤ R)
    (hf : ConcaveOn ℝ (Icc a b) f)
    (hb : ∀ x ∈ Icc a b, |x| + |f x| ≤ R)
    (hi : IntervalIntegrable f volume a b)
    (hc : ∀ t ∈ Icc (0 : ℝ) Real.pi, ∃ x ∈ Icc a b,
      x * Real.cos t + f x * Real.sin t = H t ∧
      ∀ y ∈ Icc a b, y * Real.cos t + f y * Real.sin t ≤ H t) :
    (∫ t in (0 : ℝ)..Real.pi, H t ^ 2 - deriv H t ^ 2) =
      2 * ∫ x in a..b, f x := by
  choose! X hX he hm using hc
  let U := fun x t => x * Real.cos t + f x * Real.sin t
  let V := fun x t => f x * Real.cos t - x * Real.sin t
  let F := fun x => ∫ z in a..x, f z
  let D := fun x t => (x * f x - 2 * F x) - U x t * V x t
  let P := fun t => D (X t) t
  have hU : ∀ x t, HasDerivAt (U x) (V x t) t :=
    fun x t => (planarArea_rot_deriv x (f x) t).1
  have hV : ∀ x t, HasDerivAt (V x) (-(U x t)) t :=
    fun x t => (planarArea_rot_deriv x (f x) t).2
  have hD : ∀ x t, HasDerivAt (D x) (U x t ^ 2 - V x t ^ 2) t := by
    intro x t
    refine (((hU x t).mul (hV x t)).const_sub
      (x * f x - 2 * F x)).congr_deriv ?_
    ring
  have hbound : ∀ x ∈ Icc a b, ∀ t, |U x t| ≤ R ∧ |V x t| ≤ R :=
    fun x hx t => planarArea_rot_bound (hb x hx) t
  have hmain : (∫ t in (0 : ℝ)..Real.pi, H t ^ 2 - deriv H t ^ 2) =
      P Real.pi - P 0 := by
    apply planarArea_envelope (R := R) (K := 10 * R) (by positivity)
    intro t ht
    refine ⟨U (X t), V (X t), D (X t), he t ht, rfl, hU (X t), hD (X t),
      fun r => (hbound _ (hX t ht) r).1,
      fun r => (hbound _ (hX t ht) r).2, ?_⟩
    intro r hr
    refine ⟨hm r hr _ (hX t ht), ?_⟩
    have hmax : ∀ z ∈ Icc a b, U z r ≤ U (X r) r := by
      intro z hz
      exact (hm r hr z hz).trans_eq (he r hr).symm
    have hg := planarArea_gap (f := f) (u := fun z => U z r)
      (v := fun z => V z r) hab hR hi (planarArea_rot_concave hf hr)
      (fun z hz => (hbound z hz r).2)
      (fun p q => planarArea_cross p (f p) q (f q) r)
      (hX t ht) (hX r hr) hmax
    have he' : U (X r) r = H r := he r hr
    rw [← he']
    exact hg
  have ht₀ : (0 : ℝ) ∈ Icc (0 : ℝ) Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
  have htπ : Real.pi ∈ Icc (0 : ℝ) Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
  have hx₀ : X 0 = b := by
    apply le_antisymm (hX 0 ht₀).2
    have hh := (hm 0 ht₀ b ⟨hab, le_rfl⟩).trans_eq (he 0 ht₀).symm
    simpa using hh
  have hxπ : X Real.pi = a := by
    apply le_antisymm _ (hX Real.pi htπ).1
    have hh := (hm Real.pi htπ a ⟨le_rfl, hab⟩).trans_eq (he Real.pi htπ).symm
    simpa using hh
  have hp₀ : P 0 = -2 * (∫ x in a..b, f x) := by
    simp [P, D, U, V, F, hx₀] <;> ring
  have hpπ : P Real.pi = 0 := by
    simp [P, D, U, V, F, hxπ] <;> ring
  rw [hmain, hpπ, hp₀]
  ring

private theorem planarArea_upper {B : Set (Vec 2)} (h : ConvexBody B)
    {a b R : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b) (hR : 0 ≤ R)
    (hbound : ∀ p ∈ B, |p 0| + |p 1| ≤ R)
    (hle : ∀ x ∈ Icc a b, -g x ≤ f x)
    (hB : ∀ p : Vec 2, p ∈ B ↔ p 0 ∈ Icc a b ∧
      p 1 ∈ Icc (-g (p 0)) (f (p 0))) :
    IntervalIntegrable f volume a b ∧
    (∫ t in (0 : ℝ)..Real.pi,
      planarSupport B t ^ 2 - deriv (planarSupport B) t ^ 2) =
      2 * ∫ x in a..b, f x := by
  have ht : ∀ x ∈ Icc a b, ![x, f x] ∈ B := by
    intro x hx
    exact (hB ![x, f x]).mpr ⟨hx, hle x hx, le_rfl⟩
  have hc : ConcaveOn ℝ (Icc a b) f := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy r s hr hs hrs
    exact ((hB _).mp (h.convex (ht x hx) (ht y hy) hr hs hrs)).2.2
  have hb : ∀ x ∈ Icc a b, |x| + |f x| ≤ R :=
    fun x hx => hbound ![x, f x] (ht x hx)
  have hi := planarArea_concave_integrable hab hc hb
  refine ⟨hi, planarArea_half hab hR hc hb hi ?_⟩
  intro t hθ
  obtain ⟨p, hp, he, hm⟩ := planarArea_attains h t
  have hp' := (hB p).mp hp
  have hu : ∀ x ∈ Icc a b,
      x * Real.cos t + f x * Real.sin t ≤ planarSupport B t :=
    fun x hx => hm ![x, f x] (ht x hx)
  refine ⟨p 0, hp'.1, le_antisymm (hu _ hp'.1) ?_, hu⟩
  rw [← he]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hp'.2.2 (Real.sin_nonneg_of_mem_Icc hθ))

private theorem planarArea_reflect_integral (H : ℝ → ℝ) :
    (∫ t in (0 : ℝ)..Real.pi,
      H (2 * Real.pi - t) ^ 2 -
        deriv (fun r => H (2 * Real.pi - r)) t ^ 2) =
    ∫ t in Real.pi..(2 * Real.pi), H t ^ 2 - deriv H t ^ 2 := by
  simp only [deriv_comp_const_sub, neg_sq]
  have hi := intervalIntegral.integral_comp_sub_left
    (a := 0) (b := Real.pi)
    (fun t => H t ^ 2 - deriv H t ^ 2) (2 * Real.pi)
  rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at hi
  exact hi

private theorem planarArea_lower {B : Set (Vec 2)} (h : ConvexBody B)
    {a b R : ℝ} {f g : ℝ → ℝ} (hab : a ≤ b) (hR : 0 ≤ R)
    (hbound : ∀ p ∈ B, |p 0| + |p 1| ≤ R)
    (hle : ∀ x ∈ Icc a b, -g x ≤ f x)
    (hB : ∀ p : Vec 2, p ∈ B ↔ p 0 ∈ Icc a b ∧
      p 1 ∈ Icc (-g (p 0)) (f (p 0))) :
    IntervalIntegrable g volume a b ∧
    (∫ t in Real.pi..(2 * Real.pi),
      planarSupport B t ^ 2 - deriv (planarSupport B) t ^ 2) =
      2 * ∫ x in a..b, g x := by
  have ht : ∀ x ∈ Icc a b, ![x, -g x] ∈ B := by
    intro x hx
    exact (hB ![x, -g x]).mpr ⟨hx, le_rfl, hle x hx⟩
  have hc : ConcaveOn ℝ (Icc a b) g := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro x hx y hy r s hr hs hrs
    have hh := ((hB _).mp (h.convex (ht x hx) (ht y hy) hr hs hrs)).2.1
    change -g (r • x + s • y) ≤ r • (-g x) + s • (-g y) at hh
    simp only [smul_eq_mul] at hh ⊢
    linarith only [hh]
  have hb : ∀ x ∈ Icc a b, |x| + |g x| ≤ R := by
    intro x hx
    have hh := hbound ![x, -g x] (ht x hx)
    change |x| + |-g x| ≤ R at hh
    rwa [abs_neg] at hh
  have hi := planarArea_concave_integrable hab hc hb
  refine ⟨hi, ?_⟩
  rw [← planarArea_reflect_integral (planarSupport B)]
  apply planarArea_half (H := fun t => planarSupport B (2 * Real.pi - t))
    hab hR hc hb hi
  intro t hθ
  obtain ⟨p, hp, he, hm⟩ := planarArea_attains h (2 * Real.pi - t)
  have hp' := (hB p).mp hp
  have hu : ∀ x ∈ Icc a b,
      x * Real.cos t + g x * Real.sin t ≤ planarSupport B (2 * Real.pi - t) := by
    intro x hx
    have hh := hm ![x, -g x] (ht x hx)
    change x * Real.cos (2 * Real.pi - t) +
      (-g x) * Real.sin (2 * Real.pi - t) ≤ _ at hh
    simpa only [Real.cos_two_pi_sub, Real.sin_two_pi_sub, neg_mul_neg] using hh
  have he' : p 0 * Real.cos t + (-p 1) * Real.sin t =
      planarSupport B (2 * Real.pi - t) := by
    simpa only [Real.cos_two_pi_sub, Real.sin_two_pi_sub, mul_neg, neg_mul] using he
  refine ⟨p 0, hp'.1, le_antisymm (hu _ hp'.1) ?_, hu⟩
  rw [← he']
  have hneg : -p 1 ≤ g (p 0) := by
    linarith only [hp'.2.1]
  exact add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hneg (Real.sin_nonneg_of_mem_Icc hθ))

/-- The area of a convex body in terms of its support function. -/
theorem planar_area {B : Set (Vec 2)} (h : ConvexBody B) :
    (∃ C, LipschitzWith C (planarSupport B)) ∧
    volume.real B = 1 / 2 * ∫ θ in (0 : ℝ)..(2 * Real.pi),
      (planarSupport B θ ^ 2 - deriv (planarSupport B) θ ^ 2) := by
  obtain ⟨R, hR, hbound⟩ := planarArea_bound h
  have hl := planarArea_lipschitz h hbound
  refine ⟨⟨Real.toNNReal R, hl⟩, ?_⟩
  obtain ⟨a, b, f, g, hab, hle, hB⟩ := planarArea_sections h
  obtain ⟨hf, hu⟩ := planarArea_upper h hab hR hbound hle hB
  obtain ⟨hg, hd⟩ := planarArea_lower h hab hR hbound hle hB
  have hvol := planarArea_volume h hab hle hB hf hg
  have hi₁ := planarArea_energy_integrable hl Real.pi_pos.le
  have hi₂ := planarArea_energy_integrable hl
    (show Real.pi ≤ 2 * Real.pi by linarith [Real.pi_pos])
  rw [hvol, ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂, hu, hd]
  ring

end CubeMarginal
