-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeLocal.Brunn.PDEFoundation.FunctionalInequalities.PrekopaLeindler.Induction

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

/-- Centered moment of order `j` of the projection to the direction `v`. -/
def dirMoment {m : ℕ} (B : Set (Vec m)) (v : Vec m) (j : ℕ) : ℝ :=
  ∫ y, (∑ i, v i * (y i - mean (unif B) i)) ^ j * unif B y

/-!
We use Prékopa–Leindler with perturbed affine weights. The strict arithmetic-geometric
mean inequality for the affine weights pays for the quadratic error of a common
perturbation and for the first-order error of opposite perturbations.
-/

private lemma projection_volume_pos {m : ℕ} {B : Set (Vec m)} (hB : ConvexBody B) :
    0 < volume.real B := by
  rw [Measure.real_def]
  exact ENNReal.toReal_pos
    (Measure.measure_pos_of_nonempty_interior volume hB.interior_nonempty).ne'
    hB.compact.measure_ne_top

private lemma projection_integral {m : ℕ} {B : Set (Vec m)} (hB : ConvexBody B)
    (f : Vec m → ℝ) :
    (∫ x in B, f x) = volume.real B * ∫ x, f x * unif B x := by
  have he : (fun x => f x * unif B x) =
      fun x => B.indicator f x * (volume.real B)⁻¹ := by
    funext x
    by_cases hx : x ∈ B <;> simp [unif, hx]
  rw [he, integral_mul_const, integral_indicator hB.compact.measurableSet,
    mul_comm (∫ x in B, f x) _, ← mul_assoc,
    mul_inv_cancel₀ (projection_volume_pos hB).ne', one_mul]

private lemma projection_center {m : ℕ} {B : Set (Vec m)} (hB : ConvexBody B)
    (v : Vec m) :
    (∫ x in B, ∑ i, v i * (x i - mean (unif B) i)) = 0 := by
  let g (i : Fin m) (x : Vec m) := v i * (x i - mean (unif B) i)
  have hi (i : Fin m) : Integrable (g i) (volume.restrict B) := by
    have hc : Continuous (g i) := by
      unfold g
      fun_prop
    exact hc.continuousOn.integrableOn_compact hB.compact
  change (∫ x in B, ∑ i, g i x) = 0
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hcoord : Integrable (fun x : Vec m => x i) (volume.restrict B) :=
    (continuous_apply i).continuousOn.integrableOn_compact hB.compact
  have hconst : Integrable (fun _ : Vec m => mean (unif B) i) (volume.restrict B) :=
    integrableOn_const hB.compact.measure_ne_top
  dsimp only [g]
  rw [integral_const_mul, integral_sub hcoord hconst, setIntegral_const,
    smul_eq_mul, projection_integral hB (fun x => x i)]
  simp [mean]

private lemma projection_cov {m : ℕ} {B : Set (Vec m)} (hB : ConvexBody B)
    (v : Vec m) :
    (∫ x in B, (∑ i, v i * (x i - mean (unif B) i)) ^ 2) =
      volume.real B * quad (cov (unif B)) v := by
  let g (i j : Fin m) (x : Vec m) :=
    v i * ((x i - mean (unif B) i) * (x j - mean (unif B) j)) * v j
  have hi (i j : Fin m) : Integrable (g i j) (volume.restrict B) := by
    have hc : Continuous (g i j) := by
      unfold g
      fun_prop
    exact hc.continuousOn.integrableOn_compact hB.compact
  have he (x : Vec m) :
      (∑ i, v i * (x i - mean (unif B) i)) ^ 2 = ∑ i, ∑ j, g i j x := by
    rw [sq, Fintype.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [g]
    ring
  simp_rw [he]
  rw [integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => hi i j]
  unfold quad
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only [g]
  rw [integral_mul_const, integral_const_mul,
    projection_integral hB
      (fun x => (x i - mean (unif B) i) * (x j - mean (unif B) j))]
  simp only [cov, Matrix.of_apply]
  ring

set_option maxHeartbeats 800000 in
/-- Contract the body towards a point that maximizes the absolute projection. -/
private lemma projection_radius {m r₀ : ℕ} (hm : m ≤ r₀)
    {B : Set (Vec m)} (hB : ConvexBody B) (v : Vec m)
    {σ : ℝ} (hσ : 0 ≤ σ) (hq : quad (cov (unif B)) v ≤ 4 * σ ^ 2) :
    ∀ y ∈ B, |∑ i, v i * (y i - mean (unif B) i)| ≤
      (4 * (4 : ℝ) ^ r₀) * σ := by
  let f (y : Vec m) := ∑ i, v i * (y i - mean (unif B) i)
  have hc : Continuous f := by
    unfold f
    fun_prop
  obtain ⟨x, hx, hmax⟩ := hB.compact.exists_isMaxOn
    (hB.interior_nonempty.mono interior_subset) hc.abs.continuousOn
  have hmax' : ∀ y ∈ B, |f y| ≤ |f x| := isMaxOn_iff.mp hmax
  let S := AffineMap.homothety x (1 / 4 : ℝ) '' B
  have hS : IsCompact S :=
    hB.compact.image (AffineMap.homothety_continuous x (1 / 4 : ℝ))
  have hsub : S ⊆ B := by
    rintro _ ⟨y, hy, rfl⟩
    rw [AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module]
    exact hB.convex hx hy (by norm_num) (by norm_num) (by norm_num)
  have hlin (y : Vec m) :
      f (AffineMap.homothety x (1 / 4 : ℝ) y) =
        (1 - 1 / 4 : ℝ) * f x + (1 / 4 : ℝ) * f y := by
    rw [AffineMap.homothety_eq_lineMap, AffineMap.lineMap_apply_module]
    dsimp only [f]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hlow : ∀ z ∈ S, f x ^ 2 / 4 ≤ f z ^ 2 := by
    rintro _ ⟨y, hy, rfl⟩
    rw [hlin]
    have hy2 : f y ^ 2 ≤ f x ^ 2 := sq_le_sq.mpr (hmax' y hy)
    linarith only [hy2, sq_nonneg (f x + f y)]
  have hdim : Module.finrank ℝ (Vec m) = m := by
    simp [Vec, Module.finrank_pi]
  have hvol : volume.real S = (1 / 4 : ℝ) ^ m * volume.real B := by
    have hp : 0 ≤ (1 / 4 : ℝ) ^ m := by positivity
    simp only [S, Measure.real_def, Measure.addHaar_image_homothety, hdim,
      ENNReal.toReal_mul, abs_of_nonneg hp, ENNReal.toReal_ofReal hp]
  have hi : IntegrableOn (fun y => f y ^ 2) B :=
    (hc.pow 2).continuousOn.integrableOn_compact hB.compact
  have hbound : f x ^ 2 / 4 * volume.real S ≤
      volume.real B * quad (cov (unif B)) v := by
    calc
      _ ≤ ∫ y in S, f y ^ 2 :=
        setIntegral_ge_of_const_le_real hS.measurableSet hS.measure_ne_top
          hlow (hi.mono_set hsub)
      _ ≤ ∫ y in B, f y ^ 2 :=
        setIntegral_mono_set hi (ae_of_all _ fun y => sq_nonneg (f y))
          (Eventually.of_forall fun _ h => hsub h)
      _ = _ := projection_cov hB v
  rw [hvol] at hbound
  have hsmall : (1 / 4 : ℝ) ^ m * (f x ^ 2 / 4) ≤ quad (cov (unif B)) v := by
    apply (mul_le_mul_iff_right₀ (projection_volume_pos hB)).mp
    linarith only [hbound]
  have hbig := mul_le_mul_of_nonneg_left hsmall (by positivity : (0 : ℝ) ≤ 4 ^ m)
  rw [← mul_assoc, ← mul_pow, show (4 : ℝ) * (1 / 4) = 1 by norm_num,
    one_pow, one_mul] at hbig
  have hdim' : (4 : ℝ) ^ m ≤ ((4 : ℝ) ^ r₀) ^ 2 := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hq' := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 4 ^ m)
  have hbd : |f x| ≤ (4 * (4 : ℝ) ^ r₀) * σ := by
    apply abs_le_of_sq_le_sq _ (by positivity)
    linarith only [hbig, hq', mul_le_mul_of_nonneg_right hdim' (sq_nonneg σ)]
  intro y hy
  exact (hmax' y hy).trans hbd

private lemma projection_power_bound {x : ℝ} (hx : |x| ≤ 1) (j : ℕ) :
    |x ^ j| ≤ 1 := by
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) hx

/-- The integral of a polynomial weight in the normalized projection. -/
private lemma projection_data {m : ℕ} {B : Set (Vec m)} (hB : ConvexBody B)
    (v : Vec m) (j : ℕ) {R : ℝ} (hR : 0 < R)
    (hb : ∀ y ∈ B, |∑ i, v i * (y i - mean (unif B) i)| ≤ R) :
    let X : Vec m → ℝ := fun y => (∑ i, v i * (y i - mean (unif B) i)) / R
    let a := dirMoment B v j / R ^ j
    (∀ y ∈ B, |X y| ≤ 1) ∧ |a| ≤ 1 ∧
      ∀ c l t : ℝ, (∫ y in B, c + l * X y + t * X y ^ j) =
        volume.real B * (c + t * a) := by
  intro X a
  have hc : Continuous X := by
    unfold X
    fun_prop
  have hi : Integrable X (volume.restrict B) :=
    hc.continuousOn.integrableOn_compact hB.compact
  have hp : Integrable (fun x => X x ^ j) (volume.restrict B) :=
    (hc.pow j).continuousOn.integrableOn_compact hB.compact
  have hx (y : Vec m) (hy : y ∈ B) : |X y| ≤ 1 := by
    dsimp only [X]
    rw [abs_div, abs_of_pos hR, div_le_iff₀ hR, one_mul]
    exact hb y hy
  have hzero : (∫ y in B, X y) = 0 := by
    dsimp only [X]
    rw [integral_div, projection_center hB v, zero_div]
  have hpow : (∫ y in B, X y ^ j) = volume.real B * a := by
    dsimp only [X, a]
    simp_rw [div_pow]
    rw [integral_div, projection_integral hB]
    unfold dirMoment
    ring
  have ha : |a| ≤ 1 := by
    apply (mul_le_mul_iff_right₀ (projection_volume_pos hB)).mp
    calc
      volume.real B * |a| = |∫ y in B, X y ^ j| := by
        rw [hpow, abs_mul, abs_of_pos (projection_volume_pos hB)]
      _ ≤ ∫ y in B, |X y ^ j| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in B, (1 : ℝ) := by
        refine setIntegral_mono_on hp.abs
          (integrableOn_const hB.compact.measure_ne_top) hB.compact.measurableSet ?_
        exact fun y hy => projection_power_bound (hx y hy) j
      _ = volume.real B * 1 := by rw [setIntegral_const, smul_eq_mul]
  refine ⟨hx, ha, ?_⟩
  intro c l t
  have ic : Integrable (fun _ : Vec m => c) (volume.restrict B) :=
    integrableOn_const hB.compact.measure_ne_top
  have il : Integrable (fun y => c + l * X y) (volume.restrict B) :=
    ic.add (hi.const_mul l)
  rw [integral_add il (hp.const_mul t), integral_add ic (hi.const_mul l),
    setIntegral_const, smul_eq_mul, integral_const_mul, integral_const_mul, hzero, hpow]
  ring

private lemma projection_PL_convert {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ENNReal.ofReal a ^ (1 / 2 : ℝ) * ENNReal.ofReal b ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal c ↔ Real.sqrt (a * b) ≤ c := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_rpow_of_nonneg hb (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ha _), ENNReal.ofReal_le_ofReal_iff hc,
    Real.sqrt_mul ha, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]

private lemma projection_PL {m : ℕ} {f g k : Vec m → ℝ}
    (mf : Measurable f) (mg : Measurable g) (mk : Measurable k)
    (hf : Integrable f) (hg : Integrable g) (hk : Integrable k)
    (nf : ∀ x, 0 ≤ f x) (ng : ∀ x, 0 ≤ g x) (nk : ∀ x, 0 ≤ k x)
    (h : ∀ x y, Real.sqrt (f x * g y) ≤ k ((1 / 2 : ℝ) • (x + y))) :
    Real.sqrt ((∫ x, f x) * (∫ x, g x)) ≤ ∫ x, k x := by
  have he : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hp := PDE.PrekopaLeindlerProof.ennreal_vec m (l := 1 / 2)
    (by norm_num) (by norm_num)
    (f := fun x => ENNReal.ofReal (f x))
    (g := fun x => ENNReal.ofReal (g x))
    (k := fun x => ENNReal.ofReal (k x))
    mf.ennreal_ofReal mg.ennreal_ofReal mk.ennreal_ofReal
    (fun x y => by
      rw [he, ← smul_add]
      exact (projection_PL_convert (nf x) (ng y) (nk _)).mpr (h x y))
  rw [he] at hp
  refine (projection_PL_convert (integral_nonneg nf) (integral_nonneg ng)
    (integral_nonneg nk)).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ nf),
    ofReal_integral_eq_lintegral_ofReal hg (ae_of_all _ ng),
    ofReal_integral_eq_lintegral_ofReal hk (ae_of_all _ nk)]
  exact hp

/-- The normalized weighted midpoint inequality. -/
private lemma projection_body_PL {m : ℕ} {A B O : Set (Vec m)}
    (hA : ConvexBody A) (hB : ConvexBody B) (hO : ConvexBody O)
    (hm : ∀ x ∈ A, ∀ y ∈ B, (1 / 2 : ℝ) • (x + y) ∈ O)
    {γ : ℝ}
    (hγ : γ = Real.log (volume.real O) -
      (Real.log (volume.real A) + Real.log (volume.real B)) / 2)
    {f g k : Vec m → ℝ} {a b c : ℝ}
    (cf : Continuous f) (cg : Continuous g) (ck : Continuous k)
    (nf : ∀ x ∈ A, 0 ≤ f x) (ng : ∀ x ∈ B, 0 ≤ g x) (nk : ∀ x ∈ O, 0 ≤ k x)
    (if' : (∫ x in A, f x) = volume.real A * a)
    (ig : (∫ x in B, g x) = volume.real B * b)
    (ik : (∫ x in O, k x) = volume.real O * c)
    (h : ∀ x ∈ A, ∀ y ∈ B,
      Real.sqrt (f x * g y) ≤ k ((1 / 2 : ℝ) • (x + y))) :
    Real.exp (-γ) * Real.sqrt (a * b) ≤ c := by
  have mA := hA.compact.measurableSet
  have mB := hB.compact.measurableSet
  have mO := hO.compact.measurableSet
  have hf : Integrable (A.indicator f) :=
    (cf.continuousOn.integrableOn_compact hA.compact).integrable_indicator mA
  have hg : Integrable (B.indicator g) :=
    (cg.continuousOn.integrableOn_compact hB.compact).integrable_indicator mB
  have hk : Integrable (O.indicator k) :=
    (ck.continuousOn.integrableOn_compact hO.compact).integrable_indicator mO
  have hp := projection_PL (cf.measurable.indicator mA)
    (cg.measurable.indicator mB) (ck.measurable.indicator mO) hf hg hk
    (Set.indicator_nonneg nf) (Set.indicator_nonneg ng) (Set.indicator_nonneg nk)
    (fun x y => by
      by_cases hx : x ∈ A
      · by_cases hy : y ∈ B
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy,
            Set.indicator_of_mem (hm x hx y hy)]
          exact h x hx y hy
        · rw [Set.indicator_of_notMem hy, mul_zero, Real.sqrt_zero]
          exact Set.indicator_nonneg nk _
      · rw [Set.indicator_of_notMem hx, zero_mul, Real.sqrt_zero]
        exact Set.indicator_nonneg nk _)
  have va := projection_volume_pos hA
  have vb := projection_volume_pos hB
  have vo := projection_volume_pos hO
  rw [integral_indicator mA, integral_indicator mB, integral_indicator mO,
    if', ig, ik,
    show volume.real A * a * (volume.real B * b) =
      volume.real A * volume.real B * (a * b) by ring,
    Real.sqrt_mul (mul_pos va vb).le] at hp
  have he : Real.exp (-γ) =
      Real.sqrt (volume.real A * volume.real B) / volume.real O := by
    rw [hγ, neg_sub, Real.exp_sub, Real.exp_half, Real.exp_add,
      Real.exp_log va, Real.exp_log vb, Real.exp_log vo]
  rw [he]
  apply (mul_le_mul_iff_right₀ vo).mp
  rw [← mul_assoc, mul_div_cancel₀ _ vo.ne']
  exact hp

private lemma projection_product {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

private lemma projection_geometric {u v : ℝ}
    (hu : 2 ≤ u ∧ u ≤ 6) (hv : 2 ≤ v ∧ v ≤ 6) :
    (u + v) / 2 - (u - v) ^ 2 / 8 ≤ Real.sqrt (u * v) ∧
    Real.sqrt (u * v) + (u - v) ^ 2 / 48 ≤ (u + v) / 2 := by
  have hu0 : 0 ≤ u := by linarith [hu.1]
  have hv0 : 0 ≤ v := by linarith [hv.1]
  have hs := Real.sq_sqrt (mul_nonneg hu0 hv0)
  have hn := Real.sqrt_nonneg (u * v)
  have hmean : Real.sqrt (u * v) ≤ (u + v) / 2 := by
    apply le_of_sq_le_sq _ (by linarith)
    linarith only [hs, sq_nonneg (u - v)]
  have hd : 0 ≤ (u + v) / 2 - Real.sqrt (u * v) := sub_nonneg.mpr hmean
  have hl : 2 ≤ (u + v) / 2 + Real.sqrt (u * v) := by
    linarith only [hu.1, hv.1, hn]
  have hh : (u + v) / 2 + Real.sqrt (u * v) ≤ 12 := by
    linarith only [hu.2, hv.2, hmean]
  constructor
  · linarith only [hs, mul_le_mul_of_nonneg_left hl hd]
  · linarith only [hs, mul_le_mul_of_nonneg_left hh hd]

private lemma projection_power_diff {j : ℕ} (hj : j = 2 ∨ j = 4)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |x ^ j - y ^ j| ≤ 4 * |x - y| := by
  have hj' : (j : ℝ) ≤ 4 := by
    rcases hj with rfl | rfl <;> norm_num
  have hm : max |x| |y| ^ (j - 1) ≤ 1 :=
    pow_le_one₀ ((abs_nonneg x).trans (le_max_left _ _)) (max_le hx hy)
  calc
    _ ≤ |x - y| * (j : ℝ) * max |x| |y| ^ (j - 1) :=
      abs_pow_sub_pow_le x y j
    _ ≤ |x - y| * 4 * 1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hj' (abs_nonneg _)) hm
        (by positivity) (by positivity)
    _ = _ := by ring

private lemma projection_power_mid {j : ℕ} (hj : j = 2 ∨ j = 4)
    {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |(x ^ j + y ^ j) / 2 - ((x + y) / 2) ^ j| ≤ 2 * (x - y) ^ 2 := by
  rcases hj with rfl | rfl
  · rw [show (x ^ 2 + y ^ 2) / 2 - ((x + y) / 2) ^ 2 =
        (x - y) ^ 2 / 4 by ring,
      abs_of_nonneg (by positivity : 0 ≤ (x - y) ^ 2 / 4)]
    linarith only [sq_nonneg (x - y)]
  · have hx2 : x ^ 2 ≤ 1 := (abs_le.mp (projection_power_bound hx 2)).2
    have hy2 : y ^ 2 ≤ 1 := (abs_le.mp (projection_power_bound hy 2)).2
    have hxy := abs_le.mp (projection_product hx hy)
    have hfactor : |(7 * x ^ 2 + 10 * x * y + 7 * y ^ 2) / 16| ≤ 2 := by
      apply abs_le.mpr
      constructor <;>
        linarith only [hx2, hy2, hxy.1, hxy.2, sq_nonneg x, sq_nonneg y]
    rw [show (x ^ 4 + y ^ 4) / 2 - ((x + y) / 2) ^ 4 =
        (x - y) ^ 2 * ((7 * x ^ 2 + 10 * x * y + 7 * y ^ 2) / 16) by ring,
      abs_mul, abs_of_nonneg (sq_nonneg (x - y))]
    exact (mul_le_mul_of_nonneg_left hfactor (sq_nonneg (x - y))).trans_eq (mul_comm _ _)

private lemma projection_coeff {t s : ℝ}
    (ht : |t| ≤ 1 / 1000) (hs : |s| ≤ 1 / 1000) :
    |t + s| ≤ 1 / 500 ∧ |t - s| ≤ 1 / 500 := by
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
  obtain ⟨hs₁, hs₂⟩ := abs_le.mp hs
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

private lemma projection_weight {x X t : ℝ}
    (hx : |x| ≤ 1) (hX : |X| ≤ 1) (ht : |t| ≤ 1 / 500) :
    2 ≤ 4 + x + t * X ∧ 4 + x + t * X ≤ 6 := by
  have h₁ := abs_le.mp hx
  have h₂ := abs_le.mp (projection_product ht hX)
  constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]

private lemma projection_weight_linear {x l t : ℝ} {j : ℕ}
    (hl : |l| = 1) (hx : |x| ≤ 1) (ht : |t| ≤ 1 / 500) :
    2 ≤ 4 + l * x + t * x ^ j ∧ 4 + l * x + t * x ^ j ≤ 6 := by
  have hlx : |l * x| ≤ 1 := by
    rw [abs_mul, hl, one_mul]
    exact hx
  exact projection_weight hlx (projection_power_bound hx j) ht

/-- The difference of the two affine weights still controls the original distance
after small perturbations. -/
private lemma projection_separation {δ l D e f s : ℝ}
    (hl : |l| = 1) (hD : D = l * δ + e + f)
    (he : |e| ≤ 1 / 1000 * (4 * |δ|)) (hf : |f| ≤ |s| * 2) :
    δ ^ 2 ≤ 4 * D ^ 2 + 16 * s ^ 2 := by
  have h : |δ| ≤ |D| + (|e| + |f|) := by
    calc
      |δ| = |l * δ| := by rw [abs_mul, hl, one_mul]
      _ = |D + -(e + f)| := by
        rw [show D + -(e + f) = l * δ by rw [hD]; ring]
      _ ≤ |D| + |-(e + f)| := abs_add_le _ _
      _ ≤ |D| + (|e| + |f|) := by
        rw [abs_neg]
        exact add_le_add le_rfl (abs_add_le _ _)
  have h' : 9 / 10 * |δ| ≤ |D| + 2 * |s| := by
    linarith only [h, he, hf, abs_nonneg δ]
  have hsq := (sq_le_sq₀
    (by positivity : 0 ≤ (9 : ℝ) / 10 * |δ|)
    (by positivity : 0 ≤ |D| + 2 * |s|)).mpr h'
  linarith only [hsq, sq_nonneg (|D| - 2 * |s|),
    sq_abs δ, sq_abs D, sq_abs s, sq_nonneg δ]

private lemma projection_penalty {δ D s : ℝ}
    (h : δ ^ 2 ≤ 4 * D ^ 2 + 16 * s ^ 2) :
    1 / 1000 * (2 * δ ^ 2) + |s| * (4 * |δ|) / 2 ≤
      D ^ 2 / 48 + 500 * s ^ 2 := by
  linarith only [h, sq_nonneg (|δ| - 400 * |s|),
    sq_abs δ, sq_abs s, sq_nonneg δ, sq_nonneg s]

set_option maxHeartbeats 1000000 in
/-- A common perturbation tests the sum of the moments. Opposite perturbations
test their difference. The sign of the affine part is chosen towards the mean defect. -/
private lemma projection_pointwise {j : ℕ} (hj : j = 2 ∨ j = 4)
    {x y z d l t s : ℝ}
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1)
    (he : z = (x + y) / 2 + d) (hl : |l| = 1) (hld : l * d = |d|)
    (ht : |t| ≤ 1 / 1000) (hs : |s| ≤ 1 / 1000) :
    Real.sqrt ((4 + l * x + (t + s) * x ^ j) *
      (4 + l * y + (t - s) * y ^ j)) ≤
        4 + 500 * s ^ 2 - |d| / 2 + l * z + t * z ^ j := by
  let u := 4 + l * x + (t + s) * x ^ j
  let v := 4 + l * y + (t - s) * y ^ j
  have hc := projection_coeff ht hs
  have hu : 2 ≤ u ∧ u ≤ 6 := projection_weight_linear hl hx hc.1
  have hv : 2 ≤ v ∧ v ≤ 6 := projection_weight_linear hl hy hc.2
  have hg := (projection_geometric hu hv).2
  have hsum : |x ^ j + y ^ j| ≤ 2 := by
    have h₁ := abs_add_le (x ^ j) (y ^ j)
    linarith only [h₁, projection_power_bound hx j, projection_power_bound hy j]
  have hdiff := projection_power_diff hj hx hy
  have hsep : (x - y) ^ 2 ≤ 4 * (u - v) ^ 2 + 16 * s ^ 2 := by
    refine projection_separation (l := l)
      (e := t * (x ^ j - y ^ j)) (f := s * (x ^ j + y ^ j)) hl ?_
      (projection_product ht hdiff) (projection_product (le_refl |s|) hsum)
    dsimp only [u, v]
    ring
  have hcost := projection_penalty hsep
  have hp : |(x + y) / 2| ≤ 1 := by
    have h₁ := abs_le.mp hx
    have h₂ := abs_le.mp hy
    apply abs_le.mpr
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]
  have hmid := (le_abs_self _).trans
    (projection_product ht (projection_power_mid hj hx hy))
  have hcross := (le_abs_self _).trans
    (projection_product (le_refl |s|) hdiff)
  have hshift := (le_abs_self _).trans
    (projection_product ht (projection_power_diff hj hp hz))
  have hd : |(x + y) / 2 - z| = |d| := by
    rw [show (x + y) / 2 - z = -d by rw [he]; ring, abs_neg]
  rw [hd] at hshift
  have hlin : l * z = l * ((x + y) / 2) + |d| := by
    rw [he, mul_add, hld]
  dsimp only [u, v] at hg hcost
  linarith only [hg, hcost, hmid, hcross, hshift, hlin, abs_nonneg d]

private lemma projection_output_nonneg {j : ℕ} {z l t s d : ℝ}
    (hl : |l| = 1) (hz : |z| ≤ 1) (ht : |t| ≤ 1 / 1000) (hd : |d| ≤ 2) :
    0 ≤ 4 + 500 * s ^ 2 - |d| / 2 + l * z + t * z ^ j := by
  have ht' : |t| ≤ 1 / 500 := by linarith only [ht]
  have h := (projection_weight_linear (j := j) hl hz ht').1
  linarith only [h, hd, sq_nonneg s]

private lemma projection_integrated_weight {a t : ℝ}
    (ha : |a| ≤ 1) (ht : |t| ≤ 1 / 500) :
    2 ≤ 4 + t * a ∧ 4 + t * a ≤ 6 := by
  simpa only [add_zero] using
    (projection_weight (x := 0) (by norm_num) ha ht)

private lemma projection_integrated_diff {a b t : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (ht : |t| ≤ 1 / 1000) :
    let s := (a - b) / 2000
    ((4 + (t + s) * a) - (4 + (t - s) * b)) ^ 2 ≤ 16 * s ^ 2 := by
  intro s
  have h₁ := abs_le.mp ha
  have h₂ := abs_le.mp hb
  have h₃ := abs_le.mp ht
  have hsq : (2000 * t + a + b) ^ 2 ≤ (4 : ℝ) ^ 2 := by
    apply sq_le_sq' <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2]
  have he : (4 + (t + s) * a) - (4 + (t - s) * b) =
      s * (2000 * t + a + b) := by
    dsimp only [s]
    ring
  rw [he, mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg s)]

set_option maxHeartbeats 1000000 in
/-- Choosing the opposite perturbation proportional to the difference of the two
moments leaves a positive multiple of its square. -/
private lemma projection_extract {a b o d γ : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (h : ∀ t s : ℝ, |t| ≤ 1 / 1000 → |s| ≤ 1 / 1000 →
      Real.exp (-γ) * Real.sqrt ((4 + (t + s) * a) * (4 + (t - s) * b)) ≤
        4 + 500 * s ^ 2 - |d| / 2 + t * o) :
    0 ≤ γ ∧ |d| ≤ 8 * γ ∧ |a + b - 2 * o| ≤ 12000 * γ ∧
      (a - b) ^ 2 ≤ 60000 * γ := by
  have hzero := h 0 0 (by norm_num) (by norm_num)
  have he : Real.sqrt ((4 + (0 + 0) * a) * (4 + (0 - 0) * b)) = 4 := by
    simp only [add_zero, sub_self, zero_mul,
      Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 4)]
  rw [he] at hzero
  have hd : |d| ≤ 8 * γ := by
    linarith only [hzero, Real.add_one_le_exp (-γ)]
  have hγ : 0 ≤ γ := by linarith only [hd, abs_nonneg d]
  have key (t : ℝ) (ht : |t| ≤ 1 / 1000) :
      t * (a + b - 2 * o) / 2 + (a - b) ^ 2 / 10000 ≤ 6 * γ := by
    let s := (a - b) / 2000
    have hs : |s| ≤ 1 / 1000 := by
      have h₁ := abs_le.mp ha
      have h₂ := abs_le.mp hb
      dsimp only [s]
      apply abs_le.mpr
      constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2]
    let u := 4 + (t + s) * a
    let v := 4 + (t - s) * b
    have hc := projection_coeff ht hs
    have hu : 2 ≤ u ∧ u ≤ 6 := projection_integrated_weight ha hc.1
    have hv : 2 ≤ v ∧ v ≤ 6 := projection_integrated_weight hb hc.2
    have hg := projection_geometric hu hv
    have hroot : Real.sqrt (u * v) ≤ 6 := by
      linarith only [hg.2, hu.2, hv.2, sq_nonneg (u - v)]
    have hpl : Real.exp (-γ) * Real.sqrt (u * v) ≤
        4 + 500 * s ^ 2 - |d| / 2 + t * o := h t s ht hs
    have hexp := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-γ))
      (Real.sqrt_nonneg (u * v))
    have hcost := mul_le_mul_of_nonneg_left hroot hγ
    have hmean : (u + v) / 2 - (u - v) ^ 2 / 8 ≤
        4 + 500 * s ^ 2 + t * o + 6 * γ := by
      linarith only [hg.1, hpl, hexp, hcost, abs_nonneg d]
    have hdiff : (u - v) ^ 2 ≤ 16 * s ^ 2 :=
      projection_integrated_diff ha hb ht
    have hmean' : (u + v) / 2 ≤ 4 + 502 * s ^ 2 + t * o + 6 * γ := by
      linarith only [hmean, hdiff]
    dsimp only [u, v, s] at hmean'
    linarith only [hmean', sq_nonneg (a - b)]
  have hpos := key (1 / 1000) (by norm_num)
  have hneg := key (-(1 / 1000)) (by norm_num)
  refine ⟨hγ, hd, ?_, ?_⟩
  · apply abs_le.mpr
    constructor <;> linarith only [hpos, hneg, sq_nonneg (a - b)]
  · linarith only [hpos, hneg]

private lemma projection_mid_identity {m : ℕ} (A B O : Set (Vec m))
    (v x y : Vec m) :
    (∑ i, v i * (((1 / 2 : ℝ) • (x + y)) i - mean (unif O) i)) =
      ((∑ i, v i * (x i - mean (unif A) i)) +
       (∑ i, v i * (y i - mean (unif B) i)) +
       (∑ i, v i * (mean (unif A) i + mean (unif B) i -
         2 * mean (unif O) i))) / 2 := by
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

private lemma projection_rescale {j : ℕ} {R D a b o γ : ℝ} (hR : 0 < R)
    (h : 0 ≤ γ ∧ |D / (2 * R)| ≤ 8 * γ ∧
      |a / R ^ j + b / R ^ j - 2 * (o / R ^ j)| ≤ 12000 * γ ∧
      (a / R ^ j - b / R ^ j) ^ 2 ≤ 60000 * γ) :
    0 ≤ γ ∧ |D| ≤ 16 * R * γ ∧
      |a + b - 2 * o| ≤ 12000 * R ^ j * γ ∧
      (a - b) ^ 2 ≤ 60000 * R ^ (2 * j) * γ := by
  obtain ⟨hγ, hd, hs, hdiff⟩ := h
  have h2 : 0 < 2 * R := by positivity
  have hj : 0 < R ^ j := pow_pos hR _
  have hj' : 0 < R ^ (2 * j) := pow_pos hR _
  rw [abs_div, abs_of_pos h2, div_le_iff₀ h2] at hd
  have hs' : |(a + b - 2 * o) / R ^ j| ≤ 12000 * γ := by
    rw [show (a + b - 2 * o) / R ^ j =
      a / R ^ j + b / R ^ j - 2 * (o / R ^ j) by ring]
    exact hs
  rw [abs_div, abs_of_pos hj, div_le_iff₀ hj] at hs'
  have hdiff' : (a - b) ^ 2 / R ^ (2 * j) ≤ 60000 * γ := by
    rw [pow_mul', ← div_pow, sub_div]
    exact hdiff
  rw [div_le_iff₀ hj'] at hdiff'
  exact ⟨hγ, by linarith only [hd], by linarith only [hs'],
    by linarith only [hdiff']⟩

set_option maxHeartbeats 1000000 in
/-- The comparison at any positive common bound for the three centered projections. -/
private lemma projection_at_radius {m : ℕ} {A B O : Set (Vec m)}
    (hA : ConvexBody A) (hB : ConvexBody B) (hO : ConvexBody O)
    (hm : ∀ x ∈ A, ∀ y ∈ B, (1 / 2 : ℝ) • (x + y) ∈ O)
    {γ : ℝ}
    (hγ : γ = Real.log (volume.real O) -
      (Real.log (volume.real A) + Real.log (volume.real B)) / 2)
    (v : Vec m) {R : ℝ} (hR : 0 < R)
    {j : ℕ} (hj : j = 2 ∨ j = 4)
    (bA : ∀ y ∈ A, |∑ i, v i * (y i - mean (unif A) i)| ≤ R)
    (bB : ∀ y ∈ B, |∑ i, v i * (y i - mean (unif B) i)| ≤ R)
    (bO : ∀ y ∈ O, |∑ i, v i * (y i - mean (unif O) i)| ≤ R) :
    0 ≤ γ ∧
    |∑ i, v i * (mean (unif A) i + mean (unif B) i - 2 * mean (unif O) i)| ≤
      16 * R * γ ∧
    |dirMoment A v j + dirMoment B v j - 2 * dirMoment O v j| ≤
      12000 * R ^ j * γ ∧
    (dirMoment A v j - dirMoment B v j) ^ 2 ≤
      60000 * R ^ (2 * j) * γ := by
  let X (K : Set (Vec m)) (y : Vec m) :=
    (∑ i, v i * (y i - mean (unif K) i)) / R
  let d := (∑ i, v i * (mean (unif A) i + mean (unif B) i -
    2 * mean (unif O) i)) / (2 * R)
  obtain ⟨xA, ha, iA⟩ := projection_data hA v j hR bA
  obtain ⟨xB, hb, iB⟩ := projection_data hB v j hR bB
  obtain ⟨xO, _, iO⟩ := projection_data hO v j hR bO
  have he (x y : Vec m) :
      X O ((1 / 2 : ℝ) • (x + y)) = (X A x + X B y) / 2 + d := by
    dsimp only [X, d]
    rw [projection_mid_identity A B O v x y]
    ring
  have hd : |d| ≤ 2 := by
    obtain ⟨x, hx⟩ := hA.interior_nonempty.mono interior_subset
    obtain ⟨y, hy⟩ := hB.interior_nonempty.mono interior_subset
    have h₁ := abs_le.mp (show |X A x| ≤ 1 from xA x hx)
    have h₂ := abs_le.mp (show |X B y| ≤ 1 from xB y hy)
    have h₃ := abs_le.mp (show |X O ((1 / 2 : ℝ) • (x + y))| ≤ 1 from
      xO _ (hm x hx y hy))
    apply abs_le.mpr
    constructor <;> linarith only [h₁.1, h₁.2, h₂.1, h₂.2, h₃.1, h₃.2, he x y]
  obtain ⟨l, hl, hld⟩ : ∃ l : ℝ, |l| = 1 ∧ l * d = |d| := by
    rcases le_total 0 d with hd' | hd'
    · exact ⟨1, abs_one, by rw [one_mul, abs_of_nonneg hd']⟩
    · exact ⟨-1, by norm_num, by rw [neg_one_mul, abs_of_nonpos hd']⟩
  have hcont (K : Set (Vec m)) (c t : ℝ) :
      Continuous (fun y => c + l * X K y + t * X K y ^ j) := by
    dsimp only [X]
    fun_prop
  refine projection_rescale hR ?_
  refine projection_extract (d := d) (o := dirMoment O v j / R ^ j) ha hb ?_
  intro t s ht hs
  have hc := projection_coeff ht hs
  let C := 4 + 500 * s ^ 2 - |d| / 2
  refine projection_body_PL hA hB hO hm hγ
    (f := fun x => 4 + l * X A x + (t + s) * X A x ^ j)
    (g := fun y => 4 + l * X B y + (t - s) * X B y ^ j)
    (k := fun z => C + l * X O z + t * X O z ^ j)
    (hcont A 4 (t + s)) (hcont B 4 (t - s)) (hcont O C t)
    ?_ ?_ ?_ (iA 4 l (t + s)) (iB 4 l (t - s)) (iO C l t) ?_
  · intro x hx
    exact le_trans (by norm_num : (0 : ℝ) ≤ 2)
      (projection_weight_linear (j := j) hl (xA x hx) hc.1).1
  · intro y hy
    exact le_trans (by norm_num : (0 : ℝ) ≤ 2)
      (projection_weight_linear (j := j) hl (xB y hy) hc.2).1
  · intro z hz
    exact projection_output_nonneg (j := j) (s := s) hl (xO z hz) ht hd
  · intro x hx y hy
    exact projection_pointwise hj (xA x hx) (xB y hy) (xO _ (hm x hx y hy))
      (he x y) hl hld ht hs

/-- Passing to the endpoint of the radius bound also covers zero variance. -/
private lemma projection_close {K σ γ D x : ℝ} {n : ℕ}
    (hK : 1 ≤ K) (hσ : 0 ≤ σ) (hγ : 0 ≤ γ)
    (hD : D ≤ 60000) (hn : n ≤ 8)
    (h : ∀ R : ℝ, K * σ < R → x ≤ D * R ^ n * γ) :
    x ≤ 60000 * K ^ 8 * σ ^ n * γ := by
  have hK' : 0 ≤ K := zero_le_one.trans hK
  have hx : K * σ ∈ closure (Ioi (K * σ)) := by
    rw [closure_Ioi]
    exact le_rfl
  have hlim : x ≤ D * (K * σ) ^ n * γ :=
    le_on_closure (s := Ioi (K * σ)) (f := fun _ => x)
      (g := fun r => D * r ^ n * γ) (fun r hr => h r hr)
      continuousOn_const (by fun_prop) hx
  rw [mul_pow, ← mul_assoc] at hlim
  refine hlim.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hσ n)) hγ)
  exact mul_le_mul hD (pow_le_pow_right₀ hK hn) (pow_nonneg hK' n) (by norm_num)

/-- The comparison of scalar quantiles in bounded dimension. The set `O` contains the
midpoints of `A` and `B`. -/
theorem projection_compare (r₀ : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ m : ℕ, m ≤ r₀ →
    ∀ A B O : Set (Vec m), ConvexBody A → ConvexBody B → ConvexBody O →
      (∀ y ∈ A, ∀ z ∈ B, (1 / 2 : ℝ) • (y + z) ∈ O) → ∀ γ : ℝ,
      γ = Real.log (volume.real O) - (Real.log (volume.real A) + Real.log (volume.real B)) / 2 →
      γ ≤ 1 → ∀ (v : Vec m) (σ : ℝ), σ = Real.sqrt (quad (cov (unif O)) v) →
      quad (cov (unif A)) v ≤ 4 * quad (cov (unif O)) v →
      quad (cov (unif B)) v ≤ 4 * quad (cov (unif O)) v →
        0 ≤ γ ∧
        |∑ i, v i * (mean (unif A) i + mean (unif B) i - 2 * mean (unif O) i)| ≤ c * σ * γ ∧
        ∀ j : ℕ, j = 2 ∨ j = 4 →
          |dirMoment A v j + dirMoment B v j - 2 * dirMoment O v j| ≤ c * σ ^ j * γ ∧
          (dirMoment A v j - dirMoment B v j) ^ 2 ≤ c * σ ^ (2 * j) * γ := by
  let K := 4 * (4 : ℝ) ^ r₀
  have hK : 1 ≤ K := by
    have hp : (1 : ℝ) ≤ 4 ^ r₀ := one_le_pow₀ (by norm_num)
    dsimp only [K]
    linarith
  have hK0 : 0 ≤ K := zero_le_one.trans hK
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  refine ⟨60000 * K ^ 8, by positivity, ?_⟩
  intro m hm A B O hA hB hO hmid γ hγ _ v σ hσ hqa hqb
  have hσ0 : 0 ≤ σ := by rw [hσ]; exact Real.sqrt_nonneg _
  have hq : quad (cov (unif O)) v ≤ σ ^ 2 := by
    rw [hσ, Real.sq_sqrt']
    exact le_max_left _ _
  have hA' := projection_radius hm hA v hσ0
    (show quad (cov (unif A)) v ≤ 4 * σ ^ 2 by linarith only [hqa, hq])
  have hB' := projection_radius hm hB v hσ0
    (show quad (cov (unif B)) v ≤ 4 * σ ^ 2 by linarith only [hqb, hq])
  have hO' := projection_radius hm hO v hσ0
    (show quad (cov (unif O)) v ≤ 4 * σ ^ 2 by
      linarith only [hq, sq_nonneg σ])
  have hall (R : ℝ) (hr : K * σ < R) (j : ℕ) (hj : j = 2 ∨ j = 4) :=
    projection_at_radius hA hB hO hmid hγ v
      (lt_of_le_of_lt (mul_nonneg hK0 hσ0) hr) hj
      (fun y hy => (hA' y hy).trans hr.le)
      (fun y hy => (hB' y hy).trans hr.le)
      (fun y hy => (hO' y hy).trans hr.le)
  have hγ0 : 0 ≤ γ :=
    (hall (K * σ + 1) (by linarith) 2 (Or.inl rfl)).1
  refine ⟨hγ0, ?_, ?_⟩
  · rw [← pow_one σ]
    refine projection_close (D := 16) hK hσ0 hγ0 (by norm_num) (by decide) ?_
    intro R hr
    rw [pow_one]
    exact (hall R hr 2 (Or.inl rfl)).2.1
  · intro j hj
    constructor
    · refine projection_close (D := 12000) hK hσ0 hγ0 (by norm_num) (by omega) ?_
      intro R hr
      exact (hall R hr j hj).2.2.1
    · refine projection_close (D := 60000) hK hσ0 hγ0 le_rfl (by omega) ?_
      intro R hr
      exact (hall R hr j hj).2.2.2

end CubeMarginal
