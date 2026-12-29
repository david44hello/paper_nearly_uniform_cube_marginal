-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.PlanarOdd
public import CubeMarginal.Core.ChordSecond
public import CubeMarginal.Core.FamilyBound
public import CubeMarginal.Core.BaseTv
public import CubeMarginal.Core.BodyTools
public import CubeMarginal.Core.CompareTools
public import CubeMarginal.Core.HessTools

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

/-! ### Functions on the chord -/

section Chord

variable {d : ℕ} {p₀ C₀ : ℝ} {π : Measure (Vec d × Vec d)}

private theorem chord_ae (h : ChordLaw p₀ C₀ d π) :
    ∀ᵐ z ∂π, z.1 ∈ openCube d ∧ z.2 ∈ openCube d ∧ mid z ∈ openCube d :=
  h.chord.mono fun _ hz => chord_points hz

private theorem chord_fst (h : ChordLaw p₀ C₀ d π) {f : Vec d → ℝ}
    (hf : ContinuousOn f (cube d)) :
    Integrable (fun z => f z.1) π ∧ (∫ z, f z.1 ∂π) = ∫ x, f x ∂cubeProb d := by
  have hf' : Integrable f (π.map Prod.fst) := by rw [h.fst]; exact integrable_cube hf
  refine ⟨hf'.comp_measurable measurable_fst, ?_⟩
  rw [← h.fst, integral_map measurable_fst.aemeasurable hf'.aestronglyMeasurable]

private theorem chord_snd (h : ChordLaw p₀ C₀ d π) {f : Vec d → ℝ}
    (hf : ContinuousOn f (cube d)) :
    Integrable (fun z => f z.2) π ∧ (∫ z, f z.2 ∂π) = ∫ x, f x ∂cubeProb d := by
  have hs : π.map Prod.snd = cubeProb d := by
    rw [← h.fst]
    conv_rhs => rw [← h.symm]
    rw [Measure.map_map measurable_fst measurable_swap]
    rfl
  have hf' : Integrable f (π.map Prod.snd) := by rw [hs]; exact integrable_cube hf
  refine ⟨hf'.comp_measurable measurable_snd, ?_⟩
  rw [← hs, integral_map measurable_snd.aemeasurable hf'.aestronglyMeasurable]

private theorem chord_mid (h : ChordLaw p₀ C₀ d π) {f : Vec d → ℝ}
    (hf : ContinuousOn f (cube d)) : Integrable (fun z => f (mid z)) π := by
  obtain ⟨M, hM, hle⟩ := h.mid_le
  have hmid : Measurable (mid : Vec d × Vec d → Vec d) := by unfold mid; fun_prop
  exact (((integrable_cube hf).smul_measure hM).mono_measure hle).comp_measurable hmid

/-- The square of a difference is integrable. -/
private theorem chord_sq (h : ChordLaw p₀ C₀ d π) {f : Vec d → ℝ}
    (hf : ContinuousOn f (cube d)) : Integrable (fun z => (f z.1 - f z.2) ^ 2) π := by
  have i1 := (chord_fst h (hf.pow 2)).1
  have i2 := (chord_snd h (hf.pow 2)).1
  refine ((i1.add i2).const_mul 2).mono'
    (((chord_fst h hf).1.sub (chord_snd h hf).1).aestronglyMeasurable.pow 2)
    (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  simp only [Pi.add_apply, Pi.pow_apply]
  nlinarith [sq_nonneg (f z.1 + f z.2)]

private theorem chord_poincare (h : ChordLaw p₀ C₀ d π) {f : Vec d → ℝ}
    (hf : ContinuousOn f (cube d)) :
    (∫ x, (f x - ∫ y, f y ∂cubeProb d) ^ 2 ∂cubeProb d) ≤ C₀ * ∫ z, (f z.1 - f z.2) ^ 2 ∂π := by
  classical
  set g : Vec d → ℝ := (cube d).piecewise f 0 with hg
  have hgm : Measurable g := hf.measurable_piecewise continuousOn_const (measurableSet_cube d)
  have hfg {x : Vec d} (hx : x ∈ cube d) : g x = f x := piecewise_eq_of_mem _ _ _ hx
  have hb : BoundedOnCube g := by
    obtain ⟨M, hM⟩ := (isCompact_cube d).exists_bound_of_continuousOn hf
    refine ⟨M, fun x hx => ?_⟩
    rw [hfg (openCube_subset_cube d hx)]
    exact hM x (openCube_subset_cube d hx)
  have hmain := h.poincare g hgm hb
  have e1 : (∫ y, g y ∂cubeProb d) = ∫ y, f y ∂cubeProb d :=
    integral_congr_ae ((ae_mem_cube d).mono fun y hy => hfg hy)
  have l1 : (∫ x, (g x - ∫ y, g y ∂cubeProb d) ^ 2 ∂cubeProb d) =
      ∫ x, (f x - ∫ y, f y ∂cubeProb d) ^ 2 ∂cubeProb d :=
    integral_congr_ae ((ae_mem_cube d).mono fun x hx => by simp only [hfg hx, e1])
  have l2 : (∫ z, (g z.1 - g z.2) ^ 2 ∂π) = ∫ z, (f z.1 - f z.2) ^ 2 ∂π :=
    integral_congr_ae ((chord_ae h).mono fun z hz => by
      simp only [hfg (openCube_subset_cube d hz.1), hfg (openCube_subset_cube d hz.2.1)])
  rwa [l1, l2] at hmain

/-- The second moment is the variance and the square of the mean. -/
private theorem second_moment {f : Vec d → ℝ} (hf : ContinuousOn f (cube d)) :
    (∫ x, f x ^ 2 ∂cubeProb d) = (∫ x, (f x - ∫ y, f y ∂cubeProb d) ^ 2 ∂cubeProb d) +
      (∫ y, f y ∂cubeProb d) ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ y, f y ∂cubeProb d := ⟨_, rfl⟩
  rw [← hm]
  have i1 : Integrable (fun x => (f x - m) ^ 2) (cubeProb d) :=
    integrable_cube ((hf.sub continuousOn_const).pow 2)
  have i2 : Integrable (fun x => 2 * m * f x) (cubeProb d) := (integrable_cube hf).const_mul _
  have i3 : Integrable (fun x => (f x - m) ^ 2 + 2 * m * f x) (cubeProb d) := i1.add i2
  have he : (fun x => f x ^ 2) = fun x => ((f x - m) ^ 2 + 2 * m * f x) - m ^ 2 := by
    funext x; ring
  rw [he, integral_sub i3 (integrable_const _), integral_add i1 i2, integral_const_mul, ← hm,
    integral_const, probReal_univ, one_smul]
  ring

/-- Moments of a sum of squares of odd functions whose increments are controlled. -/
private theorem odd_squares {κ : Type} [Fintype κ] (h : ChordLaw p₀ C₀ d π) (hC₀ : 0 < C₀)
    {H : κ → Vec d → ℝ} (hc : ∀ j, ContinuousOn (H j) (cube d))
    (ho : ∀ j, ∀ x ∈ cube d, H j (-x) = -H j x) {g : Vec d × Vec d → ℝ} (hg : Integrable g π)
    (hg2 : Integrable (fun z => g z ^ 2) π)
    (hle : ∀ᵐ z ∂π, ∑ j, (H j z.1 - H j z.2) ^ 2 ≤ g z) :
    (∫ x, ∑ j, H j x ^ 2 ∂cubeProb d) ≤ C₀ * ∫ z, g z ∂π ∧
    (∫ x, (∑ j, H j x ^ 2) ^ 2 ∂cubeProb d) ≤
      2 * (C₀ * ∫ z, g z ∂π) ^ 2 + 16 * C₀ ^ 2 * ∫ z, g z ^ 2 ∂π := by
  have hP : ContinuousOn (fun x => ∑ j, H j x ^ 2) (cube d) :=
    continuousOn_finsetSum _ fun j _ => (hc j).pow 2
  obtain ⟨P, hPd⟩ : ∃ P : Vec d → ℝ, P = fun x => ∑ j, H j x ^ 2 := ⟨_, rfl⟩
  rw [← hPd] at hP
  have hP0 (x : Vec d) : 0 ≤ P x := by rw [hPd]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have h1 : (∫ x, P x ∂cubeProb d) ≤ C₀ * ∫ z, g z ∂π := by
    have e1 : (∫ x, P x ∂cubeProb d) = ∑ j, ∫ x, H j x ^ 2 ∂cubeProb d := by
      rw [hPd]; exact integral_finsetSum _ fun j _ => integrable_cube ((hc j).pow 2)
    have e2 (j : κ) : (∫ x, H j x ^ 2 ∂cubeProb d) ≤ C₀ * ∫ z, (H j z.1 - H j z.2) ^ 2 ∂π := by
      have := chord_poincare h (hc j)
      rwa [integral_cube_odd (ho j), show (fun x => (H j x - 0) ^ 2) = fun x => H j x ^ 2 by
        funext x; rw [sub_zero]] at this
    calc _ ≤ ∑ j, C₀ * ∫ z, (H j z.1 - H j z.2) ^ 2 ∂π := by
          rw [e1]; exact Finset.sum_le_sum fun j _ => e2 j
      _ = C₀ * ∫ z, ∑ j, (H j z.1 - H j z.2) ^ 2 ∂π := by
          rw [← Finset.mul_sum, integral_finsetSum _ fun j _ => chord_sq h (hc j)]
      _ ≤ _ := mul_le_mul_of_nonneg_left (integral_mono_ae
          (integrable_finsetSum _ fun j _ => chord_sq h (hc j)) hg hle) hC₀.le
  have h2 : C₀ * (∫ z, (P z.1 - P z.2) ^ 2 ∂π) ≤
      1 / 2 * (∫ x, P x ^ 2 ∂cubeProb d) + 8 * C₀ ^ 2 * ∫ z, g z ^ 2 ∂π := by
    have a1 := chord_fst h (hP.pow 2)
    have a2 := chord_snd h (hP.pow 2)
    have i1 : Integrable (fun z : Vec d × Vec d => 1 / 4 * P z.1 ^ 2) π := a1.1.const_mul _
    have i2 : Integrable (fun z : Vec d × Vec d => 1 / 4 * P z.2 ^ 2) π := a2.1.const_mul _
    have i3 : Integrable (fun z => 8 * C₀ ^ 2 * g z ^ 2) π := hg2.const_mul _
    have i23 : Integrable (fun z => 1 / 4 * P z.2 ^ 2 + 8 * C₀ ^ 2 * g z ^ 2) π := i2.add i3
    have hpt : ∀ᵐ z ∂π, C₀ * (P z.1 - P z.2) ^ 2 ≤
        1 / 4 * P z.1 ^ 2 + (1 / 4 * P z.2 ^ 2 + 8 * C₀ ^ 2 * g z ^ 2) := by
      filter_upwards [hle] with z hz
      have b1 : P z.1 - P z.2 = ∑ j, (H j z.1 - H j z.2) * (H j z.1 + H j z.2) := by
        rw [hPd]; simp only [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      have b2 : (P z.1 - P z.2) ^ 2 ≤
          (∑ j, (H j z.1 - H j z.2) ^ 2) * ∑ j, (H j z.1 + H j z.2) ^ 2 := by
        rw [b1]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      have b3 : (∑ j, (H j z.1 + H j z.2) ^ 2) ≤ 2 * (P z.1 + P z.2) := by
        rw [hPd]; simp only [← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (H j z.1 - H j z.2)]
      have b4 : 0 ≤ ∑ j, (H j z.1 - H j z.2) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      have b5 : 0 ≤ P z.1 + P z.2 := add_nonneg (hP0 _) (hP0 _)
      have b6 : (P z.1 - P z.2) ^ 2 ≤ g z * (2 * (P z.1 + P z.2)) :=
        b2.trans ((mul_le_mul_of_nonneg_left b3 b4).trans
          (mul_le_mul_of_nonneg_right hz (by positivity)))
      have b7 := mul_le_mul_of_nonneg_left b6 hC₀.le
      nlinarith [sq_nonneg (P z.1 + P z.2 - 8 * C₀ * g z), sq_nonneg (P z.1 - P z.2)]
    have h3 := integral_mono_ae ((chord_sq h hP).const_mul C₀) (i1.add i23) hpt
    simp only [Pi.add_apply] at h3
    rw [integral_const_mul, integral_add i1 i23, integral_add i2 i3, integral_const_mul,
      integral_const_mul, integral_const_mul] at h3
    have e1 : (∫ z : Vec d × Vec d, P z.1 ^ 2 ∂π) = ∫ x, P x ^ 2 ∂cubeProb d := a1.2
    have e2 : (∫ z : Vec d × Vec d, P z.2 ^ 2 ∂π) = ∫ x, P x ^ 2 ∂cubeProb d := a2.2
    rw [e1, e2] at h3
    linarith
  have h3 := second_moment hP
  have h4 := chord_poincare h hP
  have h5 : 0 ≤ ∫ x, P x ∂cubeProb d := integral_nonneg hP0
  have h6 : (∫ x, P x ∂cubeProb d) ^ 2 ≤ (C₀ * ∫ z, g z ∂π) ^ 2 := pow_le_pow_left₀ h5 h1 2
  have e3 : (∫ x, (∑ j, H j x ^ 2) ^ 2 ∂cubeProb d) = ∫ x, P x ^ 2 ∂cubeProb d := by rw [hPd]
  have e4 : (∫ x, ∑ j, H j x ^ 2 ∂cubeProb d) = ∫ x, P x ∂cubeProb d := by rw [hPd]
  rw [e3, e4]
  exact ⟨h1, by linarith⟩

end Chord

/-! ### The odd parts of moving planar bodies -/

/-- What `planar_odd` says about the constant and the sequence. -/
private structure OddData (C : ℝ) (Φ : Set (Vec 2) → ℕ → ℝ) : Prop where
  pos : 0 < C
  body : ∀ B, ConvexBody B → Summable (fun n => Φ B n ^ 2) ∧ (∑' n, Φ B n ^ 2) ≤ 1 ∧
      (∀ n, Φ ((fun y => -y) '' B) n = -Φ B n) ∧ 0 ≤ skew B ∧ skew B ≤ C ∧
      (frobSq (matLog (cov (unif B))) ≤ 1 → skew B ≤ C * ∑' n, Φ B n ^ 2)
  chord : ∀ A B O, ConvexBody A → ConvexBody B → ConvexBody O →
      (∀ y ∈ A, ∀ z ∈ B, (1 / 2 : ℝ) • (y + z) ∈ O) →
        (∑' n, (Φ A n - Φ B n) ^ 2) ≤ C * (Real.log (volume.real O) -
          (Real.log (volume.real A) + Real.log (volume.real B)) / 2)
  cont : ∀ (d : ℕ) (r : ℝ) (F : Vec d → Set (Vec 2)), 1 < r → MovingBody r F → ∀ n,
      ContinuousOn (fun x => Φ (F x) n) (box d r)

section Bodies

variable {d N : ℕ} {r ε C : ℝ} {u : Vec d → ℝ} {Φ : Set (Vec 2) → ℕ → ℝ}
  {F : Fin N → Vec d → Set (Vec 2)}

/-- The squared length of the odd part of one body. -/
private def oddLen (Φ : Set (Vec 2) → ℕ → ℝ) (B : Set (Vec 2)) : ℝ := ∑' n, Φ B n ^ 2

private theorem oddLen_nonneg (Φ : Set (Vec 2) → ℕ → ℝ) (B : Set (Vec 2)) : 0 ≤ oddLen Φ B :=
  tsum_nonneg fun _ => sq_nonneg _

private theorem box_mid {a b : Vec d} (ha : a ∈ box d r) (hb : b ∈ box d r) :
    mid (a, b) ∈ box d r := by
  intro i
  have h1 := abs_lt.mp (ha i)
  have h2 := abs_lt.mp (hb i)
  simp only [mid, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  exact abs_lt.mpr ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩

/-- The increments of the odd parts along a chord. -/
private theorem odd_increment (hΦ : OddData C Φ) (hF : ∀ i, MovingBody r (F i))
    (hrest : ConcaveOn ℝ (box d r) (fun x => u x - ∑ i, volLog (F i) x)) {a b : Vec d}
    (ha : a ∈ box d r) (hb : b ∈ box d r) (M : ℕ) :
    (∑ j : Fin N × Fin M, (Φ (F j.1 a) j.2 - Φ (F j.1 b) j.2) ^ 2) ≤ C * midGap u a b := by
  have hm := box_mid ha hb
  have h1 (i : Fin N) : (∑ n : Fin M, (Φ (F i a) n - Φ (F i b) n) ^ 2) ≤
      C * midGap (volLog (F i)) a b := by
    have hs : Summable fun n => (Φ (F i a) n - Φ (F i b) n) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun n => sq_nonneg _) (fun n => ?_)
        (((hΦ.body _ ((hF i).body a ha)).1.add (hΦ.body _ ((hF i).body b hb)).1).mul_left 2)
      nlinarith [sq_nonneg (Φ (F i a) n + Φ (F i b) n)]
    have h2 := hΦ.chord (F i a) (F i b) (F i (mid (a, b))) ((hF i).body a ha) ((hF i).body b hb)
      ((hF i).body _ hm) (fun y hy z hz => by
        have := (hF i).moving a ha b hb (1 / 2) ⟨by norm_num, by norm_num⟩ y hy z hz
        have e1 : (1 - 1 / 2 : ℝ) • y + (1 / 2 : ℝ) • z = (1 / 2 : ℝ) • (y + z) := by module
        have e2 : (1 - 1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = mid (a, b) := by simp only [mid]; module
        rwa [e1, e2] at this)
    refine le_trans ?_ h2
    rw [Fin.sum_univ_eq_sum_range (fun n => (Φ (F i a) n - Φ (F i b) n) ^ 2) M]
    exact hs.sum_le_tsum _ fun n _ => sq_nonneg _
  have h3 : (∑ i, midGap (volLog (F i)) a b) ≤ midGap u a b := by
    have h4 := hrest.2 ha hb (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      (by norm_num)
    have e2 : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = mid (a, b) := by simp only [mid]; module
    rw [e2] at h4
    simp only [smul_eq_mul] at h4
    have e3 : (∑ i, midGap (volLog (F i)) a b) = (∑ i, volLog (F i) (mid (a, b))) -
        ((∑ i, volLog (F i) a) + ∑ i, volLog (F i) b) / 2 := by
      simp only [midGap]
      rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [e3, midGap]
    linarith
  calc _ = ∑ i, ∑ n : Fin M, (Φ (F i a) n - Φ (F i b) n) ^ 2 := by
        rw [Fintype.sum_prod_type]
    _ ≤ ∑ i, C * midGap (volLog (F i)) a b := Finset.sum_le_sum fun i _ => h1 i
    _ = C * ∑ i, midGap (volLog (F i)) a b := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hΦ.pos.le

/-- First and second moments of the total squared length of the odd parts. -/
private theorem odd_moments {p₀ C₀ C₂ : ℝ} {π : Measure (Vec d × Vec d)} (hΦ : OddData C Φ)
    (hπ : ChordLaw p₀ C₀ d π) (hC₀ : 0 < C₀) (hu : EvenProfile u ε r)
    (hF : ∀ i, MovingBody r (F i))
    (hrest : ConcaveOn ℝ (box d r) (fun x => u x - ∑ i, volLog (F i) x))
    (g1 : (∫ z, midGap u z.1 z.2 ∂π) ≤ 2 * deltaOf u)
    (g2 : (∫ z, midGap u z.1 z.2 ^ 2 ∂π) ≤ C₂ * ε * deltaOf u) (hD : 0 ≤ deltaOf u) :
    AEStronglyMeasurable (fun x => ∑ i, oddLen Φ (F i x)) (cubeProb d) ∧
    (∫ x, ∑ i, oddLen Φ (F i x) ∂cubeProb d) ≤ 2 * C₀ * C * deltaOf u ∧
    (∫ x, (∑ i, oddLen Φ (F i x)) ^ 2 ∂cubeProb d) ≤
      2 * (2 * C₀ * C * deltaOf u) ^ 2 + 16 * C₀ ^ 2 * (C ^ 2 * (C₂ * ε * deltaOf u)) := by
  have hbox := cube_subset_box (d := d) hu.one_lt
  have hcu := hu.continuousOn_cube
  have hneg {x : Vec d} (hx : x ∈ box d r) (i : Fin N) : F i (-x) = (fun y => -y) '' F i x := by
    ext y
    constructor
    · intro hy
      exact ⟨-y, ((hF i).symm x hx (-y)).mpr (by rwa [neg_neg]), neg_neg y⟩
    · rintro ⟨z, hz, rfl⟩
      exact ((hF i).symm x hx z).mp hz
  -- the defect of `u` is bounded on chords
  have ig : Integrable (fun z : Vec d × Vec d => midGap u z.1 z.2) π :=
    (chord_mid hπ hcu).sub (((chord_fst hπ hcu).1.add (chord_snd hπ hcu).1).div_const 2)
  have ig2 : Integrable (fun z : Vec d × Vec d => midGap u z.1 z.2 ^ 2) π := by
    obtain ⟨U, hU⟩ := (isCompact_cube d).exists_bound_of_continuousOn hcu
    haveI := hπ.prob
    refine Integrable.of_bound (ig.aestronglyMeasurable.pow 2) ((2 * U) ^ 2) ?_
    filter_upwards [chord_ae hπ] with z hz
    have a1 := abs_le.mp (hU _ (openCube_subset_cube d hz.1))
    have a2 := abs_le.mp (hU _ (openCube_subset_cube d hz.2.1))
    have a3 := abs_le.mp (hU _ (openCube_subset_cube d hz.2.2))
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine sq_le_sq' ?_ ?_ <;> simp only [midGap] <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
  have ig' : Integrable (fun z : Vec d × Vec d => C * midGap u z.1 z.2) π := ig.const_mul C
  have ig2' : Integrable (fun z : Vec d × Vec d => (C * midGap u z.1 z.2) ^ 2) π := by
    simp only [mul_pow]; exact ig2.const_mul _
  -- partial sums
  obtain ⟨P, hP⟩ : ∃ P : ℕ → Vec d → ℝ,
      P = fun M x => ∑ j : Fin N × Fin M, Φ (F j.1 x) j.2 ^ 2 := ⟨_, rfl⟩
  have hcΦ (i : Fin N) (n : ℕ) : ContinuousOn (fun x => Φ (F i x) n) (cube d) :=
    (hΦ.cont d r (F i) hu.one_lt (hF i) n).mono hbox
  have hPc (M : ℕ) : ContinuousOn (P M) (cube d) := by
    rw [hP]; exact continuousOn_finsetSum _ fun j _ => (hcΦ j.1 j.2).pow 2
  have hPm (M : ℕ) := odd_squares hπ hC₀ (κ := Fin N × Fin M)
    (H := fun j x => Φ (F j.1 x) j.2) (fun j => hcΦ j.1 j.2)
    (fun j x hx => by
      rw [hneg (hbox hx)]; exact (hΦ.body _ ((hF j.1).body x (hbox hx))).2.2.1 _)
    ig' ig2' ((chord_ae hπ).mono fun z hz => odd_increment hΦ hF hrest
      (hbox (openCube_subset_cube d hz.1)) (hbox (openCube_subset_cube d hz.2.1)) M)
  have hb1 : C₀ * (∫ z, C * midGap u z.1 z.2 ∂π) ≤ 2 * C₀ * C * deltaOf u := by
    rw [integral_const_mul]
    have := mul_le_mul_of_nonneg_left g1 (mul_pos hC₀ hΦ.pos).le
    linarith
  have hb0 : 0 ≤ C₀ * (∫ z, C * midGap u z.1 z.2 ∂π) := by
    refine le_trans (integral_nonneg fun x => ?_) (hPm 0).1
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb2 : (∫ z, (C * midGap u z.1 z.2) ^ 2 ∂π) ≤ C ^ 2 * (C₂ * ε * deltaOf u) := by
    simp only [mul_pow]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left g2 (sq_nonneg _)
  have hP1 (M : ℕ) : (∫ x, P M x ∂cubeProb d) ≤ 2 * C₀ * C * deltaOf u := by
    rw [hP]; exact (hPm M).1.trans hb1
  have hP2 (M : ℕ) : (∫ x, P M x ^ 2 ∂cubeProb d) ≤
      2 * (2 * C₀ * C * deltaOf u) ^ 2 + 16 * C₀ ^ 2 * (C ^ 2 * (C₂ * ε * deltaOf u)) := by
    rw [hP]
    refine (hPm M).2.trans (add_le_add ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hb1 2) (by norm_num)
    · exact mul_le_mul_of_nonneg_left hb2 (by positivity)
  -- the limit
  have hsplit (M : ℕ) (x : Vec d) : P M x = ∑ i, ∑ n ∈ Finset.range M, Φ (F i x) n ^ 2 := by
    rw [hP]
    simp only [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ => Fin.sum_univ_eq_sum_range (fun n => Φ (F i x) n ^ 2) M
  have hlim {x : Vec d} (hx : x ∈ cube d) :
      Tendsto (fun M => P M x) atTop (𝓝 (∑ i, oddLen Φ (F i x))) := by
    simp only [hsplit]
    exact tendsto_finsetSum _ fun i _ =>
      (hΦ.body _ ((hF i).body x (hbox hx))).1.hasSum.tendsto_sum_nat
  have hbd {x : Vec d} (hx : x ∈ cube d) (M : ℕ) : 0 ≤ P M x ∧ P M x ≤ N := by
    rw [hsplit]
    refine ⟨Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
    calc _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => by
          obtain ⟨s1, s2, -⟩ := hΦ.body _ ((hF i).body x (hbox hx))
          exact (s1.sum_le_tsum _ fun n _ => sq_nonneg _).trans s2
      _ = N := by simp
  have hae : ∀ᵐ x ∂cubeProb d, Tendsto (fun M => P M x) atTop (𝓝 (∑ i, oddLen Φ (F i x))) :=
    (ae_mem_cube d).mono fun x hx => hlim hx
  have hmeas (M : ℕ) : AEStronglyMeasurable (P M) (cubeProb d) :=
    (integrable_cube (hPc M)).aestronglyMeasurable
  refine ⟨aestronglyMeasurable_of_tendsto_ae atTop hmeas hae, ?_, ?_⟩
  · refine le_of_tendsto' (tendsto_integral_of_dominated_convergence (fun _ => (N : ℝ)) hmeas
      (integrable_const _) (fun M => (ae_mem_cube d).mono fun x hx => ?_) hae) hP1
    rw [Real.norm_of_nonneg (hbd hx M).1]; exact (hbd hx M).2
  · refine le_of_tendsto' (tendsto_integral_of_dominated_convergence (fun _ => (N : ℝ) ^ 2)
      (fun M => (hmeas M).pow 2) (integrable_const _)
      (fun M => (ae_mem_cube d).mono fun x hx => ?_) (hae.mono fun x hx => hx.pow 2)) hP2
    simp only [Pi.pow_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hbd hx M).1 (hbd hx M).2 2

/-- The blocks with a large shape. -/
private theorem large_sum (T : Fin N → ℝ) (hT : ∀ i, 0 ≤ T i) :
    (∑ i, if 1 < T i then T i else 0) ≤ 4 * max (Real.sqrt (∑ i, T i) - 1 / 2) 0 ^ 2 := by
  by_cases h : ∃ i, 1 < T i
  · obtain ⟨i, hi⟩ := h
    have h0 : 0 ≤ ∑ i, T i := Finset.sum_nonneg fun i _ => hT i
    have h1 : 1 ≤ ∑ i, T i := hi.le.trans (Finset.single_le_sum (fun i _ => hT i) (Finset.mem_univ i))
    have h2 : 1 ≤ Real.sqrt (∑ i, T i) := Real.one_le_sqrt.mpr h1
    have h3 : Real.sqrt (∑ i, T i) ^ 2 = ∑ i, T i := Real.sq_sqrt h0
    rw [max_eq_left (by linarith)]
    calc _ ≤ ∑ i, T i := Finset.sum_le_sum fun i _ => by
          split_ifs
          · exact le_rfl
          · exact hT i
      _ = Real.sqrt (∑ i, T i) ^ 2 := h3.symm
      _ ≤ _ := by nlinarith
  · simp only [not_exists] at h
    rw [Finset.sum_eq_zero fun i _ => if_neg (h i)]
    positivity

/-- The skewness of all bodies at one point. -/
private theorem skew_point (hΦ : OddData C Φ) {x : Vec d} (hF : ∀ i, ConvexBody (F i x)) :
    (∑ i, skew (F i x)) ≤ C * (∑ i, oddLen Φ (F i x)) +
      4 * C * max (blockLen (fun i => secLog (F i)) x - 1 / 2) 0 ^ 2 ∧
    (∑ i, skew (F i x) ^ 2) ≤ C ^ 2 * (∑ i, oddLen Φ (F i x) ^ 2) +
      4 * C ^ 2 * max (blockLen (fun i => secLog (F i)) x - 1 / 2) 0 ^ 2 := by
  have hC := hΦ.pos
  obtain ⟨T, hT⟩ : ∃ T : Fin N → ℝ, T = fun i => sqNorm (secLog (F i) x) := ⟨_, rfl⟩
  have hT0 (i : Fin N) : 0 ≤ T i := by rw [hT]; exact sqNorm_nonneg _
  have hl := large_sum T hT0
  have hbl : blockLen (fun i => secLog (F i)) x = Real.sqrt (∑ i, T i) := by rw [hT]; rfl
  rw [hbl]
  have key (i : Fin N) : 0 ≤ skew (F i x) ∧
      (skew (F i x) ≤ C * oddLen Φ (F i x) ∨ 1 < T i ∧ skew (F i x) ≤ C) := by
    obtain ⟨-, -, -, h1, h2, h3⟩ := hΦ.body _ (hF i)
    refine ⟨h1, ?_⟩
    rcases le_or_gt (T i) 1 with h | h
    · refine Or.inl (h3 ?_)
      rw [hT] at h
      simp only [secLog, sqNorm_flat] at h
      exact h
    · exact Or.inr ⟨h, h2⟩
  have k1 (i : Fin N) : skew (F i x) ≤ C * oddLen Φ (F i x) + C * (if 1 < T i then T i else 0) := by
    have h0 := oddLen_nonneg Φ (F i x)
    obtain ⟨-, h | ⟨h, h'⟩⟩ := key i
    · have : 0 ≤ C * (if 1 < T i then T i else 0) := by
        split_ifs
        · exact mul_nonneg hC.le (hT0 i)
        · rw [mul_zero]
      linarith
    · rw [if_pos h]
      nlinarith [mul_nonneg hC.le h0]
  have k2 (i : Fin N) : skew (F i x) ^ 2 ≤
      C ^ 2 * oddLen Φ (F i x) ^ 2 + C ^ 2 * (if 1 < T i then T i else 0) := by
    obtain ⟨h0, h | ⟨h, h'⟩⟩ := key i
    · have h1 : 0 ≤ C ^ 2 * (if 1 < T i then T i else 0) := by
        split_ifs
        · exact mul_nonneg (sq_nonneg _) (hT0 i)
        · rw [mul_zero]
      have h2 := pow_le_pow_left₀ h0 h 2
      rw [mul_pow] at h2
      linarith
    · rw [if_pos h]
      have h1 := pow_le_pow_left₀ h0 h' 2
      have h2 : 0 ≤ C ^ 2 * oddLen Φ (F i x) ^ 2 := by positivity
      nlinarith [sq_nonneg C]
  refine ⟨(Finset.sum_le_sum fun i _ => k1 i).trans ?_, (Finset.sum_le_sum fun i _ => k2 i).trans ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left hl hC.le]
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg C)]

/-- Removing the exponential weight. -/
private theorem weight_point {v S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) (hTS : T ≤ S) (hTS2 : T ≤ S ^ 2) :
    Real.exp v * S ≤ 3 * S + (max v 0 ^ 2 * Real.exp (2 * max v 0) + S ^ 2) ∧
    Real.exp v * T ≤ 3 * S ^ 2 + max v 0 ^ 2 * Real.exp (2 * max v 0) := by
  have hE := Real.exp_pos v
  have hW : 0 ≤ max v 0 ^ 2 * Real.exp (2 * max v 0) := by positivity
  rcases le_or_gt v 1 with h | h
  · have h1 : Real.exp v ≤ 3 := (Real.exp_le_exp.mpr h).trans
      (by have := Real.exp_one_lt_d9; linarith)
    refine ⟨?_, ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_right h1 hS, sq_nonneg S]
    · nlinarith [mul_le_mul_of_nonneg_right h1 hT]
  · have h2 : Real.exp v ^ 2 ≤ max v 0 ^ 2 * Real.exp (2 * max v 0) := by
      rw [max_eq_left (by linarith), ← Real.exp_nat_mul]
      have h3 : (1 : ℝ) ≤ v ^ 2 := one_le_pow₀ h.le
      have h4 := Real.exp_pos (2 * v)
      push_cast
      nlinarith
    have h5 : Real.exp v * S ≤ Real.exp v ^ 2 + S ^ 2 := by
      nlinarith [sq_nonneg (Real.exp v - S), mul_nonneg hE.le hS]
    refine ⟨by linarith, ?_⟩
    have h6 := mul_le_mul_of_nonneg_left hTS hE.le
    nlinarith [sq_nonneg S]

/-- The bound for bodies in good position. -/
private theorem excess_good {p₀ C₀ C₂ C₃ C₄ : ℝ} {π : Measure (Vec d × Vec d)} (hΦ : OddData C Φ)
    (hπ : ChordLaw p₀ C₀ d π) (hC₀ : 0 < C₀) (hC₂ : 0 < C₂) (hC₃ : 0 < C₃) (hC₄ : 0 < C₄)
    (hu : EvenProfile u ε r) (hε1 : ε ≤ 1) (hF : ∀ i, MovingBody r (F i))
    (hrest : ConcaveOn ℝ (box d r) (fun x => u x - ∑ i, volLog (F i) x))
    (g1 : (∫ z, midGap u z.1 z.2 ∂π) ≤ 2 * deltaOf u)
    (g2 : (∫ z, midGap u z.1 z.2 ^ 2 ∂π) ≤ C₂ * ε * deltaOf u)
    (hD : 0 ≤ deltaOf u) (hD2 : deltaOf u ≤ 2 * ε)
    (hW : (∫ x, max (u x) 0 ^ 2 * Real.exp (2 * max (u x) 0) ∂cubeProb d) ≤ C₃ * deltaOf u ^ 2)
    (hL : (∫ x, Real.exp (u x) * max (blockLen (fun i => secLog (F i)) x - 1 / 2) 0 ^ 2
      ∂cubeProb d) ≤ C₄ * deltaOf u ^ 2) :
    (∫ x, Real.exp (u x) * ∑ i, skew (F i x) ∂cubeProb d) ≤
      (C * (6 * C₀ * C + 2 * C₃ + (16 * C₀ ^ 2 * C ^ 2 + 16 * C₀ ^ 2 * C ^ 2 * C₂)) + 8 * C * C₄) *
        deltaOf u ∧
    (∫ x, Real.exp (u x) * ∑ i, skew (F i x) ^ 2 ∂cubeProb d) ≤
      (C ^ 2 * (3 * (16 * C₀ ^ 2 * C ^ 2 + 16 * C₀ ^ 2 * C ^ 2 * C₂) + 2 * C₃) + 8 * C ^ 2 * C₄) *
        ε * deltaOf u := by
  have hC := hΦ.pos
  have hε0 := hu.nonneg
  have hbox := cube_subset_box (d := d) hu.one_lt
  have hcu := hu.continuousOn_cube
  obtain ⟨m0, m1, m2⟩ := odd_moments hΦ hπ hC₀ hu hF hrest g1 g2 hD
  obtain ⟨S, hS⟩ : ∃ S : Vec d → ℝ, S = fun x => ∑ i, oddLen Φ (F i x) := ⟨_, rfl⟩
  obtain ⟨W, hWd⟩ : ∃ W : Vec d → ℝ, W = fun x => max (u x) 0 ^ 2 * Real.exp (2 * max (u x) 0) :=
    ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : Vec d → ℝ, Q = fun x => Real.exp (u x) *
    max (blockLen (fun i => secLog (F i)) x - 1 / 2) 0 ^ 2 := ⟨_, rfl⟩
  have hDD : deltaOf u ^ 2 ≤ 2 * (ε * deltaOf u) := by nlinarith
  have hDε : ε * deltaOf u ≤ deltaOf u := by nlinarith
  have hεD : 0 ≤ ε * deltaOf u := mul_nonneg hε0 hD
  have m0' : AEStronglyMeasurable S (cubeProb d) := by rw [hS]; exact m0
  have m1' : (∫ x, S x ∂cubeProb d) ≤ 2 * C₀ * C * deltaOf u := by rw [hS]; exact m1
  have m2' : (∫ x, S x ^ 2 ∂cubeProb d) ≤
      (16 * C₀ ^ 2 * C ^ 2 + 16 * C₀ ^ 2 * C ^ 2 * C₂) * (ε * deltaOf u) := by
    have h1 : (∫ x, S x ^ 2 ∂cubeProb d) = ∫ x, (∑ i, oddLen Φ (F i x)) ^ 2 ∂cubeProb d := by
      rw [hS]
    rw [h1]
    refine m2.trans ?_
    have h2 := mul_le_mul_of_nonneg_left hDD (show 0 ≤ 8 * C₀ ^ 2 * C ^ 2 by positivity)
    linarith
  have hWi : (∫ x, W x ∂cubeProb d) ≤ 2 * C₃ * (ε * deltaOf u) := by
    rw [hWd]; exact hW.trans (by linarith [mul_le_mul_of_nonneg_left hDD hC₃.le])
  have hQi : (∫ x, Q x ∂cubeProb d) ≤ 2 * C₄ * (ε * deltaOf u) := by
    rw [hQ]; exact hL.trans (by linarith [mul_le_mul_of_nonneg_left hDD hC₄.le])
  -- the sums at a point of the cube
  have hSb {x : Vec d} (hx : x ∈ cube d) : 0 ≤ S x ∧ S x ≤ N := by
    rw [hS]
    refine ⟨Finset.sum_nonneg fun i _ => oddLen_nonneg _ _, ?_⟩
    calc _ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ =>
          (hΦ.body _ ((hF i).body x (hbox hx))).2.1
      _ = N := by simp
  have iS : Integrable S (cubeProb d) := Integrable.of_bound m0' N
    ((ae_mem_cube d).mono fun x hx => by rw [Real.norm_of_nonneg (hSb hx).1]; exact (hSb hx).2)
  have iS2 : Integrable (fun x => S x ^ 2) (cubeProb d) := Integrable.of_bound (m0'.pow 2) (N ^ 2)
    ((ae_mem_cube d).mono fun x hx => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hSb hx).1 (hSb hx).2 2)
  have iW : Integrable W (cubeProb d) := by
    rw [hWd]
    have h1 : ContinuousOn (fun x => max (u x) 0) (cube d) := hcu.sup continuousOn_const
    exact integrable_cube ((h1.pow 2).mul (continuousOn_const.mul h1).rexp)
  have iQ : Integrable Q (cubeProb d) := by
    rw [hQ]
    have h1 : ContinuousOn (blockLen (fun i => secLog (F i))) (cube d) := by
      have h2 (i : Fin N) : ContinuousOn (secLog (F i)) (cube d) :=
        (moving_facts hu.one_lt (hF i)).2.2.2.1.mono hbox
      unfold blockLen
      exact (continuousOn_finsetSum _ fun i _ =>
        (continuous_sqNorm _).comp_continuousOn (h2 i)).sqrt
    exact integrable_cube (hcu.rexp.mul (((h1.sub continuousOn_const).sup continuousOn_const).pow 2))
  have hskew {x : Vec d} (hx : x ∈ cube d) (i : Fin N) : 0 ≤ skew (F i x) :=
    (hΦ.body _ ((hF i).body x (hbox hx))).2.2.2.1
  have hpt {x : Vec d} (hx : x ∈ cube d) :
      Real.exp (u x) * ∑ i, skew (F i x) ≤ C * (3 * S x + (W x + S x ^ 2)) + 4 * C * Q x ∧
      Real.exp (u x) * ∑ i, skew (F i x) ^ 2 ≤ C ^ 2 * (3 * S x ^ 2 + W x) + 4 * C ^ 2 * Q x := by
    obtain ⟨s1, s2⟩ := skew_point hΦ (x := x) fun i => (hF i).body x (hbox hx)
    have hE := (Real.exp_pos (u x)).le
    have hT0 : 0 ≤ ∑ i, oddLen Φ (F i x) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hTS : (∑ i, oddLen Φ (F i x) ^ 2) ≤ S x := by
      rw [hS]
      refine Finset.sum_le_sum fun i _ => ?_
      have h1 : oddLen Φ (F i x) ≤ 1 := (hΦ.body _ ((hF i).body x (hbox hx))).2.1
      nlinarith [oddLen_nonneg Φ (F i x)]
    have hTS2 : (∑ i, oddLen Φ (F i x) ^ 2) ≤ S x ^ 2 := by
      rw [hS]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => oddLen_nonneg _ _
    obtain ⟨w1, w2⟩ := weight_point (v := u x) (hSb hx).1 hT0 hTS hTS2
    have t1 := mul_le_mul_of_nonneg_left s1 hE
    have t2 := mul_le_mul_of_nonneg_left s2 hE
    have e1 : S x = ∑ i, oddLen Φ (F i x) := by rw [hS]
    have e2 : W x = max (u x) 0 ^ 2 * Real.exp (2 * max (u x) 0) := by rw [hWd]
    have e3 : Q x = Real.exp (u x) * max (blockLen (fun i => secLog (F i)) x - 1 / 2) 0 ^ 2 := by
      rw [hQ]
    rw [← e1] at t1
    rw [← e2] at w1 w2
    rw [e3]
    have v1 := mul_le_mul_of_nonneg_left w1 hC.le
    have v2 := mul_le_mul_of_nonneg_left w2 (sq_nonneg C)
    exact ⟨by linarith, by linarith⟩
  have j1 : Integrable (fun x => 3 * S x) (cubeProb d) := iS.const_mul 3
  have j2 : Integrable (fun x => 3 * S x ^ 2) (cubeProb d) := iS2.const_mul 3
  have j3 : Integrable (fun x => W x + S x ^ 2) (cubeProb d) := iW.add iS2
  have j4 : Integrable (fun x => 3 * S x + (W x + S x ^ 2)) (cubeProb d) := j1.add j3
  have j5 : Integrable (fun x => 3 * S x ^ 2 + W x) (cubeProb d) := j2.add iW
  have j6 : Integrable (fun x => C * (3 * S x + (W x + S x ^ 2))) (cubeProb d) := j4.const_mul C
  have j7 : Integrable (fun x => C ^ 2 * (3 * S x ^ 2 + W x)) (cubeProb d) := j5.const_mul _
  have j8 : Integrable (fun x => 4 * C * Q x) (cubeProb d) := iQ.const_mul _
  have j9 : Integrable (fun x => 4 * C ^ 2 * Q x) (cubeProb d) := iQ.const_mul _
  refine ⟨?_, ?_⟩
  · have h1 := integral_mono_of_nonneg ((ae_mem_cube d).mono fun x hx =>
      mul_nonneg (Real.exp_pos (u x)).le (Finset.sum_nonneg fun i _ => hskew hx i))
      (j6.add j8) ((ae_mem_cube d).mono fun x hx => (hpt hx).1)
    simp only [Pi.add_apply] at h1
    rw [integral_add j6 j8, integral_const_mul, integral_const_mul, integral_add j1 j3,
      integral_add iW iS2, integral_const_mul] at h1
    refine h1.trans ?_
    have a0 : 0 ≤ 16 * C₀ ^ 2 * C ^ 2 + 16 * C₀ ^ 2 * C ^ 2 * C₂ := by positivity
    have a1 := m2'.trans (mul_le_mul_of_nonneg_left hDε a0)
    have a2 := hWi.trans (mul_le_mul_of_nonneg_left hDε (by positivity : 0 ≤ 2 * C₃))
    have a3 := hQi.trans (mul_le_mul_of_nonneg_left hDε (by positivity : 0 ≤ 2 * C₄))
    have a4 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left m1'
      (by norm_num : (0 : ℝ) ≤ 3)) (add_le_add a2 a1)) hC.le
    have a5 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ 4 * C)
    linarith
  · have h1 := integral_mono_of_nonneg (Eventually.of_forall fun x =>
      mul_nonneg (Real.exp_pos (u x)).le (Finset.sum_nonneg fun i _ => sq_nonneg (skew (F i x))))
      (j7.add j9) ((ae_mem_cube d).mono fun x hx => (hpt hx).2)
    simp only [Pi.add_apply] at h1
    rw [integral_add j7 j9, integral_const_mul, integral_const_mul, integral_add j2 iW,
      integral_const_mul] at h1
    refine h1.trans ?_
    have a4 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left m2'
      (by norm_num : (0 : ℝ) ≤ 3)) hWi) (sq_nonneg C)
    have a5 := mul_le_mul_of_nonneg_left hQi (by positivity : 0 ≤ 4 * C ^ 2)
    linarith

end Bodies

/-- Equation (10.2): the skewness of moving planar bodies costs at most a
constant times `Δ`, and its square at most a constant times `ε Δ`. -/
theorem planar_excess : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ (d N : ℕ) (r ε : ℝ) (u : Vec d → ℝ) (F : Fin N → Vec d → Set (Vec 2)),
      (∀ i, MovingBody r (F i)) → EvenProfile u ε r →
      ConcaveOn ℝ (box d r) (fun x => u x - ∑ i, volLog (F i) x) → ε ≤ ε₀ →
        (∫ x, Real.exp (u x) * ∑ i, skew (F i x) ∂cubeProb d) ≤ C * deltaOf u ∧
        (∫ x, Real.exp (u x) * ∑ i, skew (F i x) ^ 2 ∂cubeProb d) ≤ C * ε * deltaOf u := by
  obtain ⟨p₀, C₀, -, -, hC₀, hker⟩ := exists_chordLaw
  obtain ⟨C, Φ, hC, h1, h2, h3⟩ := planar_odd
  have hΦ : OddData C Φ := ⟨hC, h1, h2, h3⟩
  obtain ⟨ε₂, C₂, hε₂, hC₂, hgam⟩ := gamma_moments p₀ C₀
  obtain ⟨ε₃, C₃, hε₃, hC₃, hexp⟩ := base_exp 2 (by norm_num) 2
  obtain ⟨ε₄, C₄, hε₄, hC₄, hfam⟩ := family_bound 2
  obtain ⟨ε₅, C₅, hε₅, hC₅, hfirst⟩ := base_first
  obtain ⟨K₁, hK₁⟩ : ∃ K, K = C * (6 * C₀ * C + 2 * C₃ + (16 * C₀ ^ 2 * C ^ 2 +
    16 * C₀ ^ 2 * C ^ 2 * C₂)) + 8 * C * C₄ := ⟨_, rfl⟩
  obtain ⟨K₂, hK₂⟩ : ∃ K, K = C ^ 2 * (3 * (16 * C₀ ^ 2 * C ^ 2 + 16 * C₀ ^ 2 * C ^ 2 * C₂) +
    2 * C₃) + 8 * C ^ 2 * C₄ := ⟨_, rfl⟩
  have hK₁0 : 0 < K₁ := by rw [hK₁]; positivity
  have hK₂0 : 0 < K₂ := by rw [hK₂]; positivity
  refine ⟨min (min ε₂ ε₃) (min (min ε₄ ε₅) 1), K₁ + K₂,
    lt_min (lt_min hε₂ hε₃) (lt_min (lt_min hε₄ hε₅) one_pos), by positivity,
    fun d N r ε u F hF hu hrest hε => ?_⟩
  have e2 : ε ≤ ε₂ := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e3 : ε ≤ ε₃ := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e4 : ε ≤ ε₄ := hε.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have e5 : ε ≤ ε₅ := hε.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have e6 : ε ≤ 1 := hε.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨π, hπ⟩ := hker d
  obtain ⟨g1, g2⟩ := hgam d u ε r π hu hπ e2
  obtain ⟨hD, hD2, -⟩ := hfirst d u ε r hu e5
  have hW := hexp d u ε r hu e3
  obtain ⟨A, L, -, -, -, -, hL⟩ := hfam d (Fin N) (fun _ => 2) r ε u F hF
    (fun i => Or.inr le_rfl) hu hrest e4
  have hG (i : Fin N) : MovingBody r (adjust (A i) (L i) (F i)) := (hF i).adjust _ _
  have hvol {x : Vec d} (hx : x ∈ box d r) (i : Fin N) :
      volLog (adjust (A i) (L i) (F i)) x =
        Real.log |LinearMap.det (A i).toLinearMap| + volLog (F i) x := by
    have hpos := ((moving_regular hu.one_lt (hF i)).2 x hx).2.1
    rw [volLog, volume_adjust, Real.log_mul (LogConcaveEntropy278.Affine.abs_det_ne_zero (A i))
      hpos.ne']
    rfl
  have hrest' : ConcaveOn ℝ (box d r)
      (fun x => u x - ∑ i, volLog (adjust (A i) (L i) (F i)) x) := by
    refine (hrest.add_const (-∑ i, Real.log |LinearMap.det (A i).toLinearMap|)).congr
      fun x hx => ?_
    simp only [Pi.add_apply, hvol hx, Finset.sum_add_distrib]
    ring
  have hskew (x : Vec d) (i : Fin N) : skew (adjust (A i) (L i) (F i) x) = skew (F i x) := by
    simpa only [adjust, sub_eq_add_neg] using skew_image (A i) (-L i x) (F i x)
  obtain ⟨r1, r2⟩ := excess_good hΦ hπ hC₀ hC₂ hC₃ hC₄ hu e6 hG hrest' g1 g2 hD hD2 hW hL
  simp only [hskew] at r1 r2
  rw [← hK₁] at r1
  rw [← hK₂] at r2
  have hε0 := hu.nonneg
  refine ⟨r1.trans ?_, r2.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) hD
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hε0) hD

end CubeMarginal
