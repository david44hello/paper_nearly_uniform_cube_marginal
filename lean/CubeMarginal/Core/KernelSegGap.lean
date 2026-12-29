-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.KernelDefs
public import CubeMarginal.Core.KernelLineDefs
public import CubeMarginal.Core.KernelSegLaw

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CubeMarginal

/- The moment calculation below works directly on [a,b]. The successive orthogonal
complements of the polynomial spaces give the spectral estimate, without choosing
a normalization for the orthogonal polynomials. -/

private lemma kernelSegGap_prob {a b : ℝ} (h : a < b) :
    IsProbabilityMeasure (segProb a b) := by
  haveI : IsProbabilityMeasure (segLaw a b) := (segLaw_symm h).1
  have hx : Measurable (Four.x (E := ℝ)) := measurable_fst
  rw [← (segLaw_symm h).2.1]
  exact (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).2 inferInstance

private lemma kernelSegGap_support (a b : ℝ) :
    ∀ᵐ x ∂segProb a b, x ∈ Icc a b := by
  unfold segProb
  exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _

private lemma kernelSegGap_interval {a b : ℝ} (h : a ≤ b) (f : ℝ → ℝ) :
    (∫ x, f x ∂segProb a b) = (b - a)⁻¹ * ∫ x in a..b, f x := by
  rw [segProb, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le h]

/-- The average of a monomial on a segment, including a degenerate segment. -/
private lemma kernelSegGap_segmentMoment (j : ℕ) (l r : ℝ) :
    (∫ w, (l + w * (r - l)) ^ j ∂segProb 0 1) =
      (∑ i ∈ Finset.range (j + 1), r ^ i * l ^ (j - i)) / ((j : ℝ) + 1) := by
  rw [kernelSegGap_interval (show (0 : ℝ) ≤ 1 by norm_num),
    sub_zero, inv_one, one_mul]
  by_cases hr : r = l
  · subst r
    have hs : (∑ i ∈ Finset.range (j + 1), l ^ i * l ^ (j - i)) =
        ((j : ℝ) + 1) * l ^ j := by
      simpa only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using
        geom_sum₂_self l (j + 1)
    rw [hs]
    simp only [sub_self, mul_zero, add_zero, intervalIntegral.integral_const,
      sub_zero, one_smul]
    have hj : (j : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · have hd : r - l ≠ 0 := sub_ne_zero.mpr hr
    have hg : (∑ i ∈ Finset.range (j + 1), r ^ i * l ^ (j - i)) * (r - l) =
        r ^ (j + 1) - l ^ (j + 1) := by
      simpa only [Nat.add_sub_cancel] using geom_sum₂_mul r l (j + 1)
    have hi := intervalIntegral.smul_integral_comp_add_mul
      (a := 0) (b := 1) (fun t : ℝ => t ^ j) (r - l) l
    rw [smul_eq_mul, mul_zero, add_zero, mul_one,
      show l + (r - l) = r by ring, integral_pow] at hi
    have he : (fun w : ℝ => (l + w * (r - l)) ^ j) =
        fun w : ℝ => (l + (r - l) * w) ^ j := by
      funext w
      rw [mul_comm w]
    rw [he]
    apply mul_left_cancel₀ hd
    rw [hi, ← hg]
    ring

private lemma kernelSegGap_halfMoment (j : ℕ) (c s t : ℝ) :
    (∫ z in s..t,
      (∑ i ∈ Finset.range (j + 1), z ^ i * c ^ (j - i)) / ((j : ℝ) + 1)) =
      (∑ i ∈ Finset.range (j + 1),
        (t ^ (i + 1) - s ^ (i + 1)) / ((i : ℝ) + 1) * c ^ (j - i)) /
          ((j : ℝ) + 1) := by
  have hi : ∀ i ∈ Finset.range (j + 1),
      IntervalIntegrable (fun z : ℝ => z ^ i * c ^ (j - i)) volume s t := by
    intro i _
    exact (show Continuous (fun z : ℝ => z ^ i * c ^ (j - i)) by
      fun_prop).intervalIntegrable _ _
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_finsetSum
      (f := fun (i : ℕ) (z : ℝ) => z ^ i * c ^ (j - i)) hi]
  simp_rw [intervalIntegral.integral_mul_const, integral_pow]

/-- Split the integral in the sum coordinate at `a + b`. -/
private lemma kernelSegGap_split {a b x : ℝ} (hx : x ∈ Icc a b)
    (A : ℝ → ℝ → ℝ)
    (hA : Continuous (fun p : ℝ × ℝ => A p.1 p.2))
    (hs : ∀ c t, A c t = A t c) :
    (∫ y in a..b, A (max a (x + y - b)) (min b (x + y - a))) =
      (∫ t in x..b, A a t) + ∫ t in a..x, A b t := by
  let F : ℝ → ℝ := fun s => A (max a (s - b)) (min b (s - a))
  have hF : Continuous F := by
    exact hA.comp (show Continuous
      (fun s : ℝ => (max a (s - b), min b (s - a))) by fun_prop)
  have hl : x + a ≤ a + b := by linarith [hx.2]
  have hr : a + b ≤ x + b := by linarith [hx.1]
  have h₁ : (∫ s in x + a..a + b, F s) = ∫ t in x..b, A a t := by
    calc
      _ = ∫ s in x + a..a + b, A a (s - a) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hl]
        intro s hmem
        dsimp only [F]
        rw [max_eq_left (show s - b ≤ a by linarith [hmem.2]),
          min_eq_right (show s - a ≤ b by linarith [hmem.2])]
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_right (A a) a,
          show x + a - a = x by ring, show a + b - a = b by ring]
  have h₂ : (∫ s in a + b..x + b, F s) = ∫ t in a..x, A b t := by
    calc
      _ = ∫ s in a + b..x + b, A b (s - b) := by
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hr]
        intro s hmem
        dsimp only [F]
        rw [max_eq_right (show a ≤ s - b by linarith [hmem.1]),
          min_eq_left (show b ≤ s - a by linarith [hmem.1]), hs]
      _ = _ := by
        rw [intervalIntegral.integral_comp_sub_right (A b) b,
          show a + b - b = a by ring, show x + b - b = x by ring]
  change (∫ y in a..b, F (x + y)) = _
  rw [intervalIntegral.integral_comp_add_left F x,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hF.intervalIntegrable (x + a) (a + b))
      (hF.intervalIntegrable (a + b) (x + b)), h₁, h₂]

set_option maxHeartbeats 800000 in
private lemma kernelSegGap_rawMoment {a b x : ℝ} (h : a < b)
    (hx : x ∈ Icc a b) (j : ℕ) :
    (∫ y, ∫ w,
      (max a (x + y - b) +
        w * (min b (x + y - a) - max a (x + y - b))) ^ j
        ∂segProb 0 1 ∂segProb a b) =
    (b - a)⁻¹ *
      ((∑ i ∈ Finset.range (j + 1),
        (b ^ (i + 1) - x ^ (i + 1)) / ((i : ℝ) + 1) * a ^ (j - i)) /
          ((j : ℝ) + 1) +
       (∑ i ∈ Finset.range (j + 1),
        (x ^ (i + 1) - a ^ (i + 1)) / ((i : ℝ) + 1) * b ^ (j - i)) /
          ((j : ℝ) + 1)) := by
  let A : ℝ → ℝ → ℝ := fun c t =>
    (∑ i ∈ Finset.range (j + 1), t ^ i * c ^ (j - i)) / ((j : ℝ) + 1)
  have hA : Continuous (fun p : ℝ × ℝ => A p.1 p.2) := by
    dsimp only [A]
    fun_prop
  have hs : ∀ c t, A c t = A t c := by
    intro c t
    have he : (∑ i ∈ Finset.range (j + 1), t ^ i * c ^ (j - i)) =
        ∑ i ∈ Finset.range (j + 1), c ^ i * t ^ (j - i) := by
      simpa only [Nat.add_sub_cancel] using geom_sum₂_comm t c (j + 1)
    dsimp only [A]
    rw [he]
  rw [kernelSegGap_interval h.le]
  simp_rw [kernelSegGap_segmentMoment]
  change (b - a)⁻¹ *
    (∫ y in a..b, A (max a (x + y - b)) (min b (x + y - a))) = _
  rw [kernelSegGap_split hx A hA hs]
  dsimp only [A]
  rw [kernelSegGap_halfMoment, kernelSegGap_halfMoment]

set_option maxHeartbeats 800000 in
/-- The terms of degree `n+2` cancel. The coefficient of degree `n+1`
is independent of the endpoints. -/
private lemma kernelSegGap_moment {a b : ℝ} (h : a < b) (n : ℕ) :
    ∃ C : ℝ, ∃ c : ℕ → ℝ, ∀ x ∈ Icc a b,
      (∫ y, ∫ w,
        (max a (x + y - b) +
          w * (min b (x + y - a) - max a (x + y - b))) ^ (n + 1)
          ∂segProb 0 1 ∂segProb a b) =
        1 / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) * x ^ (n + 1) +
          C + ∑ i ∈ Finset.range n, c i * x ^ (i + 1) := by
  let t : ℝ := (b - a)⁻¹ * (((n + 1 : ℕ) : ℝ) + 1)⁻¹
  let d : ℕ → ℝ := fun i =>
    t * (b ^ (i + 1) / ((i : ℝ) + 1) * a ^ (n + 1 - i) -
      a ^ (i + 1) / ((i : ℝ) + 1) * b ^ (n + 1 - i))
  let c : ℕ → ℝ := fun i =>
    t * ((b ^ (n + 1 - i) - a ^ (n + 1 - i)) / ((i : ℝ) + 1))
  have hc₁ : c (n + 1) = 0 := by
    simp [c]
  have hc₂ : c n =
      1 / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1)) := by
    have hab : b - a ≠ 0 := sub_ne_zero.mpr h.ne'
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    have hn' : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    dsimp only [c, t]
    rw [show n + 1 - n = 1 by omega, pow_one, pow_one, Nat.cast_succ]
    field_simp
    <;> ring
  refine ⟨∑ i ∈ Finset.range (n + 1 + 1), d i, c, ?_⟩
  intro x hx
  rw [kernelSegGap_rawMoment h hx]
  calc
    _ = t * ∑ i ∈ Finset.range (n + 1 + 1),
        ((b ^ (i + 1) - x ^ (i + 1)) / ((i : ℝ) + 1) * a ^ (n + 1 - i) +
         (x ^ (i + 1) - a ^ (i + 1)) / ((i : ℝ) + 1) * b ^ (n + 1 - i)) := by
      rw [Finset.sum_add_distrib]
      dsimp only [t]
      ring
    _ = ∑ i ∈ Finset.range (n + 1 + 1), (d i + c i * x ^ (i + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      dsimp only [d, c]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,
        Finset.sum_range_succ (fun i => c i * x ^ (i + 1)) (n + 1),
        Finset.sum_range_succ (fun i => c i * x ^ (i + 1)) n, hc₁, hc₂]
      ring

set_option backward.isDefEq.respectTransparency false in
/-- Fubini's theorem in the three source coordinates of the law. -/
private lemma kernelSegGap_fubini {a b : ℝ} (h : a < b)
    (F : Four ℝ → ℝ) (hF : Integrable F (segLaw a b)) :
    (∫ z, F z ∂segLaw a b) =
      ∫ x, ∫ y, ∫ w,
        (let l := max a (x + y - b)
         let r := min b (x + y - a)
         let u := l + w * (r - l)
         F (x, y, u, x + y - u))
        ∂segProb 0 1 ∂segProb a b ∂segProb a b := by
  haveI : IsProbabilityMeasure (segProb a b) := kernelSegGap_prob h
  haveI : IsProbabilityMeasure (segProb 0 1) :=
    kernelSegGap_prob (by norm_num)
  let T : ℝ × ℝ × ℝ → Four ℝ := fun t =>
    let s := t.1 + t.2.1
    let l := max a (s - b)
    let r := min b (s - a)
    let u := l + t.2.2 * (r - l)
    (t.1, t.2.1, u, s - u)
  have hm : MeasurePreserving T
      ((segProb a b).prod ((segProb a b).prod (segProb 0 1)))
      (segLaw a b) := by
    refine ⟨?_, rfl⟩
    exact (show Continuous T by
      dsimp only [T]
      fun_prop).measurable
  have hi := hm.integrable_comp_of_integrable hF
  have he : (∫ z, F z ∂segLaw a b) =
      ∫ t, (F ∘ T) t
        ∂(segProb a b).prod ((segProb a b).prod (segProb 0 1)) := by
    exact integral_map (φ := T) (f := F) hm.measurable.aemeasurable
      hF.aestronglyMeasurable
  rw [he, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with x hx
  exact integral_prod _ hx

private lemma kernelSegGap_pull {μ : Measure ℝ} {Q : Measure (Four ℝ)}
    {k : Four ℝ → ℝ} (hk : MeasurePreserving k Q μ)
    (g : Lp ℝ 2 μ) {f : ℝ → ℝ} (hg : ⇑g =ᵐ[μ] f) :
    ⇑(Lp.compMeasurePreservingₗᵢ ℝ k hk g) =ᵐ[Q] fun z => f (k z) := by
  exact (Lp.coeFn_compMeasurePreserving g hk).trans
    (hk.quasiMeasurePreserving.ae_eq_comp hg)

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pairing a function of the first coordinate with a monomial in another
coordinate amounts to pairing it with the corresponding conditional moment. -/
private lemma kernelSegGap_correlate {a b : ℝ} (h : a < b)
    (hx : MeasurePreserving Four.x (segLaw a b) (segProb a b))
    {k : Four ℝ → ℝ}
    (hk : MeasurePreserving k (segLaw a b) (segProb a b))
    (j : ℕ) (g q r : Lp ℝ 2 (segProb a b))
    (hq : ⇑q =ᵐ[segProb a b] fun x => x ^ j)
    (hr : ∀ᵐ x ∂segProb a b, r x =
      ∫ y, ∫ w,
        (let l := max a (x + y - b)
         let t := min b (x + y - a)
         let u := l + w * (t - l)
         k (x, y, u, x + y - u) ^ j)
        ∂segProb 0 1 ∂segProb a b) :
    inner ℝ (Lp.compMeasurePreservingₗᵢ ℝ Four.x hx g)
      (Lp.compMeasurePreservingₗᵢ ℝ k hk q) = inner ℝ g r := by
  let Xg : Lp ℝ 2 (segLaw a b) :=
    Lp.compMeasurePreservingₗᵢ ℝ Four.x hx g
  let Kq : Lp ℝ 2 (segLaw a b) :=
    Lp.compMeasurePreservingₗᵢ ℝ k hk q
  let F : Four ℝ → ℝ := fun z => g z.x * k z ^ j
  have hX : ⇑Xg =ᵐ[segLaw a b] fun z => g z.x :=
    Lp.coeFn_compMeasurePreserving g hx
  have hK : ⇑Kq =ᵐ[segLaw a b] fun z => k z ^ j :=
    kernelSegGap_pull hk q hq
  have he : (fun z => inner ℝ (Xg z) (Kq z)) =ᵐ[segLaw a b] F := by
    filter_upwards [hX, hK] with z hz ht
    simp only [F, Real.inner_apply, hz, ht]
  have hi : Integrable F (segLaw a b) :=
    (L2.integrable_inner (𝕜 := ℝ) Xg Kq).congr he
  change inner ℝ Xg Kq = inner ℝ g r
  rw [L2.inner_def, L2.inner_def, integral_congr_ae he,
    kernelSegGap_fubini h F hi]
  apply integral_congr_ae
  filter_upwards [hr] with x hx'
  rw [Real.inner_apply, hx']
  simp only [F, Four.x, integral_const_mul]

section

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- The algebraic consequence of the two symmetries of the law. -/
private lemma kernelSegGap_symmetry
    (X Y U V : H →ₗᵢ[ℝ] G) (S F : G →ₗᵢ[ℝ] G)
    (sx : ∀ g, S (X g) = Y g) (sy : ∀ g, S (Y g) = X g)
    (su : ∀ g, S (U g) = U g) (sv : ∀ g, S (V g) = V g)
    (fx : ∀ g, F (X g) = U g) (fy : ∀ g, F (Y g) = V g)
    (fu : ∀ g, F (U g) = X g) (fv : ∀ g, F (V g) = Y g)
    (g q : H) :
    inner ℝ (X g + Y g - U g - V g) (X q + Y q - U q - V q) =
      4 * (inner ℝ g q + inner ℝ (X g) (Y q) -
        2 * inner ℝ (X g) (U q)) := by
  let d := X q + Y q - U q - V q
  have hs : S d = d := by
    dsimp only [d]
    rw [map_sub, map_sub, map_add, sx, sy, su, sv, add_comm (Y q)]
  have hf : F d = -d := by
    dsimp only [d]
    rw [map_sub, map_sub, map_add, fx, fy, fu, fv]
    abel
  have hy : inner ℝ (Y g) d = inner ℝ (X g) d := by
    rw [← S.inner_map_map (X g) d, sx, hs]
  have hu : inner ℝ (U g) d = -inner ℝ (X g) d := by
    rw [← F.inner_map_map (X g) d, fx, hf, inner_neg_right, neg_neg]
  have hv : inner ℝ (V g) d = -inner ℝ (X g) d := by
    rw [← hy, ← F.inner_map_map (Y g) d, fy, hf, inner_neg_right, neg_neg]
  have hvq : inner ℝ (X g) (V q) = inner ℝ (X g) (U q) := by
    rw [← F.inner_map_map (X g) (V q), fx, fv,
      ← S.inner_map_map (U g) (Y q), su, sy,
      ← F.inner_map_map (U g) (X q), fu, fx]
  have hxd : inner ℝ (X g) d =
      inner ℝ g q + inner ℝ (X g) (Y q) - 2 * inner ℝ (X g) (U q) := by
    dsimp only [d]
    rw [inner_sub_right, inner_sub_right, inner_add_right,
      X.inner_map_map, hvq]
    ring
  change inner ℝ (X g + Y g - U g - V g) d = _
  rw [inner_sub_left, inner_sub_left, inner_add_left, hy, hu, hv, hxd]
  ring

end

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Realize the four-point difference as a continuous linear map on `L²`. -/
private lemma kernelSegGap_operator {a b : ℝ} (h : a < b)
    (e : Lp ℝ 2 (segProb a b))
    (he : ⇑e =ᵐ[segProb a b] fun _ => 1) :
    ∃ D : Lp ℝ 2 (segProb a b) →L[ℝ] Lp ℝ 2 (segLaw a b),
      (∀ (g : Lp ℝ 2 (segProb a b)) (f : ℝ → ℝ),
        ⇑g =ᵐ[segProb a b] f →
        ⇑(D g) =ᵐ[segLaw a b] fun z =>
          f z.x + f z.y - f z.u - f z.v) ∧
      ∀ (j : ℕ) (g q r : Lp ℝ 2 (segProb a b)),
        (⇑q =ᵐ[segProb a b] fun x => x ^ j) →
        (∀ᵐ x ∂segProb a b, r x =
          ∫ y, ∫ w,
            (max a (x + y - b) +
              w * (min b (x + y - a) - max a (x + y - b))) ^ j
              ∂segProb 0 1 ∂segProb a b) →
        inner ℝ (D g) (D q) =
          4 * (inner ℝ g q +
            (∫ y, y ^ j ∂segProb a b) * inner ℝ g e -
            2 * inner ℝ g r) := by
  haveI : IsProbabilityMeasure (segProb 0 1) :=
    kernelSegGap_prob (by norm_num)
  obtain ⟨_, hx', hs', hf', _⟩ := segLaw_symm h
  have hx : MeasurePreserving Four.x (segLaw a b) (segProb a b) :=
    ⟨measurable_fst, hx'⟩
  have hs : MeasurePreserving Four.swap (segLaw a b) (segLaw a b) := by
    refine ⟨?_, hs'⟩
    unfold Four.swap
    fun_prop
  have hf : MeasurePreserving Four.flip (segLaw a b) (segLaw a b) := by
    refine ⟨?_, hf'⟩
    unfold Four.flip
    fun_prop
  have hy : MeasurePreserving Four.y (segLaw a b) (segProb a b) :=
    hx.comp hs
  have hu : MeasurePreserving Four.u (segLaw a b) (segProb a b) :=
    hx.comp hf
  have hv : MeasurePreserving Four.v (segLaw a b) (segProb a b) :=
    hy.comp hf
  let X : Lp ℝ 2 (segProb a b) →ₗᵢ[ℝ] Lp ℝ 2 (segLaw a b) :=
    Lp.compMeasurePreservingₗᵢ ℝ Four.x hx
  let Y : Lp ℝ 2 (segProb a b) →ₗᵢ[ℝ] Lp ℝ 2 (segLaw a b) :=
    Lp.compMeasurePreservingₗᵢ ℝ Four.y hy
  let U : Lp ℝ 2 (segProb a b) →ₗᵢ[ℝ] Lp ℝ 2 (segLaw a b) :=
    Lp.compMeasurePreservingₗᵢ ℝ Four.u hu
  let V : Lp ℝ 2 (segProb a b) →ₗᵢ[ℝ] Lp ℝ 2 (segLaw a b) :=
    Lp.compMeasurePreservingₗᵢ ℝ Four.v hv
  let S : Lp ℝ 2 (segLaw a b) →ₗᵢ[ℝ] Lp ℝ 2 (segLaw a b) :=
    Lp.compMeasurePreservingₗᵢ ℝ Four.swap hs
  let F : Lp ℝ 2 (segLaw a b) →ₗᵢ[ℝ] Lp ℝ 2 (segLaw a b) :=
    Lp.compMeasurePreservingₗᵢ ℝ Four.flip hf
  let D : Lp ℝ 2 (segProb a b) →L[ℝ] Lp ℝ 2 (segLaw a b) :=
    X.toContinuousLinearMap + Y.toContinuousLinearMap -
      U.toContinuousLinearMap - V.toContinuousLinearMap
  have hsym (g q : Lp ℝ 2 (segProb a b)) :
      inner ℝ (D g) (D q) =
        4 * (inner ℝ g q + inner ℝ (X g) (Y q) -
          2 * inner ℝ (X g) (U q)) := by
    exact kernelSegGap_symmetry X Y U V S F
      (fun v => (Lp.compMeasurePreserving_comp_apply v hx hs).symm)
      (fun v => (Lp.compMeasurePreserving_comp_apply v hy hs).symm)
      (fun v => (Lp.compMeasurePreserving_comp_apply v hu hs).symm)
      (fun v => (Lp.compMeasurePreserving_comp_apply v hv hs).symm)
      (fun v => (Lp.compMeasurePreserving_comp_apply v hx hf).symm)
      (fun v => (Lp.compMeasurePreserving_comp_apply v hy hf).symm)
      (fun v => (Lp.compMeasurePreserving_comp_apply v hu hf).symm)
      (fun v => (Lp.compMeasurePreserving_comp_apply v hv hf).symm) g q
  refine ⟨D, ?_, ?_⟩
  · intro g f hg
    have hX : ⇑(X g) =ᵐ[segLaw a b] fun z => f z.x :=
      kernelSegGap_pull hx g hg
    have hY : ⇑(Y g) =ᵐ[segLaw a b] fun z => f z.y :=
      kernelSegGap_pull hy g hg
    have hU : ⇑(U g) =ᵐ[segLaw a b] fun z => f z.u :=
      kernelSegGap_pull hu g hg
    have hV : ⇑(V g) =ᵐ[segLaw a b] fun z => f z.v :=
      kernelSegGap_pull hv g hg
    change ⇑(X g + Y g - U g - V g) =ᵐ[segLaw a b] _
    filter_upwards [Lp.coeFn_sub (X g + Y g - U g) (V g),
      Lp.coeFn_sub (X g + Y g) (U g), Lp.coeFn_add (X g) (Y g),
      hX, hY, hU, hV] with z h₁ h₂ h₃ h₄ h₅ h₆ h₇
    simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, Pi.sub_apply, Pi.add_apply]
  · intro j g q r hq hr
    let k : ℝ := ∫ y, y ^ j ∂segProb a b
    have hY : inner ℝ (X g) (Y q) = inner ℝ g (k • e) := by
      refine kernelSegGap_correlate h hx hy j g q (k • e) hq ?_
      filter_upwards [Lp.coeFn_smul k e, he] with x h₁ h₂
      change (k • e) x =
        ∫ y, ∫ _w : ℝ, y ^ j ∂segProb 0 1 ∂segProb a b
      rw [h₁, Pi.smul_apply, h₂, smul_eq_mul, mul_one]
      simp [k]
    have hU : inner ℝ (X g) (U q) = inner ℝ g r :=
      kernelSegGap_correlate h hx hu j g q r hq hr
    rw [hsym, hY, hU, real_inner_smul_right]

private lemma kernelSegGap_powers {a b : ℝ} (h : a < b) :
    ∃ p : ℕ → Lp ℝ 2 (segProb a b),
      ∀ j, ⇑(p j) =ᵐ[segProb a b] fun x => x ^ j := by
  haveI : IsProbabilityMeasure (segProb a b) := kernelSegGap_prob h
  have hm (j : ℕ) : MemLp (fun x : ℝ => x ^ j) 2 (segProb a b) := by
    have hc : Continuous (fun x : ℝ => x ^ j) := by fun_prop
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
      hc.continuousOn
    refine MemLp.of_bound hc.aestronglyMeasurable C ?_
    filter_upwards [kernelSegGap_support a b] with x hx
    exact hC x hx
  exact ⟨fun j => (hm j).toLp _, fun j => (hm j).coeFn_toLp⟩

private lemma kernelSegGap_sum_ae {μ : Measure ℝ}
    (p : ℕ → Lp ℝ 2 μ)
    (hp : ∀ j, ⇑(p j) =ᵐ[μ] fun x => x ^ j)
    (e : ℕ → ℕ) (c : ℕ → ℝ) (n : ℕ) :
    ⇑(∑ i ∈ Finset.range n, c i • p (e i)) =ᵐ[μ]
      fun x => ∑ i ∈ Finset.range n, c i * x ^ (e i) := by
  have hall : ∀ᵐ x ∂μ, ∀ i : ℕ, (c i • p (e i)) x = c i * x ^ (e i) := by
    refine ae_all_iff.mpr ?_
    intro i
    filter_upwards [Lp.coeFn_smul (c i) (p (e i)), hp (e i)] with x h₁ h₂
    rw [h₁, Pi.smul_apply, h₂, smul_eq_mul]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.range n)
    (fun i => c i • p (e i)), hall] with x hx he
  rw [hx]
  exact Finset.sum_congr rfl fun i _ => he i

set_option maxHeartbeats 800000 in
/-- For a test function orthogonal to lower powers, only the leading
coefficient of the conditional moment contributes. -/
private lemma kernelSegGap_test {a b : ℝ} (h : a < b)
    (p : ℕ → Lp ℝ 2 (segProb a b))
    (hp : ∀ j, ⇑(p j) =ᵐ[segProb a b] fun x => x ^ j)
    (g : Lp ℝ 2 (segProb a b)) (j : ℕ)
    (hg₀ : inner ℝ g (p 0) = 0)
    (hg : ∀ i < j, inner ℝ g (p i) = 0) :
    ∃ r : Lp ℝ 2 (segProb a b),
      (∀ᵐ x ∂segProb a b, r x =
        ∫ y, ∫ w,
          (max a (x + y - b) +
            w * (min b (x + y - a) - max a (x + y - b))) ^ j
            ∂segProb 0 1 ∂segProb a b) ∧
      inner ℝ g r =
        1 / ((j : ℝ) * ((j : ℝ) + 1)) * inner ℝ g (p j) := by
  cases j with
  | zero =>
    haveI : IsProbabilityMeasure (segProb a b) := kernelSegGap_prob h
    haveI : IsProbabilityMeasure (segProb 0 1) :=
      kernelSegGap_prob (by norm_num)
    refine ⟨p 0, ?_, ?_⟩
    · filter_upwards [hp 0] with x hx
      simp [hx]
    · rw [hg₀, mul_zero]
  | succ n =>
    obtain ⟨C, c, hc⟩ := kernelSegGap_moment h n
    let t : ℝ := 1 / (((n + 1 : ℕ) : ℝ) * (((n + 1 : ℕ) : ℝ) + 1))
    let v : Lp ℝ 2 (segProb a b) :=
      ∑ i ∈ Finset.range n, c i • p (i + 1)
    have hv : ⇑v =ᵐ[segProb a b] fun x =>
        ∑ i ∈ Finset.range n, c i * x ^ (i + 1) :=
      kernelSegGap_sum_ae p hp (fun i => i + 1) c n
    refine ⟨t • p (n + 1) + C • p 0 + v, ?_, ?_⟩
    · filter_upwards [kernelSegGap_support a b,
        Lp.coeFn_add (t • p (n + 1) + C • p 0) v,
        Lp.coeFn_add (t • p (n + 1)) (C • p 0),
        Lp.coeFn_smul t (p (n + 1)), Lp.coeFn_smul C (p 0),
        hp (n + 1), hp 0, hv] with x hx h₁ h₂ h₃ h₄ h₅ h₆ h₇
      rw [hc x hx]
      simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, pow_zero, mul_one, t]
    · have hgv : inner ℝ g v = 0 := by
        dsimp only [v]
        rw [inner_sum]
        refine Finset.sum_eq_zero ?_
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [real_inner_smul_right, hg (i + 1) (by omega), mul_zero]
      rw [inner_add_right, inner_add_right, real_inner_smul_right,
        real_inner_smul_right, hg₀, hgv, mul_zero, add_zero, add_zero]

set_option maxHeartbeats 800000 in
/-- The difference operator has the desired diagonal entries when the
polynomial filtration is tested against its orthogonal complements. -/
private lemma kernelSegGap_triangular {a b : ℝ} (h : a < b)
    (p : ℕ → Lp ℝ 2 (segProb a b))
    (hp : ∀ j, ⇑(p j) =ᵐ[segProb a b] fun x => x ^ j) :
    ∃ D : Lp ℝ 2 (segProb a b) →L[ℝ] Lp ℝ 2 (segLaw a b),
      (∀ (g : Lp ℝ 2 (segProb a b)) (f : ℝ → ℝ),
        ⇑g =ᵐ[segProb a b] f →
        ⇑(D g) =ᵐ[segLaw a b] fun z =>
          f z.x + f z.y - f z.u - f z.v) ∧
      ∀ m : ℕ, 2 ≤ m → ∃ c : ℝ, 8 / 3 ≤ c ∧
        ∀ g : Lp ℝ 2 (segProb a b),
          (∀ i < m, inner ℝ g (p i) = 0) →
          ∀ j ≤ m, inner ℝ (D g) (D (p j)) = c * inner ℝ g (p j) := by
  have he : ⇑(p 0) =ᵐ[segProb a b] fun _ => 1 := by
    simpa only [pow_zero] using hp 0
  obtain ⟨D, hD, hform⟩ := kernelSegGap_operator h (p 0) he
  refine ⟨D, hD, ?_⟩
  intro m hm
  let l : ℕ → ℝ := fun j => 1 / ((j : ℝ) * ((j : ℝ) + 1))
  refine ⟨4 * (1 - 2 * l m), ?_, ?_⟩
  · have hm' : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hb : (6 : ℝ) ≤ (m : ℝ) * ((m : ℝ) + 1) := by
      nlinarith
    have hl : l m ≤ (1 : ℝ) / 6 :=
      one_div_le_one_div_of_le (by norm_num) hb
    linarith
  · intro g hg j hj
    have hg₀ := hg 0 (by omega)
    obtain ⟨r, hr, her⟩ :=
      kernelSegGap_test h p hp g j hg₀ (fun i hi => hg i (by omega))
    rw [hform j g (p j) r (hp j) hr, hg₀, her]
    rcases eq_or_lt_of_le hj with hj' | hj'
    · subst j
      dsimp only [l]
      ring
    · rw [hg j hj']
      ring

section

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

private lemma kernelSegGap_span (D : H →L[ℝ] G) (p : ℕ → H)
    (m : ℕ) (r : H) (c : ℝ)
    (he : ∀ i ≤ m, inner ℝ (D r) (D (p i)) = c * inner ℝ r (p i))
    (w : H) (hw : w ∈ Submodule.span ℝ (p '' Iio (m + 1))) :
    inner ℝ (D r) (D w) = c * inner ℝ r w := by
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, hi, rfl⟩ := hx
    exact he i (Nat.le_of_lt_succ hi)
  | zero =>
    simp
  | add x y _ _ hx hy =>
    rw [map_add, inner_add_right, inner_add_right, hx, hy, mul_add]
  | smul a x _ hx =>
    rw [map_smul, real_inner_smul_right, real_inner_smul_right, hx]
    ring

private lemma kernelSegGap_pythagoras (x y : H) (h : inner ℝ x y = 0) :
    ‖x + y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, h, mul_zero, add_zero]

set_option maxHeartbeats 800000 in
/-- Inductively split off the highest polynomial degree by orthogonal
projection. The images of the two pieces are orthogonal as well. -/
private lemma kernelSegGap_finite (D : H →L[ℝ] G) (p : ℕ → H)
    (ht : ∀ m : ℕ, 2 ≤ m → ∃ c : ℝ, 8 / 3 ≤ c ∧
      ∀ g : H, (∀ i < m, inner ℝ g (p i) = 0) →
        ∀ j ≤ m, inner ℝ (D g) (D (p j)) = c * inner ℝ g (p j))
    (n : ℕ) (g : H) (hg : g ∈ Submodule.span ℝ (p '' Iio (n + 2))) :
    ∃ w ∈ Submodule.span ℝ (p '' Iio 2),
      8 / 3 * ‖g - w‖ ^ 2 ≤ ‖D g‖ ^ 2 := by
  induction n generalizing g with
  | zero =>
    refine ⟨g, hg, ?_⟩
    simpa using sq_nonneg ‖D g‖
  | succ n ih =>
    let m := n + 2
    let V : Submodule ℝ H := Submodule.span ℝ (p '' Iio m)
    let W : Submodule ℝ H := Submodule.span ℝ (p '' Iio (m + 1))
    haveI : FiniteDimensional ℝ V :=
      FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio m).image p)
    haveI : CompleteSpace V := FiniteDimensional.complete ℝ V
    have hm : 2 ≤ m := by dsimp only [m]; omega
    have hVW : V ≤ W :=
      Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (Nat.le_succ m)))
    have hAV : Submodule.span ℝ (p '' Iio 2) ≤ V :=
      Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hm))
    have hgW : g ∈ W := hg
    let v : H := V.starProjection g
    let r : H := g - v
    have hv : v ∈ V := V.starProjection_apply_mem g
    have hr : r ∈ W := W.sub_mem hgW (hVW hv)
    have ho (z : H) (hz : z ∈ V) : inner ℝ r z = 0 :=
      Submodule.starProjection_inner_eq_zero g z hz
    have hp : ∀ i < m, inner ℝ r (p i) = 0 := by
      intro i hi
      exact ho (p i) (Submodule.subset_span ⟨i, hi, rfl⟩)
    obtain ⟨c, hc, he⟩ := ht m hm
    have hall := kernelSegGap_span D p m r c (he r hp)
    have hrr : ‖D r‖ ^ 2 = c * ‖r‖ ^ 2 := by
      have hh := hall r hr
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hh
      exact hh
    have hrv : inner ℝ (D r) (D v) = 0 := by
      rw [hall v (hVW hv), ho v hv, mul_zero]
    obtain ⟨w, hw, hi⟩ := ih v hv
    refine ⟨w, hw, ?_⟩
    have hp₁ : ‖g - w‖ ^ 2 = ‖r‖ ^ 2 + ‖v - w‖ ^ 2 := by
      have hz := ho (v - w) (V.sub_mem hv (hAV hw))
      have heq : r + (v - w) = g - w := by
        dsimp only [r]
        abel
      rw [← heq, kernelSegGap_pythagoras r (v - w) hz]
    have hp₂ : ‖D g‖ ^ 2 = ‖D r‖ ^ 2 + ‖D v‖ ^ 2 := by
      have heq : D r + D v = D g := by
        rw [← map_add]
        congr 1
        exact sub_add_cancel g v
      rw [← heq, kernelSegGap_pythagoras (D r) (D v) hrv]
    rw [hp₁, hp₂, hrr]
    have hb := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖r‖)
    linarith only [hi, hb]

/-- Squared distance is minimized by the orthogonal projection. -/
private lemma kernelSegGap_minimal (A : Submodule ℝ H)
    [A.HasOrthogonalProjection] (g w : H) (hw : w ∈ A) :
    ‖g - A.starProjection g‖ ^ 2 ≤ ‖g - w‖ ^ 2 := by
  have hw' : A.starProjection g - w ∈ A :=
    A.sub_mem (A.starProjection_apply_mem g) hw
  have ho : inner ℝ (g - A.starProjection g) (A.starProjection g - w) = 0 :=
    Submodule.starProjection_inner_eq_zero g _ hw'
  have he := kernelSegGap_pythagoras _ _ ho
  rw [sub_add_sub_cancel] at he
  rw [he]
  exact le_add_of_nonneg_right (sq_nonneg _)

set_option maxHeartbeats 800000 in
/-- A dense polynomial filtration suffices, since the projection and the
difference operator are both continuous. -/
private lemma kernelSegGap_complete (D : H →L[ℝ] G) (p : ℕ → H)
    (ht : ∀ m : ℕ, 2 ≤ m → ∃ c : ℝ, 8 / 3 ≤ c ∧
      ∀ g : H, (∀ i < m, inner ℝ g (p i) = 0) →
        ∀ j ≤ m, inner ℝ (D g) (D (p j)) = c * inner ℝ g (p j))
    (hd : Dense {g : H | ∃ n : ℕ, g ∈ Submodule.span ℝ (p '' Iio (n + 2))})
    (g : H) :
    ∃ c₀ c₁ : ℝ,
      8 / 3 * ‖g - (c₀ • p 0 + c₁ • p 1)‖ ^ 2 ≤ ‖D g‖ ^ 2 := by
  let A : Submodule ℝ H := Submodule.span ℝ (p '' Iio 2)
  haveI : FiniteDimensional ℝ A :=
    FiniteDimensional.span_of_finite ℝ ((Set.finite_Iio 2).image p)
  haveI : CompleteSpace A := FiniteDimensional.complete ℝ A
  have hall : 8 / 3 * ‖g - A.starProjection g‖ ^ 2 ≤ ‖D g‖ ^ 2 := by
    refine hd.induction
      (P := fun x => 8 / 3 * ‖x - A.starProjection x‖ ^ 2 ≤ ‖D x‖ ^ 2)
      ?_ ?_ g
    · intro x hx
      obtain ⟨n, hn⟩ := hx
      obtain ⟨w, hw, hb⟩ := kernelSegGap_finite D p ht n x hn
      exact le_trans
        (mul_le_mul_of_nonneg_left (kernelSegGap_minimal A x w hw) (by norm_num))
        hb
    · exact isClosed_le (by fun_prop) (by fun_prop)
  have hA : A = Submodule.span ℝ ({p 0, p 1} : Set H) := by
    have h₂ : Iio (2 : ℕ) = ({0, 1} : Set ℕ) := by
      ext i
      simp only [Set.mem_Iio, Set.mem_insert_iff, Set.mem_singleton_iff]
      omega
    dsimp only [A]
    rw [h₂, Set.image_pair]
  have hmem : A.starProjection g ∈ Submodule.span ℝ ({p 0, p 1} : Set H) := by
    exact hA ▸ A.starProjection_apply_mem g
  obtain ⟨c₀, c₁, hc⟩ := Submodule.mem_span_pair.mp hmem
  refine ⟨c₀, c₁, ?_⟩
  rw [hc]
  exact hall

end

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Weierstrass approximation followed by the density of bounded continuous
functions in `L²` for a finite Borel measure. -/
private lemma kernelSegGap_dense {a b : ℝ} (h : a < b)
    (p : ℕ → Lp ℝ 2 (segProb a b))
    (hp : ∀ j, ⇑(p j) =ᵐ[segProb a b] fun x => x ^ j) :
    Dense {g : Lp ℝ 2 (segProb a b) |
      ∃ n : ℕ, g ∈ Submodule.span ℝ (p '' Iio (n + 2))} := by
  haveI : IsProbabilityMeasure (segProb a b) := kernelSegGap_prob h
  let W : Set (Lp ℝ 2 (segProb a b)) :=
    {g | ∃ n : ℕ, g ∈ Submodule.span ℝ (p '' Iio (n + 2))}
  have hd := BoundedContinuousFunction.toLp_denseRange
    (E := ℝ) (μ := segProb a b) (𝕜 := ℝ) (p := 2) (by norm_num)
  intro g
  change g ∈ closure W
  refine hd.induction_on (p := fun v => v ∈ closure W) g isClosed_closure ?_
  intro f
  let v : Lp ℝ 2 (segProb a b) :=
    BoundedContinuousFunction.toLp 2 (segProb a b) ℝ f
  have hv : ⇑v =ᵐ[segProb a b] ⇑f :=
    BoundedContinuousFunction.coeFn_toLp 2 (segProb a b) ℝ f
  change v ∈ closure W
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hε' : 0 < ε / 2 := half_pos hε
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn a b
    (f : ℝ → ℝ) f.continuous.continuousOn (ε / 2) hε'
  let w : Lp ℝ 2 (segProb a b) :=
    ∑ i ∈ Finset.range (q.natDegree + 1), q.coeff i • p i
  have hw : w ∈ W := by
    refine ⟨q.natDegree, ?_⟩
    dsimp only [w]
    apply Submodule.sum_mem
    intro i hi
    apply Submodule.smul_mem
    apply Submodule.subset_span
    refine ⟨i, ?_, rfl⟩
    have hi' := Finset.mem_range.mp hi
    change i < q.natDegree + 2
    omega
  have hw' : ⇑w =ᵐ[segProb a b] fun x => q.eval x := by
    have ht := kernelSegGap_sum_ae p hp (fun i => i) q.coeff (q.natDegree + 1)
    filter_upwards [ht] with x hx
    rw [Polynomial.eval_eq_sum_range]
    exact hx
  have hb : ∀ᵐ x ∂segProb a b, ‖(w - v) x‖ ≤ ε / 2 := by
    filter_upwards [kernelSegGap_support a b, Lp.coeFn_sub w v, hw', hv]
      with x hx h₁ h₂ h₃
    rw [h₁, Pi.sub_apply, h₂, h₃, Real.norm_eq_abs]
    exact (hq x hx).le
  have hn : ‖w - v‖ ≤ ε / 2 := by
    have hh := Lp.norm_le_of_ae_bound (f := w - v) hε'.le hb
    simpa [measureUnivNNReal] using hh
  refine ⟨w, hw, ?_⟩
  rw [dist_comm, dist_eq_norm]
  exact hn.trans_lt (half_lt_self hε)

private lemma kernelSegGap_norm_sq {α : Type*} [MeasurableSpace α]
    {μ : Measure α} (g : Lp ℝ 2 μ) {f : α → ℝ}
    (he : ⇑g =ᵐ[μ] f) :
    ‖g‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [Real.inner_apply, hx, pow_two]

private lemma kernelSegGap_residual {μ : Measure ℝ}
    (g e l : Lp ℝ 2 μ) (f : ℝ → ℝ)
    (hg : ⇑g =ᵐ[μ] f)
    (he : ⇑e =ᵐ[μ] fun x => x ^ 0)
    (hl : ⇑l =ᵐ[μ] fun x => x ^ 1)
    (c₀ c₁ : ℝ) :
    ‖g - (c₀ • e + c₁ • l)‖ ^ 2 =
      ∫ x, (f x - c₀ - c₁ * x) ^ 2 ∂μ := by
  apply kernelSegGap_norm_sq
  filter_upwards [Lp.coeFn_sub g (c₀ • e + c₁ • l),
    Lp.coeFn_add (c₀ • e) (c₁ • l), Lp.coeFn_smul c₀ e,
    Lp.coeFn_smul c₁ l, hg, he, hl] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇
  simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, Pi.sub_apply, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, pow_zero, pow_one, mul_one]
  ring

/-- The scalar interval estimate: the quadratic form is at least `8/3` times the mean squared
distance to affine functions. The resampling operator has the orthogonal polynomials as
eigenfunctions, with eigenvalue `1/(j(j+1))` in degree `j ≥ 1`. -/
theorem segLaw_gap {a b : ℝ} (h : a < b) {f : ℝ → ℝ} (hf : GoodFun f) :
    ∃ c₀ c₁ : ℝ, 8 / 3 * ∫ x, (f x - c₀ - c₁ * x) ^ 2 ∂segProb a b ≤
      ∫ z, (f z.x + f z.y - f z.u - f z.v) ^ 2 ∂segLaw a b := by
  haveI : IsProbabilityMeasure (segProb a b) := kernelSegGap_prob h
  obtain ⟨p, hp⟩ := kernelSegGap_powers h
  obtain ⟨D, hD, ht⟩ := kernelSegGap_triangular h p hp
  have hd := kernelSegGap_dense h p hp
  obtain ⟨hfm, B, hB⟩ := hf
  have hf₂ : MemLp f 2 (segProb a b) := by
    refine MemLp.of_bound hfm.aestronglyMeasurable B ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact hB x
  let g := hf₂.toLp f
  have hg : ⇑g =ᵐ[segProb a b] f := hf₂.coeFn_toLp
  obtain ⟨c₀, c₁, hc⟩ := kernelSegGap_complete D p ht hd g
  refine ⟨c₀, c₁, ?_⟩
  rw [← kernelSegGap_residual g (p 0) (p 1) f hg (hp 0) (hp 1) c₀ c₁,
    ← kernelSegGap_norm_sq (D g) (hD g f hg)]
  exact hc

end CubeMarginal
