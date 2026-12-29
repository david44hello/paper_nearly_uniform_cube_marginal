-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.SignedVector
public import CubeMarginal.Core.SmoothFace
public import CubeMarginal.Core.BaseFirst
public import CubeMarginal.Core.BaseTail
public import CubeMarginal.Core.BaseGap
public import CubeMarginal.Core.HessTools

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

variable {d : ℕ} {ι : Type} [Fintype ι] {s q : ι → ℕ} {c ε : ℝ} {u : Vec d → ℝ}
  {l : ι → Vec d → ℝ} {T : (i : ι) → Vec d → Vec (s i)} {G : (i : ι) → Vec d → Vec (q i)}

private theorem blockTail_hess (h : SmoothBlocks c ε u l T G) :
    ∀ x ∈ cube d, ∀ v, hess u x v v ≤ 0 := fun x hx v =>
  (h.rest x hx v).trans (Finset.sum_nonpos fun i _ => h.concave i x hx v)

private theorem blockTail_eps (h : SmoothBlocks c ε u l T G) : 0 ≤ ε := by
  have h1 := integral_mono_ae (μ := cubeProb d) (integrable_const (-ε))
    (integrable_cube h.smooth_u.continuous.continuousOn)
    ((ae_mem_cube d).mono fun x hx => h.lower x hx)
  rw [h.mean_u, integral_const, probReal_univ] at h1
  simpa using h1

/-- The number `Δ` splits over the blocks and a nonnegative rest. -/
private theorem blockTail_delta (h : SmoothBlocks c ε u l T G) :
    (∀ i, 0 ≤ deltaOf (l i)) ∧ ∑ i, deltaOf (l i) ≤ deltaOf u := by
  obtain ⟨C, -, hC⟩ := smooth_even_first
  refine ⟨fun i => (hC d (l i) (h.smooth_l i) (h.concave i) (h.even_l i) (h.mean_l i)).1, ?_⟩
  let f : Vec d → ℝ := fun x => u x - ∑ i, l i x
  have hsum : ContDiff ℝ 2 fun x => ∑ i, l i x := ContDiff.sum fun i _ => h.smooth_l i
  have hf : ContDiff ℝ 2 f := h.smooth_u.sub hsum
  have hhess (x v : Vec d) : hess f x v v = hess u x v v - ∑ i, hess (l i) x v v := by
    have h1 := hasDerivAt_line2 hf x v 0
    have h2 (t : ℝ) : fderiv ℝ f (x + t • v) v =
        fderiv ℝ u (x + t • v) v - ∑ i, fderiv ℝ (l i) (x + t • v) v := by
      have a1 := hasDerivAt_line hf x v t
      have a2 := (hasDerivAt_line h.smooth_u x v t).fun_sub
        (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hasDerivAt_line (h.smooth_l i) x v t)
      exact a1.unique a2
    have h3 := (hasDerivAt_line2 h.smooth_u x v 0).fun_sub
      (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hasDerivAt_line2 (h.smooth_l i) x v 0)
    simp_rw [h2] at h1
    simpa using h1.unique h3
  have i1 (i : ι) := integrable_cube (h.smooth_l i).continuous.continuousOn
  have i2 := integrable_cube h.smooth_u.continuous.continuousOn
  have hsc : Continuous (score : Vec d → ℝ) := by unfold score sqNorm; fun_prop
  have h0 := (hC d f hf (fun x hx v => by rw [hhess]; linarith [h.rest x hx v])
    (fun x hx => by
      simp only [f]; rw [h.even_u x hx, Finset.sum_congr rfl fun i _ => h.even_l i x hx])
    (by
      simp only [f]
      rw [integral_sub i2 (integrable_finsetSum _ fun i _ => i1 i),
        integral_finsetSum _ fun i _ => i1 i, h.mean_u, Finset.sum_eq_zero fun i _ => h.mean_l i,
        sub_zero])).1
  have e : deltaOf f = deltaOf u - ∑ i, deltaOf (l i) := by
    have j1 (i : ι) : Integrable (fun x => score x * l i x) (cubeProb d) :=
      integrable_cube (hsc.mul (h.smooth_l i).continuous).continuousOn
    have j2 : Integrable (fun x => score x * u x) (cubeProb d) :=
      integrable_cube (hsc.mul h.smooth_u.continuous).continuousOn
    unfold deltaOf
    have e1 : (fun x => score x * f x) = fun x => score x * u x - ∑ i, score x * l i x := by
      ext x; simp only [f, mul_sub, Finset.mul_sum]
    rw [e1, integral_sub j2 (integrable_finsetSum _ fun i _ => j1 i),
      integral_finsetSum _ fun i _ => j1 i, Finset.sum_neg_distrib]
    ring
  linarith

/-- The function `2cu + ∑ √(1+|T i|²)` is concave. -/
private theorem blockTail_concave (h : SmoothBlocks c ε u l T G) (hc : 0 ≤ c) :
    ConcaveOn ℝ (cube d) fun x => 2 * c * u x + ∑ i, Real.sqrt (1 + sqNorm (T i x)) := by
  refine concaveOn_cube_of_line fun a ha b hb => ?_
  have hT (i : ι) (j : Fin (s i)) : ContDiff ℝ 2 fun y => T i y j := contDiff_pi.mp (h.smooth_T i) j
  choose p q hp hq hb2 using fun i => sqrt_second
    (y := fun t => T i (a + t • (b - a)))
    (y1 := fun t j => fderiv ℝ (fun y => T i y j) (a + t • (b - a)) (b - a))
    (y2 := fun t j => hess (fun y => T i y j) (a + t • (b - a)) (b - a) (b - a))
    (fun t j => hasDerivAt_line (hT i j) a (b - a) t)
    (fun t j => hasDerivAt_line2 (hT i j) a (b - a) t)
  refine ⟨_, _, fun t => ((hasDerivAt_line h.smooth_u a (b - a) t).const_mul (2 * c)).fun_add
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hp i t),
    fun t => ((hasDerivAt_line2 h.smooth_u a (b - a) t).const_mul (2 * c)).fun_add
    (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hq i t), fun t ht => ?_⟩
  have hx := segment_mem_cube ha hb ht
  set x := a + t • (b - a)
  have h1 (i : ι) : q i t ≤ 2 * c * -hess (l i) x (b - a) (b - a) := by
    refine (hb2 i t).trans ?_
    have h2 := h.first i x hx (b - a)
    have h3 := h.second i x hx (b - a)
    have e : (fun j => fderiv ℝ (fun y => T i y j) x (b - a)) = fderiv ℝ (T i) x (b - a) := by
      ext j; exact (fderiv_component (h.smooth_T i) x (b - a) j).symm
    rw [e]
    linarith
  have h4 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => h1 i
  rw [← Finset.mul_sum, Finset.sum_neg_distrib] at h4
  have h5 := mul_le_mul_of_nonneg_left (h.rest x hx (b - a)) (by positivity : 0 ≤ 2 * c)
  linarith

private theorem blockTail_moment {d : ℕ} {f g : Vec d → ℝ} {y : ℝ} (hy : 0 ≤ y)
    (hf : Continuous f) (hg : Continuous g) {n : ℕ} (hn : 1 ≤ n)
    (h1 : (∫ x, max (f x) 0 ^ n ∂cubeProb d) ≤ y ^ n)
    (h2 : (∫ x, max (g x) 0 ^ n ∂cubeProb d) ≤ y ^ n) :
    (∫ x, (max (f x) 0 + max (g x) 0) ^ n ∂cubeProb d) ≤ (2 * y) ^ n := by
  have i1 : Integrable (fun x => max (f x) 0 ^ n) (cubeProb d) :=
    integrable_cube ((hf.max continuous_const).pow n).continuousOn
  have i2 : Integrable (fun x => max (g x) 0 ^ n) (cubeProb d) :=
    integrable_cube ((hg.max continuous_const).pow n).continuousOn
  have h3 := integral_mono (integrable_cube (((hf.max continuous_const).add
    (hg.max continuous_const)).pow n).continuousOn) ((i1.add i2).const_mul (2 ^ (n - 1)))
    fun x => add_pow_le (le_max_right (f x) 0) (le_max_right (g x) 0) n
  simp only [Pi.add_apply] at h3
  rw [integral_const_mul, integral_add i1 i2] at h3
  refine h3.trans ?_
  calc _ ≤ 2 ^ (n - 1) * (y ^ n + y ^ n) := by gcongr
    _ = (2 * y) ^ n := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
        rw [mul_pow 2 _ (k + 1), Nat.add_sub_cancel]; ring

set_option maxHeartbeats 800000 in
/-- First moments, and one function `J` with all moments that bounds `u` and the shapes. -/
theorem blocks_tail (c : ℝ) (hc : 0 ≤ c) : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ (d : ℕ) (ι : Type) [Fintype ι] (s q : ι → ℕ) (u : Vec d → ℝ) (l : ι → Vec d → ℝ)
      (T : (i : ι) → Vec d → Vec (s i)) (G : (i : ι) → Vec d → Vec (q i)) (ε : ℝ),
      SmoothBlocks c ε u l T G → ε ≤ ε₀ →
        ∑ i, (∫ x, |l i x| ∂cubeProb d) ≤ C * deltaOf u ∧
        ∑ i, (∫ x, eLen (T i x) ∂cubeProb d) ≤ C * deltaOf u ∧
        ∃ J : Vec d → ℝ, Continuous J ∧
          (∀ x ∈ cube d, 0 ≤ J x ∧ u x ≤ J x ∧
            blockLen T x ^ 2 ≤ 2 * (J x + C * ε) + (J x + C * ε) ^ 2) ∧
          ∀ n : ℕ, 1 ≤ n → (∫ x, J x ^ n ∂cubeProb d) ≤ (C * n * deltaOf u) ^ n := by
  obtain ⟨C₁, hC₁, h₁⟩ := smooth_even_first
  obtain ⟨C₀, hC₀, h₀⟩ := signed_vector
  obtain ⟨C₂, hC₂, h₂⟩ := concave_upper_tail
  set B := 4 * C₀ * c with hB
  have hB0 : 0 ≤ B := by positivity
  set A := 2 * c * C₁ + 2 * B + C₁ with hA
  have hA0 : 0 < A := by positivity
  set C := C₁ + B + 2 * C₂ * A + 2 * B + 2 * c with hC
  have hC0 : 0 < C := by positivity
  refine ⟨1, C, one_pos, hC0, ?_⟩
  intro d ι _ s q u l T G ε h _
  have hε := blockTail_eps h
  obtain ⟨hδ0, hδ⟩ := blockTail_delta h
  have hD : 0 ≤ deltaOf u := (Finset.sum_nonneg fun i _ => hδ0 i).trans hδ
  have hDε : deltaOf u ≤ 2 * ε := smooth_delta_le h.smooth_u (blockTail_hess h) h.lower h.mean_u
  have hTc (i : ι) : Continuous (T i) := (h.smooth_T i).continuous
  -- first moments
  have m1 : ∑ i, (∫ x, |l i x| ∂cubeProb d) ≤ C₁ * deltaOf u := by
    refine (Finset.sum_le_sum fun i _ => (h₁ d (l i) (h.smooth_l i) (h.concave i) (h.even_l i)
      (h.mean_l i)).2.1).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hδ hC₁.le
  have m2 : ∑ i, (∫ x, eLen (T i x) ∂cubeProb d) ≤ B * deltaOf u := by
    have h3 (i : ι) : (∫ x, eLen (T i x) ∂cubeProb d) ≤ B * deltaOf (l i) := by
      have h4 := h₀ d (s i) (T i) (l i) (fun _ => c) (h.smooth_T i) (h.smooth_l i)
        continuous_const (fun _ _ => hc) (h.concave i) (h.second i)
      have h5 (x : Vec d) : facePart (T i) x = 0 := by
        ext j
        have h6 (k : Fin d) : slope (fun y => T i y j) k = 0 := by
          unfold slope
          rw [integral_cube_odd fun x hx => ?_, mul_zero]
          change (-x) k * (1 - (-x) k ^ 2) * T i (-x) j = -(x k * (1 - x k ^ 2) * T i x j)
          rw [h.even_T i x hx]; simp only [Pi.neg_apply]; ring
        simp only [facePart, h6, h.mean_T, zero_mul, Finset.sum_const_zero, add_zero, Pi.zero_apply]
      simp only [h5, sub_zero] at h4
      rw [integral_const_mul, integral_faceCurv (h.smooth_l i)] at h4
      calc _ ≤ _ := h4
        _ = _ := by rw [hB]; ring
    refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hδ hB0
  have m3 : (∫ x, |u x| ∂cubeProb d) ≤ C₁ * deltaOf u :=
    (h₁ d u h.smooth_u (blockTail_hess h) h.even_u h.mean_u).2.1
  -- the function J
  let P : Vec d → ℝ := fun x => ∑ i, (Real.sqrt (1 + sqNorm (T i x)) - 1)
  have hPc : Continuous P := continuous_finsetSum _ fun i _ =>
    ((continuous_const.add ((continuous_sqNorm _).comp (hTc i))).sqrt).sub continuous_const
  have hP0 (x : Vec d) (i : ι) : 0 ≤ Real.sqrt (1 + sqNorm (T i x)) - 1 :=
    sub_nonneg.mpr (Real.one_le_sqrt.mpr (by linarith [sqNorm_nonneg (T i x)]))
  have hPn (x : Vec d) : 0 ≤ P x := Finset.sum_nonneg fun i _ => hP0 x i
  have hPi := integrable_cube hPc.continuousOn (d := d)
  have hP1 : (∫ x, P x ∂cubeProb d) ≤ B * deltaOf u := by
    refine le_trans ?_ m2
    have hi (i : ι) : Integrable (fun x => eLen (T i x)) (cubeProb d) :=
      integrable_cube ((continuous_eLen _).comp (hTc i)).continuousOn
    rw [← integral_finsetSum _ fun i _ => hi i]
    refine integral_mono hPi (integrable_finsetSum _ fun i _ => hi i) fun x =>
      Finset.sum_le_sum fun i _ => ?_
    rw [sub_le_iff_le_add]
    refine Real.sqrt_le_iff.mpr ⟨by linarith [eLen_nonneg (T i x)], ?_⟩
    nlinarith [eLen_nonneg (T i x), eLen_sq (T i x)]
  set M := ∫ x, P x ∂cubeProb d with hM
  have hM0 : 0 ≤ M := integral_nonneg hPn
  let Φ : Vec d → ℝ := fun x => 2 * c * u x + P x - M
  have huc := h.smooth_u.continuous
  have hΦc : Continuous Φ := by fun_prop
  have hΦv : ConcaveOn ℝ (openCube d) Φ := by
    have h3 := ((blockTail_concave h hc).subset (openCube_subset_cube d)
      (convex_openCube d)).add_const (-(Fintype.card ι : ℝ) - M)
    refine h3.congr fun x _ => ?_
    simp only [Φ, P, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one, Pi.add_apply]
    ring
  have hui := integrable_cube huc.continuousOn (d := d)
  have hΦm : (∫ x, Φ x ∂cubeProb d) = 0 := by
    have j1 : Integrable (fun x => 2 * c * u x) (cubeProb d) := hui.const_mul _
    have j2 : Integrable (fun x => 2 * c * u x + P x) (cubeProb d) := j1.add hPi
    simp only [Φ]
    rw [integral_sub j2 (integrable_const _), integral_add j1 hPi, integral_const_mul, h.mean_u, integral_const,
      probReal_univ, one_smul]
    ring
  have hΦa : (∫ x, |Φ x| ∂cubeProb d) ≤ A * deltaOf u := by
    have h3 (x : Vec d) : |Φ x| ≤ 2 * c * |u x| + P x + M := by
      have a1 := abs_le.mp (le_refl |u x|)
      rw [abs_le]
      constructor <;> simp only [Φ] <;> nlinarith [hPn x, mul_le_mul_of_nonneg_left a1.1
        (by positivity : 0 ≤ 2 * c), mul_le_mul_of_nonneg_left a1.2 (by positivity : 0 ≤ 2 * c)]
    have h4 := integral_mono (integrable_cube hΦc.abs.continuousOn)
      (((hui.abs.const_mul (2 * c)).add hPi).add (integrable_const M)) h3
    have e : (∫ x, 2 * c * |u x| + P x + M ∂cubeProb d) =
        2 * c * (∫ x, |u x| ∂cubeProb d) + M + M := by
      have j1 : Integrable (fun x => 2 * c * |u x|) (cubeProb d) := hui.abs.const_mul _
      have j2 : Integrable (fun x => 2 * c * |u x| + P x) (cubeProb d) := j1.add hPi
      rw [integral_add j2 (integrable_const M), integral_add j1 hPi, integral_const_mul, integral_const,
        probReal_univ, one_smul]
    have h5 := mul_le_mul_of_nonneg_left m3 (by positivity : 0 ≤ 2 * c)
    have h6 : 0 ≤ C₁ * deltaOf u := by positivity
    calc _ ≤ _ := h4
      _ = _ := e
      _ ≤ _ := by rw [hA]; nlinarith
  have hAC : A * deltaOf u ≤ A * deltaOf u := le_rfl
  have hua : (∫ x, |u x| ∂cubeProb d) ≤ A * deltaOf u :=
    m3.trans (mul_le_mul_of_nonneg_right (by rw [hA]; nlinarith [mul_nonneg hc hC₁.le]) hD)
  refine ⟨m1.trans (mul_le_mul_of_nonneg_right (by rw [hC]; nlinarith [mul_pos hC₂ hA0]) hD),
    m2.trans (mul_le_mul_of_nonneg_right (by rw [hC]; nlinarith [mul_pos hC₂ hA0]) hD),
    fun x => max (Φ x) 0 + max (u x) 0, (hΦc.max continuous_const).add (huc.max continuous_const),
    fun x hx => ⟨by positivity, by linarith [le_max_left (u x) 0, le_max_right (Φ x) 0], ?_⟩, ?_⟩
  · -- the shapes
    have h3 : P x ≤ max (Φ x) 0 + max (u x) 0 + C * ε := by
      have a1 : P x = Φ x - 2 * c * u x + M := by simp only [Φ]; ring
      have a2 := mul_le_mul_of_nonneg_left (h.lower x hx) (by positivity : 0 ≤ 2 * c)
      have a3 : M ≤ 2 * B * ε := by nlinarith
      have a4 : (2 * B + 2 * c) * ε ≤ C * ε :=
        mul_le_mul_of_nonneg_right (by rw [hC]; nlinarith [mul_pos hC₂ hA0]) hε
      nlinarith [le_max_left (Φ x) 0, le_max_right (u x) 0]
    have h4 : blockLen T x ^ 2 ≤ 2 * P x + P x ^ 2 := by
      unfold blockLen
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sqNorm_nonneg _)]
      have a1 : ∑ i, (Real.sqrt (1 + sqNorm (T i x)) - 1) ^ 2 ≤ P x ^ 2 := by
        rw [sq (P x)]
        conv_rhs => arg 1; unfold P
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun i =>
          Real.sqrt (1 + sqNorm (T i x)) - 1) (fun i _ => hP0 x i) (Finset.mem_univ i)) (hP0 x i)
      have a2 : ∑ i, sqNorm (T i x) = ∑ i, (Real.sqrt (1 + sqNorm (T i x)) - 1) ^ 2 + 2 * P x := by
        simp only [P]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := Real.sq_sqrt (by linarith [sqNorm_nonneg (T i x)] : 0 ≤ 1 + sqNorm (T i x))
        nlinarith
      rw [a2]; linarith
    have h5 := hPn x
    nlinarith
  · intro n hn
    have hN : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have t1 := (h₂ d Φ hΦv (boundedOnCube_of_continuous hΦc) hΦm n hn).trans
      (pow_le_pow_left₀ (mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _))
        (mul_le_mul_of_nonneg_left hΦa (by positivity : 0 ≤ C₂ * n)) n)
    have t2 := (h₂ d u ((concaveOn_cube_of_hess h.smooth_u (blockTail_hess h)).subset
      (openCube_subset_cube d) (convex_openCube d)) (boundedOnCube_of_continuous huc) h.mean_u n
      hn).trans
      (pow_le_pow_left₀ (mul_nonneg (by positivity) (integral_nonneg fun _ => abs_nonneg _))
        (mul_le_mul_of_nonneg_left hua (by positivity : 0 ≤ C₂ * n)) n)
    refine (blockTail_moment (mul_nonneg (by positivity) (by positivity)) hΦc huc hn t1 t2).trans ?_
    refine pow_le_pow_left₀ (by positivity) ?_ n
    have h3 : 2 * C₂ * A ≤ C := by rw [hC]; nlinarith
    calc _ = 2 * C₂ * A * (n * deltaOf u) := by ring
      _ ≤ C * (n * deltaOf u) := mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = _ := by ring

end CubeMarginal
