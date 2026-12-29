-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.BlockCurv
public import CubeMarginal.Core.CubeTools

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

private theorem blockSmooth_hess {d : ℕ} {f : Vec d → ℝ} (h : ContDiff ℝ 2 f) (v w : Vec d) :
    Continuous fun x => hess f x v w := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := h.fderiv_right (by norm_num)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ f)) := h1.continuous_fderiv (by norm_num)
  exact (h2.clm_apply continuous_const).clm_apply continuous_const

private theorem blockSmooth_curv {d : ℕ} {f : Vec d → ℝ} (h : ContDiff ℝ 2 f) :
    Continuous (faceCurv f) := by
  unfold faceCurv edge
  refine (continuous_finsetSum _ fun i _ => ?_).neg
  exact ((continuous_const.sub ((continuous_apply i).pow 2)).pow 2).mul (blockSmooth_hess h _ _)

private theorem blockSmooth_sqNorm (m : ℕ) : Continuous (sqNorm : Vec m → ℝ) := by
  unfold sqNorm; fun_prop

/-- The common bound for all blocks, smooth case. -/
theorem blocks_smooth (c : ℝ) (hc : 0 ≤ c) : ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ (d : ℕ) (ι : Type) [Fintype ι] (s q : ι → ℕ) (u : Vec d → ℝ) (l : ι → Vec d → ℝ)
      (T : (i : ι) → Vec d → Vec (s i)) (G : (i : ι) → Vec d → Vec (q i)) (ε : ℝ),
      SmoothBlocks c ε u l T G → ε ≤ ε₀ → BlockBound C u l T G := by
  obtain ⟨ε₁, C₁, hε₁, hC₁, h₁⟩ := blocks_tail c hc
  obtain ⟨ε₂, C₂, hε₂, hC₂, h₂⟩ := blocks_curv c hc
  obtain ⟨C₃, hC₃, h₃⟩ := signed_vector
  obtain ⟨C₄, -, h₄⟩ := smooth_even_first
  refine ⟨min ε₁ ε₂, C₁ + C₂ + C₃ * (c * C₂), lt_min hε₁ hε₂, by positivity, ?_⟩
  intro d ι _ s q u l T G ε h hε
  obtain ⟨t1, t2, -⟩ := h₁ d ι s q u l T G ε h (hε.trans (min_le_left _ _))
  obtain ⟨k1, k2⟩ := h₂ d ι s q u l T G ε h (hε.trans (min_le_right _ _))
  have hD : 0 ≤ deltaOf u := (h₄ d u h.smooth_u (fun x hx v => (h.rest x hx v).trans
    (Finset.sum_nonpos fun i _ => h.concave i x hx v)) h.even_u h.mean_u).1
  have hP : 0 ≤ C₃ * (c * C₂) := by positivity
  let a : Vec d → ℝ := fun x => c * Real.exp (c * Real.sqrt (1 + blockLen T x ^ 2))
  have hb : Continuous (blockLen T) := by
    unfold blockLen
    exact (continuous_finsetSum _ fun i _ =>
      (blockSmooth_sqNorm _).comp (h.smooth_T i).continuous).sqrt
  have ha : Continuous a :=
    continuous_const.mul (continuous_const.mul (continuous_const.add (hb.pow 2)).sqrt).rexp
  have ha0 (x : Vec d) : 0 ≤ a x := mul_nonneg hc (Real.exp_pos _).le
  have hlen (i : ι) (x : Vec d) : eLen (T i x) ≤ Real.sqrt (1 + blockLen T x ^ 2) := by
    have hs : 0 ≤ ∑ i, sqNorm (T i x) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    refine Real.sqrt_le_sqrt ?_
    unfold blockLen
    rw [Real.sq_sqrt hs]
    have := Finset.single_le_sum (f := fun i => sqNorm (T i x))
      (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ i)
    linarith
  have hv (i : ι) : (∫ x, eLen (G i x - facePart (G i) x) ∂cubeProb d) ≤
      C₃ * ∫ x, a x * faceCurv (l i) x ∂cubeProb d := by
    refine h₃ d (q i) (G i) (l i) a (h.smooth_G i) (h.smooth_l i) ha (fun x _ => ha0 x)
      (h.concave i) fun x hx v => (h.third i x hx v).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (neg_nonneg.mpr (h.concave i x hx v))
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hlen i x) hc)) hc
  have ii (i : ι) : Integrable (fun x => a x * faceCurv (l i) x) (cubeProb d) :=
    integrable_cube (ha.mul (blockSmooth_curv (h.smooth_l i))).continuousOn
  have iu : Integrable (fun x => a x * faceCurv u x) (cubeProb d) :=
    integrable_cube (ha.mul (blockSmooth_curv h.smooth_u)).continuousOn
  have hsum : ∑ i, (∫ x, a x * faceCurv (l i) x ∂cubeProb d) ≤
      ∫ x, a x * faceCurv u x ∂cubeProb d := by
    rw [← integral_finsetSum _ fun i _ => ii i]
    refine integral_mono_ae (integrable_finsetSum _ fun i _ => ii i) iu ?_
    filter_upwards [ae_mem_cube d] with x hx
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (ha0 x)
    unfold faceCurv
    rw [Finset.sum_neg_distrib, neg_le_neg_iff, Finset.sum_comm]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (h.rest x hx _) (sq_nonneg _)
  have hau : (∫ x, a x * faceCurv u x ∂cubeProb d) ≤ c * (C₂ * deltaOf u) := by
    have e : (fun x => a x * faceCurv u x) = fun x =>
        c * (Real.exp (c * Real.sqrt (1 + blockLen T x ^ 2)) * faceCurv u x) := by
      ext x; simp only [a]; ring
    rw [e, integral_const_mul]
    exact mul_le_mul_of_nonneg_left k1 hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact t1.trans (mul_le_mul_of_nonneg_right (by linarith) hD)
  · exact t2.trans (mul_le_mul_of_nonneg_right (by linarith) hD)
  · refine (Finset.sum_le_sum fun i _ => hv i).trans ?_
    rw [← Finset.mul_sum]
    calc _ ≤ C₃ * (c * (C₂ * deltaOf u)) := mul_le_mul_of_nonneg_left (hsum.trans hau) hC₃.le
      _ = C₃ * (c * C₂) * deltaOf u := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hD
  · exact k2.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))

end CubeMarginal
