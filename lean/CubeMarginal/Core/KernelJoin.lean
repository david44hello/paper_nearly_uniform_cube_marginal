-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Core.KernelChainDefs

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CubeMarginal

private lemma kernelJoin_zero : chainPoint 0 = 0 := by
  norm_num [chainPoint]

private lemma kernelJoin_le_add (j n : ℕ) :
    chainPoint j ≤ chainPoint (j + n) := by
  unfold chainPoint
  apply sub_le_sub_left
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_add_right j n)

private lemma kernelJoin_le_one (j : ℕ) : chainPoint j ≤ 1 := by
  unfold chainPoint
  exact sub_le_self _ (by positivity)

private lemma kernelJoin_limit :
    Filter.Tendsto chainPoint Filter.atTop (nhds 1) := by
  have hc : Filter.Tendsto (fun _ : ℕ => (1 : ℝ)) Filter.atTop (nhds 1) :=
    tendsto_const_nhds
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0 : ℝ) ≤ 31 / 32 by norm_num) (by norm_num)
  have h := hc.sub hp
  rw [sub_zero] at h
  exact h

private lemma kernelJoin_integrable {f : ℝ → ℝ} (hf : GoodFun f)
    (a b l r : ℝ) :
    IntervalIntegrable (fun x => (f x - a - b * x) ^ 2) volume l r := by
  obtain ⟨hm, B, hB⟩ := hf
  have hg : Continuous (fun x : ℝ => (B + |a + b * x|) ^ 2) := by
    fun_prop
  have hmeas : Measurable (fun x : ℝ => (f x - a - b * x) ^ 2) := by
    fun_prop
  refine (hg.intervalIntegrable (μ := volume) l r).mono_fun'
    hmeas.aestronglyMeasurable ?_
  refine ae_of_all _ ?_
  intro x
  change ‖(f x - a - b * x) ^ 2‖ ≤ (B + |a + b * x|) ^ 2
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  have hx := abs_le.mp (hB x)
  apply sq_le_sq' <;>
    linarith only [hx.1, hx.2, le_abs_self (a + b * x), neg_le_abs (a + b * x)]

private lemma kernelJoin_affine_int (a b l r : ℝ) :
    IntervalIntegrable (fun x => (a + b * x) ^ 2) volume l r := by
  exact Continuous.intervalIntegrable (by fun_prop) _ _

private lemma kernelJoin_affine_formula (a b l r : ℝ) :
    (∫ x in l..r, (a + b * x) ^ 2) =
      a ^ 2 * (r - l) + 2 * a * b * ((r ^ 2 - l ^ 2) / 2) +
        b ^ 2 * ((r ^ 3 - l ^ 3) / 3) := by
  have h₀ : IntervalIntegrable (fun _ => a ^ 2) volume l r :=
    intervalIntegrable_const
  have h₁ : IntervalIntegrable (fun x => 2 * a * b * x) volume l r :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have h₂ : IntervalIntegrable (fun x => b ^ 2 * x ^ 2) volume l r :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  calc
    _ = ∫ x in l..r, a ^ 2 + 2 * a * b * x + b ^ 2 * x ^ 2 := by
      apply intervalIntegral.integral_congr
      intro x _
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (h₀.add h₁) h₂,
        intervalIntegral.integral_add h₀ h₁,
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral.integral_const_mul (2 * a * b) (fun x => x),
        intervalIntegral.integral_const_mul (b ^ 2) (fun x => x ^ 2),
        integral_id, integral_pow]
      norm_num <;> ring

-- The squared integral of an affine function on the entire remaining tail
-- is controlled by its squared integral on the first 1/32 of that tail.
private lemma kernelJoin_tail_aux (a b d : ℝ) (hd : 0 ≤ d) :
    (∫ x in (1 - d)..1, (a + b * x) ^ 2) ≤
      500000 * (∫ x in (1 - d)..(1 - d * (31 / 32)), (a + b * x) ^ 2) := by
  rw [kernelJoin_affine_formula, kernelJoin_affine_formula]
  apply sub_nonneg.mp
  calc
    (0 : ℝ) ≤ d * (15623 * (a + b - 63 / 64 * (d * b)) ^ 2 +
        (a + b - 47 / 32 * (d * b)) ^ 2 +
        8835 / 12288 * (d * b) ^ 2) := by positivity
    _ = _ := by ring

private lemma kernelJoin_tail (j : ℕ) (a b : ℝ) :
    (∫ x in chainPoint j..1, (a + b * x) ^ 2) ≤
      500000 * (∫ x in chainPoint j..chainPoint (j + 1), (a + b * x) ^ 2) := by
  unfold chainPoint
  rw [pow_succ]
  exact kernelJoin_tail_aux a b _ (by positivity)

private lemma kernelJoin_integrate {l r : ℝ} (hlr : l ≤ r)
    {F G H : ℝ → ℝ}
    (hF : IntervalIntegrable F volume l r)
    (hG : IntervalIntegrable G volume l r)
    (hH : IntervalIntegrable H volume l r)
    (s t u : ℝ) (h : ∀ x, s * F x ≤ t * G x + u * H x) :
    s * (∫ x in l..r, F x) ≤
      t * (∫ x in l..r, G x) + u * (∫ x in l..r, H x) := by
  have hi := intervalIntegral.integral_mono hlr (hF.const_mul s)
    ((hG.const_mul t).add (hH.const_mul u)) (fun x => h x)
  rw [intervalIntegral.integral_add (hG.const_mul t) (hH.const_mul u),
    intervalIntegral.integral_const_mul s F,
    intervalIntegral.integral_const_mul t G,
    intervalIntegral.integral_const_mul u H] at hi
  exact hi

private lemma kernelJoin_young (s t w : ℝ) (h : s - t = w) :
    999999 * s ^ 2 ≤ 1000000 * t ^ 2 + 1000000000000 * w ^ 2 := by
  rw [← h]
  linarith only [sq_nonneg (s - 1000000 * (s - t)), sq_nonneg (s - t)]

-- The tail integral of the discrepancy with the central affine function
-- serves as a potential. Moving to the next interval releases enough of it
-- to pay for the discrepancy on the overlap.
private lemma kernelJoin_change (j : ℕ) (a b p q u v : ℝ) :
    4 * (∫ x in chainPoint (j + 1)..1, ((u - a) + (v - b) * x) ^ 2) +
      2 * (∫ x in chainPoint j..chainPoint (j + 1),
        ((u - a) + (v - b) * x) ^ 2) ≤
    4 * (∫ x in chainPoint j..1, ((p - a) + (q - b) * x) ^ 2) +
      2000000000000 * (∫ x in chainPoint j..chainPoint (j + 1),
        ((u - p) + (v - q) * x) ^ 2) := by
  have hy := kernelJoin_integrate (kernelJoin_le_one j)
    (kernelJoin_affine_int (u - a) (v - b) (chainPoint j) 1)
    (kernelJoin_affine_int (p - a) (q - b) (chainPoint j) 1)
    (kernelJoin_affine_int (u - p) (v - q) (chainPoint j) 1)
    999999 1000000 1000000000000 (by
      intro x
      apply kernelJoin_young
      ring)
  have hu := kernelJoin_tail j (u - a) (v - b)
  have hd := kernelJoin_tail j (u - p) (v - q)
  have hs := intervalIntegral.integral_add_adjacent_intervals
    (kernelJoin_affine_int (u - a) (v - b) (chainPoint j) (chainPoint (j + 1)))
    (kernelJoin_affine_int (u - a) (v - b) (chainPoint (j + 1)) 1)
  linarith only [hy, hu, hd, hs]

private lemma kernelJoin_step {f : ℝ → ℝ} (hf : GoodFun f)
    (j : ℕ) (a b p q u v : ℝ) :
    (∫ x in chainPoint j..chainPoint (j + 1), (f x - a - b * x) ^ 2) +
      4 * (∫ x in chainPoint (j + 1)..1, ((u - a) + (v - b) * x) ^ 2) ≤
    4 * (∫ x in chainPoint j..1, ((p - a) + (q - b) * x) ^ 2) +
      4000000000002 *
        ((∫ x in chainPoint j..chainPoint (j + 1), (f x - p - q * x) ^ 2) +
          (∫ x in chainPoint j..chainPoint (j + 1), (f x - u - v * x) ^ 2)) := by
  have ho := kernelJoin_le_add j 1
  have hp := kernelJoin_integrable hf p q (chainPoint j) (chainPoint (j + 1))
  have hu := kernelJoin_integrable hf u v (chainPoint j) (chainPoint (j + 1))
  have ha := kernelJoin_integrable hf a b (chainPoint j) (chainPoint (j + 1))
  have h₁ := kernelJoin_integrate ho ha hu
    (kernelJoin_affine_int (u - a) (v - b) (chainPoint j) (chainPoint (j + 1)))
    1 2 2 (by
      intro x
      linarith only [sq_nonneg
        ((f x - u - v * x) - ((u - a) + (v - b) * x))])
  have h₂ := kernelJoin_integrate ho
    (kernelJoin_affine_int (u - p) (v - q) (chainPoint j) (chainPoint (j + 1)))
    hp hu 1 2 2 (by
      intro x
      linarith only [sq_nonneg ((f x - p - q * x) + (f x - u - v * x))])
  have h₃ : 0 ≤ ∫ x in chainPoint j..chainPoint (j + 1),
      (f x - p - q * x) ^ 2 :=
    intervalIntegral.integral_nonneg_of_forall ho (fun _ => sq_nonneg _)
  have h₄ := kernelJoin_change j a b p q u v
  linarith only [h₁, h₂, h₃, h₄]

-- The two consecutive overlaps carrying the error of the same local fit
-- combine to give precisely the error on its full interval.
private lemma kernelJoin_increment {f : ℝ → ℝ} (hf : GoodFun f)
    (j : ℕ) (a b p q u v : ℝ) :
    (∫ x in (0 : ℝ)..chainPoint (j + 1), (f x - a - b * x) ^ 2) +
      (4 * (∫ x in chainPoint (j + 1)..1, ((u - a) + (v - b) * x) ^ 2) +
        4000000000002 * (∫ x in chainPoint (j + 1)..chainPoint (j + 2),
          (f x - u - v * x) ^ 2)) ≤
    (∫ x in (0 : ℝ)..chainPoint j, (f x - a - b * x) ^ 2) +
      (4 * (∫ x in chainPoint j..1, ((p - a) + (q - b) * x) ^ 2) +
        4000000000002 * (∫ x in chainPoint j..chainPoint (j + 1),
          (f x - p - q * x) ^ 2)) +
      4000000000002 * (∫ x in Icc (chainPoint j) (chainPoint (j + 2)),
        (f x - u - v * x) ^ 2) := by
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (kernelJoin_le_add j 2)]
  have h₁ := intervalIntegral.integral_add_adjacent_intervals
    (kernelJoin_integrable hf a b 0 (chainPoint j))
    (kernelJoin_integrable hf a b (chainPoint j) (chainPoint (j + 1)))
  have h₂ := intervalIntegral.integral_add_adjacent_intervals
    (kernelJoin_integrable hf u v (chainPoint j) (chainPoint (j + 1)))
    (kernelJoin_integrable hf u v (chainPoint (j + 1)) (chainPoint (j + 2)))
  have h₃ := kernelJoin_step hf j a b p q u v
  linarith only [h₁, h₂, h₃]

private lemma kernelJoin_sum (F W E : ℕ → ℝ) {z : ℝ}
    (hlim : Filter.Tendsto F Filter.atTop (nhds z))
    (hs : Summable E) (hE : ∀ j, 0 ≤ E j) (hW : ∀ j, 0 ≤ W j)
    (hstep : ∀ j, F (j + 1) + W (j + 1) ≤ F j + W j + 4000000000002 * E j) :
    z ≤ F 0 + W 0 + 4000000000002 * (∑' j, E j) := by
  refine le_of_tendsto' hlim ?_
  intro n
  have hp : F n + W n ≤
      F 0 + W 0 + 4000000000002 * (∑ j ∈ Finset.range n, E j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ← add_assoc]
      exact (hstep n).trans (add_le_add ih le_rfl)
  have he := hs.sum_le_tsum (Finset.range n) (fun j _ => hE j)
  linarith only [hp, he, hW n]

private lemma kernelJoin_side {f : ℝ → ℝ} (hf : GoodFun f)
    (c₀ c₁ : ℕ → ℝ) (a b : ℝ)
    (hs : Summable (fun j => ∫ x in Icc (chainPoint j) (chainPoint (j + 2)),
      (f x - c₀ j - c₁ j * x) ^ 2)) :
    (∫ x in (0 : ℝ)..1, (f x - a - b * x) ^ 2) ≤
      4000000000002 *
        ((∫ x in (0 : ℝ)..chainPoint 1, (f x - a - b * x) ^ 2) +
          ∑' j, ∫ x in Icc (chainPoint j) (chainPoint (j + 2)),
            (f x - c₀ j - c₁ j * x) ^ 2) := by
  let p : ℕ → ℝ := fun j => Nat.casesOn j a c₀
  let q : ℕ → ℝ := fun j => Nat.casesOn j b c₁
  let E : ℕ → ℝ := fun j =>
    ∫ x in Icc (chainPoint j) (chainPoint (j + 2)),
      (f x - c₀ j - c₁ j * x) ^ 2
  let F : ℕ → ℝ := fun j =>
    ∫ x in (0 : ℝ)..chainPoint j, (f x - a - b * x) ^ 2
  let W : ℕ → ℝ := fun j =>
    4 * (∫ x in chainPoint j..1, ((p j - a) + (q j - b) * x) ^ 2) +
      4000000000002 * (∫ x in chainPoint j..chainPoint (j + 1),
        (f x - p j - q j * x) ^ 2)
  have hE (j : ℕ) : 0 ≤ E j := by
    unfold E
    exact integral_nonneg (fun _ => sq_nonneg _)
  have hW (j : ℕ) : 0 ≤ W j := by
    unfold W
    refine add_nonneg (mul_nonneg (by norm_num) ?_) (mul_nonneg (by norm_num) ?_)
    · exact intervalIntegral.integral_nonneg_of_forall
        (kernelJoin_le_one j) (fun _ => sq_nonneg _)
    · exact intervalIntegral.integral_nonneg_of_forall
        (kernelJoin_le_add j 1) (fun _ => sq_nonneg _)
  have hstep (j : ℕ) :
      F (j + 1) + W (j + 1) ≤ F j + W j + 4000000000002 * E j := by
    exact kernelJoin_increment hf j a b (p j) (q j) (c₀ j) (c₁ j)
  have hlim : Filter.Tendsto F Filter.atTop
      (nhds (∫ x in (0 : ℝ)..1, (f x - a - b * x) ^ 2)) := by
    exact ((intervalIntegral.continuous_primitive
      (kernelJoin_integrable hf a b) 0).tendsto 1).comp kernelJoin_limit
  have h₀ : F 0 + W 0 =
      4000000000002 * (∫ x in (0 : ℝ)..chainPoint 1, (f x - a - b * x) ^ 2) := by
    simp [F, W, p, q, kernelJoin_zero]
  have h := kernelJoin_sum F W E hlim hs hE hW hstep
  rw [h₀, ← mul_add] at h
  exact h

private lemma kernelJoin_reflect (f : ℝ → ℝ) (a b l r : ℝ) :
    (∫ x in l..r, (f (-x) - a - (-b) * x) ^ 2) =
      ∫ x in (-r)..(-l), (f x - a - b * x) ^ 2 := by
  simpa only [neg_mul, mul_neg] using
    (intervalIntegral.integral_comp_neg
      (a := l) (b := r) (fun x => (f x - a - b * x) ^ 2))

private lemma kernelJoin_left {f : ℝ → ℝ} (hf : GoodFun f)
    (e₀ e₁ : ℕ → ℝ) (a b : ℝ)
    (hs : Summable (fun j => ∫ x in Icc (-chainPoint (j + 2)) (-chainPoint j),
      (f x - e₀ j - e₁ j * x) ^ 2)) :
    (∫ x in (-1 : ℝ)..0, (f x - a - b * x) ^ 2) ≤
      4000000000002 *
        ((∫ x in (-chainPoint 1)..0, (f x - a - b * x) ^ 2) +
          ∑' j, ∫ x in Icc (-chainPoint (j + 2)) (-chainPoint j),
            (f x - e₀ j - e₁ j * x) ^ 2) := by
  have hg : GoodFun (fun x => f (-x)) := by
    obtain ⟨hm, B, hB⟩ := hf
    exact ⟨hm.comp measurable_neg, B, fun x => hB (-x)⟩
  have he :
      (fun j => ∫ x in Icc (chainPoint j) (chainPoint (j + 2)),
        (f (-x) - e₀ j - (-e₁ j) * x) ^ 2) =
      (fun j => ∫ x in Icc (-chainPoint (j + 2)) (-chainPoint j),
        (f x - e₀ j - e₁ j * x) ^ 2) := by
    funext j
    have hj := kernelJoin_le_add j 2
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hj,
      ← intervalIntegral.integral_of_le (neg_le_neg hj)]
    exact kernelJoin_reflect f (e₀ j) (e₁ j) _ _
  have hs' : Summable (fun j => ∫ x in Icc (chainPoint j) (chainPoint (j + 2)),
      (f (-x) - e₀ j - (-e₁ j) * x) ^ 2) := by
    rw [he]
    exact hs
  have h := kernelJoin_side hg e₀ (fun j => -e₁ j) a (-b) hs'
  rw [kernelJoin_reflect f a b 0 1, kernelJoin_reflect f a b 0 (chainPoint 1),
    neg_zero, he] at h
  exact h

/-- Joining the intervals. If a function is close to an affine function on the central
interval and on each interval of the two chains, then one affine function works on all of
`(-1,1)`. The same holds for constants, with all slopes zero. -/
theorem chain_join : ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → ℝ), GoodFun f →
    ∀ (c₀ c₁ : ℕ → ℝ) (e₀ e₁ : ℕ → ℝ) (a₀ a₁ : ℝ),
      Summable (fun j => ∫ x in Icc (chainPoint j) (chainPoint (j + 2)),
        (f x - c₀ j - c₁ j * x) ^ 2) →
      Summable (fun j => ∫ x in Icc (-chainPoint (j + 2)) (-chainPoint j),
        (f x - e₀ j - e₁ j * x) ^ 2) →
      (∫ x in Ioo (-1 : ℝ) 1, (f x - a₀ - a₁ * x) ^ 2) ≤
        C * ((∫ x in Icc (-chainPoint 1) (chainPoint 1), (f x - a₀ - a₁ * x) ^ 2) +
          (∑' j, ∫ x in Icc (chainPoint j) (chainPoint (j + 2)), (f x - c₀ j - c₁ j * x) ^ 2) +
          ∑' j, ∫ x in Icc (-chainPoint (j + 2)) (-chainPoint j),
            (f x - e₀ j - e₁ j * x) ^ 2) := by
  refine ⟨4000000000002, by norm_num, ?_⟩
  intro f hf c₀ c₁ e₀ e₁ a₀ a₁ hc he
  have hr := kernelJoin_side hf c₀ c₁ a₀ a₁ hc
  have hl := kernelJoin_left hf e₀ e₁ a₀ a₁ he
  have hi : -chainPoint 1 ≤ chainPoint 1 := by
    norm_num [chainPoint]
  have hwhole := intervalIntegral.integral_add_adjacent_intervals
    (kernelJoin_integrable hf a₀ a₁ (-1) 0)
    (kernelJoin_integrable hf a₀ a₁ 0 1)
  have hmiddle := intervalIntegral.integral_add_adjacent_intervals
    (kernelJoin_integrable hf a₀ a₁ (-chainPoint 1) 0)
    (kernelJoin_integrable hf a₀ a₁ 0 (chainPoint 1))
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (show (-1 : ℝ) ≤ 1 by norm_num),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hi]
  linarith only [hr, hl, hwhole, hmiddle]

end CubeMarginal
