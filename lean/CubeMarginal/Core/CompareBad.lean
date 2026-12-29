-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Chord
public import CubeMarginal.Core.CompareDefs
public import CubeMarginal.Core.CompareTop
public import CubeMarginal.Core.CompareLogOnly
public import CubeMarginal.Core.CompareTools
public import CubeMarginal.Core.MatrixLogFirst
public import CubeMarginal.Core.MatrixLogSecond

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped Topology

namespace CubeMarginal

/-- The power above the level `e`. -/
private def cut (m : ℕ) (x : ℝ) : ℝ := max (x ^ m - Real.exp 1 ^ m) 0

private theorem cut_nonneg (m : ℕ) (x : ℝ) : 0 ≤ cut m x := le_max_right _ _

private theorem cut_le {m : ℕ} {x : ℝ} (hx : 0 ≤ x) : cut m x ≤ x ^ m :=
  max_le (by linarith [pow_pos (Real.exp_pos 1) m]) (by positivity)

private theorem cut_eq_zero {m : ℕ} {x : ℝ} (hx : 0 ≤ x) (h : x ≤ Real.exp 1) : cut m x = 0 :=
  max_eq_right (sub_nonpos.mpr (pow_le_pow_left₀ hx h m))

/-- The difference of two cut powers of numbers with a bounded ratio. -/
private theorem cut_diff {m : ℕ} {x y s : ℝ} (hy : 0 ≤ y) (hyx : y ≤ x) (hs : 0 ≤ s)
    (h : x ≤ Real.exp s * y) :
    (cut m x - cut m y) ^ 2 ≤ m ^ 2 * s ^ 2 * (if Real.exp 1 < x then x ^ (2 * m) else 0) := by
  have hx : 0 ≤ x := hy.trans hyx
  split_ifs with hex
  · have hxm : x ^ m ≤ Real.exp (m * s) * y ^ m := by
      calc x ^ m ≤ (Real.exp s * y) ^ m := pow_le_pow_left₀ hx h m
        _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]
    have h1 : x ^ m - y ^ m ≤ m * s * x ^ m := by
      have e1 := Real.add_one_le_exp (-(m * s : ℝ))
      have e2 : Real.exp (-(m * s : ℝ)) * Real.exp (m * s) = 1 := by rw [← Real.exp_add]; simp
      have e3 : Real.exp (-(m * s : ℝ)) * x ^ m ≤ y ^ m := by
        calc _ ≤ Real.exp (-(m * s : ℝ)) * (Real.exp (m * s) * y ^ m) :=
              mul_le_mul_of_nonneg_left hxm (Real.exp_pos _).le
          _ = y ^ m := by rw [← mul_assoc, e2, one_mul]
      have e4 := mul_le_mul_of_nonneg_right e1 (pow_nonneg hx m)
      linarith
    have h2 : cut m x - cut m y ≤ x ^ m - y ^ m := by
      have a1 : cut m x = x ^ m - Real.exp 1 ^ m :=
        max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ (Real.exp_pos 1).le hex.le m))
      have a2 : y ^ m - Real.exp 1 ^ m ≤ cut m y := le_max_left _ _
      linarith
    have h3 : 0 ≤ cut m x - cut m y :=
      sub_nonneg.mpr (max_le_max (sub_le_sub_right (pow_le_pow_left₀ hy hyx m) _) le_rfl)
    calc _ ≤ (m * s * x ^ m) ^ 2 := pow_le_pow_left₀ h3 (h2.trans h1) 2
      _ = _ := by rw [pow_mul']; ring
  · have hx1 : x ≤ Real.exp 1 := not_lt.mp hex
    rw [cut_eq_zero hx hx1, cut_eq_zero hy (hyx.trans hx1)]
    simp

/-- Above the level the power is controlled by the cut power. -/
private theorem power_le_cut {m : ℕ} {x κ : ℝ} (hx : 0 ≤ x) (hκ : 0 ≤ κ)
    (h : Real.exp 1 < x → κ = 1) :
    (if Real.exp 1 < x then x ^ (2 * m) else 0) ≤
      2 * cut m x ^ 2 + 2 * Real.exp 1 ^ (2 * m) * κ := by
  split_ifs with hex
  · have a1 : cut m x = x ^ m - Real.exp 1 ^ m :=
      max_eq_left (sub_nonneg.mpr (pow_le_pow_left₀ (Real.exp_pos 1).le hex.le m))
    rw [h hex, a1, pow_mul', pow_mul']
    nlinarith [sq_nonneg (x ^ m - 2 * Real.exp 1 ^ m)]
  · have := Real.exp_pos 1
    positivity

/-- Far above the level. -/
private theorem power_le_four {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (h : Real.exp 2 < x) :
    x ^ (2 * m) ≤ 4 * cut m x ^ 2 := by
  have hx : 0 < x := (Real.exp_pos 2).trans h
  have h2 : 2 * Real.exp 1 ≤ x := by
    have e1 := Real.add_one_le_exp 1
    have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have h3 : 2 * Real.exp 1 ^ m ≤ x ^ m := by
    calc 2 * Real.exp 1 ^ m ≤ 2 ^ m * Real.exp 1 ^ m := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
            _ ≤ 2 ^ m := pow_le_pow_right₀ one_le_two hm
      _ = (2 * Real.exp 1) ^ m := (mul_pow _ _ _).symm
      _ ≤ x ^ m := pow_le_pow_left₀ (by positivity) h2 m
  have h4 : x ^ m ≤ 2 * cut m x := by
    have : x ^ m - Real.exp 1 ^ m ≤ cut m x := le_max_left _ _
    linarith
  calc x ^ (2 * m) = (x ^ m) ^ 2 := by rw [pow_mul']
    _ ≤ (2 * cut m x) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
    _ = _ := by ring

private theorem frobSq_sub_comm {k : ℕ} (A B : Mat k) : frobSq (A - B) = frobSq (B - A) := by
  unfold frobSq
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    simp only [Matrix.sub_apply]; ring

private theorem chordCost_le {γ τ : ℝ} (hγ : 0 ≤ γ) (hτ : 0 ≤ τ) : chordCost γ τ ≤ τ / 2 := by
  rcases hγ.eq_or_lt with rfl | hγ
  · simp only [chordCost, zero_mul]; positivity
  · have h1 : Real.log (1 + τ / (2 * γ)) ≤ τ / (2 * γ) := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 + τ / (2 * γ) by positivity)
      linarith
    calc chordCost γ τ ≤ γ * (τ / (2 * γ)) := mul_le_mul_of_nonneg_left h1 hγ.le
      _ = τ / 2 := by field_simp

variable {d k : ℕ} {p₀ C₀ r ε : ℝ} {p : Vec d × Vec k → ℝ} {π : Measure (Vec d × Vec d)}

/-- The indicator of a large logarithm, made continuous. -/
private def flag (p : Vec d × Vec k → ℝ) (x : Vec d) : ℝ :=
  min 1 (frobSq (matLog (cov (fiber p x))))

private theorem flag_nonneg (p : Vec d × Vec k → ℝ) (x : Vec d) : 0 ≤ flag p x :=
  le_min zero_le_one (frobSq_nonneg _)

private theorem flag_eq_one (h : Setup p₀ C₀ p r ε π) {x : Vec d} (hx : x ∈ cube d)
    (he : Real.exp 1 < topVar p x) : flag p x = 1 := by
  refine min_eq_left ?_
  by_contra hcon
  have h1 : frobSq (matLog (cov (fiber p x))) ≤ 1 ^ 2 := by rw [one_pow]; exact (not_le.mp hcon).le
  have h2 := quad_le_exp (h.posDef (h.cube_box hx)) zero_le_one h1
  refine absurd he (not_lt.mpr (topEig_le (Real.exp_pos 1).le fun v hv => ?_))
  have := h2 v
  rwa [hv, mul_one] at this

/-- The largest variances at the ends of a chord have a bounded ratio. -/
private theorem topVar_ratio (h : Setup p₀ C₀ p r ε π) {a b : Vec d} (ha : a ∈ cube d)
    (hb : b ∈ cube d) :
    topVar p a ≤ Real.exp (Real.sqrt (frobSq (matLog (cov (fiber p a)) - matLog (cov (fiber p b))))) *
      topVar p b := by
  have h1 := quad_le_of_log_close (h.posDef (h.cube_box hb)) (h.posDef (h.cube_box ha))
    (Real.sqrt_nonneg (frobSq (matLog (cov (fiber p a)) - matLog (cov (fiber p b)))))
    (quad_le_topVar p b) (by rw [Real.sq_sqrt (frobSq_nonneg _), frobSq_sub_comm])
  refine topEig_le (mul_nonneg (Real.exp_pos _).le (h.topVar_nonneg hb)) fun v hv => ?_
  have := h1 v
  rwa [hv, mul_one] at this

/-- The square of the difference of the cut power at the ends of a chord. -/
private theorem cut_chord (h : Setup p₀ C₀ p r ε π) (m : ℕ) : ∀ᵐ z ∂π,
    (cut m (topVar p z.1) - cut m (topVar p z.2)) ^ 2 ≤ m ^ 2 * (2 * C₀) *
      ((logRatio p z.1 + ε) * (2 * cut m (topVar p z.1) ^ 2 +
        2 * Real.exp 1 ^ (2 * m) * flag p z.1) +
      (logRatio p z.2 + ε) * (2 * cut m (topVar p z.2) ^ 2 +
        2 * Real.exp 1 ^ (2 * m) * flag p z.2)) := by
  filter_upwards [h.chord.chord, h.chord_swap] with z hz hz'
  have key {a b : Vec d} (hab : ∀ s ∈ Icc (-2 : ℝ) 2, a + s • (b - a) ∈ openCube d)
      (hle : topVar p b ≤ topVar p a) :
      (cut m (topVar p a) - cut m (topVar p b)) ^ 2 ≤ m ^ 2 * (2 * C₀) *
        ((logRatio p a + ε) * (2 * cut m (topVar p a) ^ 2 +
          2 * Real.exp 1 ^ (2 * m) * flag p a)) := by
    obtain ⟨p1, p2, -⟩ := chord_points (z := (a, b)) hab
    have q1 := openCube_subset_cube d p1
    have q2 := openCube_subset_cube d p2
    have t0 : 0 ≤ logRatio p a + ε := by linarith [h.lower a (h.cube_box q1)]
    have g0 := (h.gam_bounds (z := (a, b)) hab).1
    have c1 := (h.bounds a b hab).1
    have c2 : frobSq (matLog (cov (fiber p a)) - matLog (cov (fiber p b))) ≤
        2 * C₀ * (logRatio p a + ε) := by
      refine c1.trans ?_
      have := chordCost_le g0 (by positivity : 0 ≤ 4 * (logRatio p a + ε))
      calc _ ≤ C₀ * (4 * (logRatio p a + ε) / 2) := mul_le_mul_of_nonneg_left this h.constant.le
        _ = _ := by ring
    have c3 := cut_diff (m := m) (h.topVar_nonneg q2) hle (Real.sqrt_nonneg _) (topVar_ratio h q1 q2)
    rw [Real.sq_sqrt (frobSq_nonneg _)] at c3
    have c4 := power_le_cut (m := m) (h.topVar_nonneg q1) (flag_nonneg p a) (flag_eq_one h q1)
    have c5 : 0 ≤ 2 * cut m (topVar p a) ^ 2 + 2 * Real.exp 1 ^ (2 * m) * flag p a := by
      have := flag_nonneg p a
      positivity
    refine c3.trans ?_
    calc _ ≤ (m : ℝ) ^ 2 * (2 * C₀ * (logRatio p a + ε)) *
          (2 * cut m (topVar p a) ^ 2 + 2 * Real.exp 1 ^ (2 * m) * flag p a) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left c2 (sq_nonneg _)) c4 ?_
            (mul_nonneg (sq_nonneg _) (mul_nonneg (by linarith [h.constant]) t0))
          have := h.topVar_nonneg q1
          split_ifs <;> positivity
      _ = _ := by ring
  have hnn {a : Vec d} (ha : a ∈ cube d) : 0 ≤ (m : ℝ) ^ 2 * (2 * C₀) *
      ((logRatio p a + ε) * (2 * cut m (topVar p a) ^ 2 +
        2 * Real.exp 1 ^ (2 * m) * flag p a)) := by
    have t0 : 0 ≤ logRatio p a + ε := by linarith [h.lower a (h.cube_box ha)]
    have := flag_nonneg p a
    have := h.constant
    positivity
  obtain ⟨p1, p2, -⟩ := chord_points hz
  have n1 := hnn (openCube_subset_cube d p1)
  have n2 := hnn (openCube_subset_cube d p2)
  rw [mul_add]
  rcases le_total (topVar p z.2) (topVar p z.1) with hle | hle
  · linarith [key hz hle]
  · have := key hz' hle
    rw [show (cut m (topVar p z.1) - cut m (topVar p z.2)) ^ 2 =
      (cut m (topVar p z.2) - cut m (topVar p z.1)) ^ 2 by ring]
    linarith

/-- The second moment of the cut power costs at most a constant times `Δ`. -/
private theorem cut_moment (p₀ C₀ : ℝ) (m : ℕ) : ∃ ε₀ C : ℝ,
    0 < ε₀ ∧ 0 < C ∧ ∀ (d k : ℕ) (p : Vec d × Vec k → ℝ) (r ε : ℝ)
      (π : Measure (Vec d × Vec d)), Setup p₀ C₀ p r ε π → 0 < ε → ε ≤ ε₀ →
      (∫ x, cut m (topVar p x) ^ 2 ∂cubeProb d) ≤ C * Delta p := by
  by_cases hC₀ : 0 < C₀
  swap
  · exact ⟨1, 1, one_pos, one_pos, fun d k p r ε π h => absurd h.constant hC₀⟩
  obtain ⟨e₁, C₁, he₁, hC₁, hlogm⟩ := log_moment p₀ C₀
  obtain ⟨e₂, C₂, he₂, hC₂, htop⟩ := topVar_moment p₀ C₀ (4 * m)
  obtain ⟨e₃, C₃, he₃, hC₃, hfirst⟩ := base_first
  obtain ⟨e₄, C₄, he₄, hC₄, hexp⟩ := base_exp 0 le_rfl 2
  set a : ℝ := m ^ 2 * (2 * C₀) with ha
  have ha0 : 0 ≤ a := by positivity
  set E : ℝ := 2 * Real.exp 1 ^ (2 * m) with hE
  have hE0 : 0 < E := by positivity
  have hsmall : ∀ᶠ e in 𝓝[>] (0 : ℝ), C₁ * Lam e + 4 * C₀ * a * e < 1 / 8 := by
    have h1 : Tendsto (fun e : ℝ => C₁ * Lam e + 4 * C₀ * a * e) (𝓝[>] 0)
        (𝓝 (C₁ * Lam 0 + 4 * C₀ * a * 0)) :=
      ((Lam_tendsto le_rfl).const_mul _).add ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul _)
    rw [Lam_zero, mul_zero, mul_zero, add_zero] at h1
    exact h1.eventually_lt_const (by norm_num)
  obtain ⟨δ, hδ, hδ'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hsmall
  refine ⟨min (min e₁ e₂) (min (min e₃ e₄) (min δ 1)),
    4 * C₀ * a * (2 * (Real.sqrt C₄ * Real.sqrt C₂) + E * (1 + C₃)) + 1,
    lt_min (lt_min he₁ he₂) (lt_min (lt_min he₃ he₄) (lt_min hδ one_pos)), by positivity,
    fun d k p r ε π h h0 hle => ?_⟩
  have l1 : ε ≤ e₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have l2 : ε ≤ e₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have l3 : ε ≤ e₃ := hle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have l4 : ε ≤ e₄ := hle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have l5 : ε ≤ δ := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have l6 : ε ≤ 1 := hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hs : C₁ * Lam ε + 4 * C₀ * a * ε < 1 / 8 := hδ' ⟨h0, l5⟩
  have hLam0 := Lam_nonneg h0.le
  have hs1 : C₁ * Lam ε ≤ 1 / 8 := by
    have : 0 ≤ 4 * C₀ * a * ε := by positivity
    linarith
  have hs2 : 4 * C₀ * a * ε ≤ 1 / 8 := by
    have : 0 ≤ C₁ * Lam ε := by positivity
    linarith
  have hprof := h.profile
  obtain ⟨d0, d1, d2⟩ := hfirst d _ ε r hprof l3
  change 0 ≤ Delta p at d0
  change Delta p ≤ 2 * ε at d1
  change _ ≤ C₃ * Delta p at d2
  set u := logRatio p with hu
  set F : Vec d → ℝ := fun x => cut m (topVar p x) with hF
  set T : Vec d → ℝ := fun x => frobSq (matLog (cov (fiber p x))) with hT
  have huc : ContinuousOn u (cube d) := hprof.continuousOn_cube
  have hFc : ContinuousOn F (cube d) :=
    ((h.topVar_continuous.pow m).sub continuousOn_const).sup continuousOn_const
  have hTc : ContinuousOn T (cube d) := by
    simp only [hT, frobSq]
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (continuousOn_pi.mp (continuousOn_pi.mp h.log_continuous i) j).pow 2
  have hκc : ContinuousOn (flag p) (cube d) := continuousOn_const.inf hTc
  have hpc : ContinuousOn (fun x => max (u x) 0) (cube d) := huc.sup continuousOn_const
  have hT1 : (∫ x, T x ∂cubeProb d) ≤ 1 / 8 * Delta p := by
    have d3 := hlogm d k p r ε π h h0 l1 2 (Or.inl rfl)
    simp only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one] at d3
    rw [show (2 : ℝ) - 1 = 1 by norm_num, show 2 * (2 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
      Real.rpow_one, Real.rpow_natCast] at d3
    refine d3.trans ?_
    calc _ = C₁ * Lam ε * Delta p := by rw [Lam]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hs1 d0
  have hκT (x : Vec d) : flag p x ≤ T x := min_le_right _ _
  have hκ1 (x : Vec d) : flag p x ≤ 1 := min_le_left _ _
  set S := ∫ x, F x ^ 2 ∂cubeProb d with hS
  have hS0 : 0 ≤ S := integral_nonneg fun x => sq_nonneg _
  have iF := integrable_cube hFc
  have iF2 : Integrable (fun x => F x ^ 2) (cubeProb d) := integrable_cube (hFc.pow 2)
  have iκ := integrable_cube hκc
  have iκ2 : Integrable (fun x => flag p x ^ 2) (cubeProb d) := integrable_cube (hκc.pow 2)
  have iT := integrable_cube hTc
  have ip := integrable_cube hpc
  -- the mean of `F`
  have hmean : (∫ x, F x ∂cubeProb d) ^ 2 ≤ S / 4 := by
    have e1 : (∫ x, F x ∂cubeProb d) = ∫ x, F x * flag p x ∂cubeProb d := by
      refine integral_congr_ae ((ae_mem_cube d).mono fun x hx => ?_)
      by_cases hx' : Real.exp 1 < topVar p x
      · simp only [flag_eq_one h hx hx', mul_one]
      · simp only [hF, cut_eq_zero (h.topVar_nonneg hx) (not_lt.mp hx'), zero_mul]
    have e2 : (∫ x, flag p x ^ 2 ∂cubeProb d) ≤ 1 / 4 := by
      calc _ ≤ ∫ x, T x ∂cubeProb d := integral_mono iκ2 iT fun x => by
            have := flag_nonneg p x
            nlinarith [hκ1 x, hκT x]
        _ ≤ 1 / 8 * Delta p := hT1
        _ ≤ 1 / 4 := by linarith
    have e3 := integral_mul_le_of_sq iF2 iκ2 (integrable_cube (hFc.mul hκc))
      (Real.sqrt_nonneg S) (by norm_num : (0 : ℝ) ≤ 1 / 2) (Real.sq_sqrt hS0).ge
      (by norm_num; linarith)
    rw [← e1] at e3
    have e4 : 0 ≤ ∫ x, F x ∂cubeProb d := integral_nonneg fun x => cut_nonneg _ _
    calc _ ≤ (Real.sqrt S * (1 / 2)) ^ 2 := pow_le_pow_left₀ e4 e3 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hS0]; ring
  -- the variance
  have hvar : (∫ x, (F x - ∫ y, F y ∂cubeProb d) ^ 2 ∂cubeProb d) =
      S - (∫ x, F x ∂cubeProb d) ^ 2 := by
    set c := ∫ x, F x ∂cubeProb d with hc
    have i1 : Integrable (fun x => 2 * c * F x) (cubeProb d) := iF.const_mul _
    have i2 : Integrable (fun x => F x ^ 2 - 2 * c * F x) (cubeProb d) := iF2.sub i1
    have : (fun x => (F x - c) ^ 2) = fun x => F x ^ 2 - 2 * c * F x + c ^ 2 := by funext x; ring
    rw [this, integral_add i2 (integrable_const _), integral_sub iF2 i1, integral_const_mul,
      integral_const, probReal_univ, one_smul, ← hc]
    ring
  set G : Vec d → ℝ := fun x => (u x + ε) * (2 * F x ^ 2 + E * flag p x) with hG
  have hGc : ContinuousOn G (cube d) := (huc.add continuousOn_const).mul
    ((continuousOn_const.mul (hFc.pow 2)).add (continuousOn_const.mul hκc))
  have iG := integrable_cube hGc
  obtain ⟨j1, j2⟩ := h.integral_fst iG
  obtain ⟨j3, j4⟩ := h.integral_snd iG
  have hchord : (∫ z, (F z.1 - F z.2) ^ 2 ∂π) ≤ a * (2 * ∫ x, G x ∂cubeProb d) := by
    have i1 : Integrable (fun z : Vec d × Vec d => a * (G z.1 + G z.2)) π := (j1.add j3).const_mul a
    have := integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _) i1 (cut_chord h m)
    rw [integral_const_mul, integral_add j1 j3, j2, j4] at this
    refine this.trans (le_of_eq ?_)
    ring
  -- the integral of `G`
  have hGi : (∫ x, G x ∂cubeProb d) ≤ 2 * (ε * S) +
      (2 * (Real.sqrt C₄ * Real.sqrt C₂) + E * (1 + C₃)) * Delta p := by
    have i1 : Integrable (fun x => max (u x) 0 * F x ^ 2) (cubeProb d) :=
      integrable_cube (hpc.mul (hFc.pow 2))
    have hpt : ∀ᵐ x ∂cubeProb d, G x ≤
        2 * ε * F x ^ 2 + (2 * (max (u x) 0 * F x ^ 2) + E * (T x + max (u x) 0)) := by
      filter_upwards [ae_mem_cube d] with x hx
      have b1 := le_max_left (u x) 0
      have b2 := le_max_right (u x) 0
      have b3 := flag_nonneg p x
      have b4 : (u x + ε) * F x ^ 2 ≤ (max (u x) 0 + ε) * F x ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have b5 : (u x + ε) * flag p x ≤ T x + max (u x) 0 := by
        calc _ ≤ (max (u x) 0 + ε) * flag p x := mul_le_mul_of_nonneg_right (by linarith) b3
          _ = max (u x) 0 * flag p x + ε * flag p x := by ring
          _ ≤ max (u x) 0 * 1 + 1 * T x := add_le_add (mul_le_mul_of_nonneg_left (hκ1 x) b2)
              (mul_le_mul l6 (hκT x) b3 zero_le_one)
          _ = _ := by ring
      have b6 := mul_le_mul_of_nonneg_left b5 hE0.le
      simp only [hG]
      linarith
    have i2 : Integrable (fun x => T x + max (u x) 0) (cubeProb d) := iT.add ip
    have hmono := integral_mono_ae iG ((iF2.const_mul (2 * ε)).add
      ((i1.const_mul 2).add (i2.const_mul E))) hpt
    have hsum := integral_add_three (iF2.const_mul (2 * ε)) (i1.const_mul 2) (i2.const_mul E)
    have hmono' := hmono.trans_eq hsum
    rw [integral_const_mul, integral_const_mul, integral_const_mul, integral_add iT ip] at hmono'
    have c1 : (∫ x, max (u x) 0 * F x ^ 2 ∂cubeProb d) ≤
        Real.sqrt C₄ * Delta p * Real.sqrt C₂ := by
      refine integral_mul_le_of_sq (integrable_cube (hpc.pow 2)) (integrable_cube ((hFc.pow 2).pow 2))
        i1 (by positivity) (Real.sqrt_nonneg _) ?_ ?_
      · have := hexp d _ ε r hprof l4
        simp only [zero_mul, Real.exp_zero, mul_one] at this
        rw [mul_pow, Real.sq_sqrt hC₄.le]
        exact this
      · rw [Real.sq_sqrt hC₂.le]
        refine le_trans (integral_mono_ae (integrable_cube ((hFc.pow 2).pow 2))
          (integrable_cube (h.topVar_continuous.pow (4 * m))) ((ae_mem_cube d).mono fun x hx => ?_))
          (htop d k p r ε π h h0 l2)
        have hA := h.topVar_nonneg hx
        calc (F x ^ 2) ^ 2 = F x ^ 4 := by ring
          _ ≤ (topVar p x ^ m) ^ 4 := pow_le_pow_left₀ (cut_nonneg _ _) (cut_le hA) 4
          _ = _ := by rw [← pow_mul, mul_comm m 4]; rfl
    have c2 : (∫ x, max (u x) 0 ∂cubeProb d) ≤ C₃ * Delta p :=
      (integral_mono ip (integrable_cube huc.abs) fun x =>
        max_le (le_abs_self _) (abs_nonneg _)).trans d2
    have c3 : E * ((∫ x, T x ∂cubeProb d) + ∫ x, max (u x) 0 ∂cubeProb d) ≤
        E * (Delta p + C₃ * Delta p) :=
      mul_le_mul_of_nonneg_left (add_le_add (hT1.trans (by linarith)) c2) hE0.le
    calc _ ≤ _ := hmono'
      _ ≤ 2 * ε * S + (2 * (Real.sqrt C₄ * Delta p * Real.sqrt C₂) +
          E * (Delta p + C₃ * Delta p)) :=
        add_le_add le_rfl (add_le_add (mul_le_mul_of_nonneg_left c1 zero_le_two) c3)
      _ = _ := by ring
  have hpoin := h.poincare_bound hFc
  rw [hvar] at hpoin
  set B : ℝ := 2 * (Real.sqrt C₄ * Real.sqrt C₂) + E * (1 + C₃) with hB
  have hfin : S - S / 4 ≤ C₀ * (a * (2 * (2 * (ε * S) + B * Delta p))) := by
    refine (sub_le_sub_left hmean S).trans (hpoin.trans ?_)
    refine mul_le_mul_of_nonneg_left (hchord.trans ?_) hC₀.le
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hGi zero_le_two) ha0
  have hε : 4 * C₀ * a * ε * S ≤ 1 / 8 * S := mul_le_mul_of_nonneg_right hs2 hS0
  have hBΔ : 0 ≤ C₀ * a * B * Delta p := by positivity
  nlinarith

/-- Equation (5.5): the exceptional set costs at most a constant times `Δ`. -/
theorem bad_moment (p₀ C₀ h : ℝ) (q : ℕ) (hh : 0 ≤ h) : ∃ ε₀ C : ℝ,
    0 < ε₀ ∧ 0 < C ∧ ∀ (d k : ℕ) (p : Vec d × Vec k → ℝ) (r ε : ℝ)
      (π : Measure (Vec d × Vec d)), Setup p₀ C₀ p r ε π → 0 < ε → ε ≤ ε₀ →
      (∫ x in badSet p, (1 + topVar p x) ^ q * Real.exp (h * (logRatio p x + ε))
        ∂cubeProb d) ≤ C * Delta p := by
  obtain ⟨e₁, C₁, he₁, hC₁, hcut⟩ := cut_moment p₀ C₀ (q + 1)
  obtain ⟨e₂, C₂, he₂, hC₂, htop⟩ := topVar_moment p₀ C₀ (2 * q)
  obtain ⟨e₃, C₃, he₃, hC₃, hexp⟩ := base_exp (4 * h) (by positivity) 2
  obtain ⟨e₄, C₄, he₄, -, hfirst⟩ := base_first
  refine ⟨min (min e₁ e₂) (min e₃ (min e₄ 1)),
    Real.sqrt (2 ^ (2 * q) * (1 + C₂)) * Real.sqrt C₃ + 4 * 2 ^ q * Real.exp (2 * h) * C₁,
    lt_min (lt_min he₁ he₂) (lt_min he₃ (lt_min he₄ one_pos)), by positivity,
    fun d k p r ε π hS h0 hle => ?_⟩
  have l1 : ε ≤ e₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have l2 : ε ≤ e₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have l3 : ε ≤ e₃ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have l5 : ε ≤ min e₄ 1 := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  have l4 : ε ≤ e₄ := l5.trans (min_le_left _ _)
  have l6 : ε ≤ 1 := l5.trans (min_le_right _ _)
  have hprof := hS.profile
  have d0 : 0 ≤ Delta p := (hfirst d _ ε r hprof l4).1
  set u := logRatio p with hu
  have huc : ContinuousOn u (cube d) := hprof.continuousOn_cube
  have hAc := hS.topVar_continuous
  have hpc : ContinuousOn (fun x => max (u x) 0) (cube d) := huc.sup continuousOn_const
  set X : Vec d → ℝ := fun x => (1 + topVar p x) ^ q with hX
  set Y : Vec d → ℝ := fun x => max (u x) 0 * Real.exp (2 * h * max (u x) 0) with hY
  set F : Vec d → ℝ := fun x => cut (q + 1) (topVar p x) with hF
  have hXc : ContinuousOn X (cube d) := (continuousOn_const.add hAc).pow q
  have hYc : ContinuousOn Y (cube d) := hpc.mul (continuousOn_const.mul hpc).rexp
  have hFc : ContinuousOn F (cube d) :=
    ((hAc.pow _).sub continuousOn_const).sup continuousOn_const
  obtain ⟨b1, b2⟩ := hS.bad_indicator (g := fun x => (1 + topVar p x) ^ q * Real.exp (h * (u x + ε)))
    (hXc.mul (continuousOn_const.mul (huc.add continuousOn_const)).rexp)
  rw [← b2]
  have iXY : Integrable (fun x => X x * Y x) (cubeProb d) := integrable_cube (hXc.mul hYc)
  have iF2 : Integrable (fun x => F x ^ 2) (cubeProb d) := integrable_cube (hFc.pow 2)
  have hpt : ∀ᵐ x ∂cubeProb d, (badSet p).indicator
      (fun x => (1 + topVar p x) ^ q * Real.exp (h * (u x + ε))) x ≤
        X x * Y x + 4 * 2 ^ q * Real.exp (2 * h) * F x ^ 2 := by
    filter_upwards [ae_mem_cube d] with x hx
    have hA := hS.topVar_nonneg hx
    have n1 : 0 ≤ X x * Y x := by
      have := le_max_right (u x) 0
      simp only [hX, hY]; positivity
    have n2 : 0 ≤ 4 * 2 ^ q * Real.exp (2 * h) * F x ^ 2 := by positivity
    by_cases hxb : x ∈ badSet p
    swap
    · rw [indicator_of_notMem hxb]; positivity
    rw [indicator_of_mem hxb]
    by_cases hu1 : 1 < u x
    · refine le_trans ?_ (le_add_of_nonneg_right n2)
      have hm : max (u x) 0 = u x := max_eq_left (by linarith)
      simp only [hX, hY, hm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : Real.exp (h * (u x + ε)) ≤ Real.exp (2 * h * u x) :=
        Real.exp_le_exp.mpr (by nlinarith)
      calc _ ≤ 1 * Real.exp (2 * h * u x) := by rw [one_mul]; exact this
        _ ≤ _ := mul_le_mul_of_nonneg_right hu1.le (Real.exp_pos _).le
    · have hA2 : Real.exp 2 < topVar p x := hxb.resolve_right hu1
      have hA1 : 1 ≤ topVar p x := by linarith [Real.add_one_le_exp 2]
      refine le_trans ?_ (le_add_of_nonneg_left n1)
      have f1 : Real.exp (h * (u x + ε)) ≤ Real.exp (2 * h) :=
        Real.exp_le_exp.mpr (by nlinarith [not_lt.mp hu1])
      have f2 : (1 + topVar p x) ^ q ≤ 2 ^ q * (4 * F x ^ 2) := by
        calc (1 + topVar p x) ^ q ≤ (2 * topVar p x) ^ q :=
              pow_le_pow_left₀ (by linarith) (by linarith) q
          _ = 2 ^ q * topVar p x ^ q := mul_pow _ _ _
          _ ≤ 2 ^ q * topVar p x ^ (2 * (q + 1)) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA1 (by omega)) (by positivity)
          _ ≤ _ := mul_le_mul_of_nonneg_left (power_le_four (by omega) hA2) (by positivity)
      calc _ ≤ 2 ^ q * (4 * F x ^ 2) * Real.exp (2 * h) :=
            mul_le_mul f2 f1 (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
  have iR : Integrable (fun x => X x * Y x + 4 * 2 ^ q * Real.exp (2 * h) * F x ^ 2) (cubeProb d) :=
    iXY.add (iF2.const_mul _)
  refine (integral_mono_ae b1 iR hpt).trans ?_
  rw [integral_add iXY (iF2.const_mul _), integral_const_mul]
  have m1 : (∫ x, X x * Y x ∂cubeProb d) ≤
      Real.sqrt (2 ^ (2 * q) * (1 + C₂)) * (Real.sqrt C₃ * Delta p) := by
    refine integral_mul_le_of_sq (integrable_cube (hXc.pow 2)) (integrable_cube (hYc.pow 2)) iXY
      (Real.sqrt_nonneg _) (by positivity) ?_ ?_
    · rw [Real.sq_sqrt (by positivity)]
      have iA : Integrable (fun x => topVar p x ^ (2 * q)) (cubeProb d) :=
        integrable_cube (hAc.pow (2 * q))
      have i1 : Integrable (fun x => 2 ^ (2 * q) * (1 + topVar p x ^ (2 * q))) (cubeProb d) :=
        ((integrable_const (1 : ℝ)).add iA).const_mul _
      have hp1 : ∀ᵐ x ∂cubeProb d, X x ^ 2 ≤ 2 ^ (2 * q) * (1 + topVar p x ^ (2 * q)) := by
        filter_upwards [ae_mem_cube d] with x hx
        have hA := hS.topVar_nonneg hx
        have hle1 : 1 + topVar p x ≤ 2 * max 1 (topVar p x) := by
          linarith [le_max_left 1 (topVar p x), le_max_right 1 (topVar p x)]
        calc X x ^ 2 = (1 + topVar p x) ^ (2 * q) := by simp only [hX]; rw [← pow_mul, mul_comm q 2]
          _ ≤ (2 * max 1 (topVar p x)) ^ (2 * q) := pow_le_pow_left₀ (by linarith) hle1 _
          _ = 2 ^ (2 * q) * max 1 (topVar p x) ^ (2 * q) := mul_pow _ _ _
          _ ≤ _ := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rcases max_cases 1 (topVar p x) with ⟨hm, -⟩ | ⟨hm, -⟩
              · rw [hm, one_pow]; linarith [pow_nonneg hA (2 * q)]
              · rw [hm]; linarith
      refine (integral_mono_ae (integrable_cube (hXc.pow 2)) i1 hp1).trans ?_
      rw [integral_const_mul, integral_add (integrable_const _) iA, integral_const, probReal_univ,
        one_smul]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (htop d k p r ε π hS h0 l2)) (by positivity)
    · rw [mul_pow, Real.sq_sqrt hC₃.le]
      refine le_trans (le_of_eq ?_) (hexp d _ ε r hprof l3)
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hY]
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; push_cast; ring
  have m2 := mul_le_mul_of_nonneg_left (hcut d k p r ε π hS h0 l1)
    (by positivity : 0 ≤ 4 * 2 ^ q * Real.exp (2 * h))
  calc _ ≤ _ := add_le_add m1 m2
    _ = _ := by ring

end CubeMarginal
