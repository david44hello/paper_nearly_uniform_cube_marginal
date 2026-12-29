-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AlignDefs
public import CubeMarginal.Core.Projection
public import CubeMarginal.Core.MovingRegular

@[expose] public section
noncomputable section
open MeasureTheory Set Filter
open scoped ENNReal Topology Pointwise ContDiff

namespace CubeMarginal

section

open Matrix

variable {d m r₀ : ℕ}

set_option maxHeartbeats 1200000

private lemma bodyLocal_flat (A : Mat m) :
    sqNorm (flat A) = frobSq A := by
  calc
    sqNorm (flat A) = ∑ p : Fin m × Fin m, A p.1 p.2 ^ 2 :=
      finProdFinEquiv.symm.sum_comp (fun p : Fin m × Fin m => A p.1 p.2 ^ 2)
    _ = frobSq A := by rw [Fintype.sum_prod_type, frobSq]

private lemma bodyLocal_dot (A : Mat m) (v : Vec m) :
    quad A v = v ⬝ᵥ (A *ᵥ v) := by
  simp only [quad, dotProduct, Matrix.mulVec_apply_eq_sum, Finset.mul_sum, mul_assoc]

private lemma bodyLocal_nonneg {A : Mat m} (hA : A.PosDef) (v : Vec m) :
    0 ≤ quad A v := by
  have hs : star v = v := by
    funext i
    simp
  simpa only [bodyLocal_dot, hs] using hA.posSemidef.dotProduct_mulVec_nonneg v

private lemma bodyLocal_pos {A : Mat m} (hA : A.PosDef)
    {v : Vec m} (hv : v ≠ 0) : 0 < quad A v := by
  have hs : star v = v := by
    funext i
    simp
  simpa only [bodyLocal_dot, hs] using hA.dotProduct_mulVec_pos hv

private lemma bodyLocal_quad_sub (A B : Mat m) (v : Vec m) :
    quad (A - B) v = quad A v - quad B v := by
  simp only [bodyLocal_dot, Matrix.sub_mulVec, dotProduct_sub]

private lemma bodyLocal_quad_second (A B O : Mat m) (v : Vec m) :
    quad (A + B - (2 : ℝ) • O) v = quad A v + quad B v - 2 * quad O v := by
  simp only [bodyLocal_dot, Matrix.sub_mulVec, Matrix.add_mulVec,
    Matrix.smul_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]

private lemma bodyLocal_quad_scale (A : Mat m) (v : Vec m) (t : ℝ) :
    quad A (t • v) = t ^ 2 * quad A v := by
  simp only [bodyLocal_dot, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  ring

private lemma bodyLocal_sq_bound {n N : ℕ} {v : Vec n} {t : ℝ}
    (hn : n ≤ N) (h : ∀ i, |v i| ≤ t) :
    sqNorm v ≤ (N : ℝ) * t ^ 2 := by
  calc
    sqNorm v ≤ ∑ _i : Fin n, t ^ 2 := by
      unfold sqNorm
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = (n : ℝ) * t ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (sq_nonneg _)

-- Compare all directions on the compact unit sphere, then use homogeneity.
private lemma bodyLocal_quad_near {C : Vec d → Mat m} {x : Vec d}
    (hc : ContinuousAt C x) (hp : (C x).PosDef) :
    ∀ᶠ a in 𝓝 x, ∀ v : Vec m,
      (3 / 4 : ℝ) * quad (C x) v ≤ quad (C a) v ∧
      quad (C a) v ≤ (3 / 2 : ℝ) * quad (C x) v := by
  have hq : Continuous (fun p : Mat m × Vec m => quad p.1 p.2) := by
    simp only [bodyLocal_dot]
    exact continuous_snd.dotProduct (continuous_fst.matrix_mulVec continuous_snd)
  have hu : ∀ᶠ a in 𝓝 x, ∀ v ∈ Metric.sphere (0 : Vec m) 1,
      (3 / 4 : ℝ) * quad (C x) v < quad (C a) v ∧
      quad (C a) v < (3 / 2 : ℝ) * quad (C x) v := by
    apply (isCompact_sphere (0 : Vec m) 1).eventually_forall_of_forall_eventually
    intro v hv
    have hv0 : v ≠ 0 := by
      intro he
      subst v
      simp at hv
    have hpos := bodyLocal_pos hp hv0
    have hc' : ContinuousAt (fun z : Vec d × Vec m => C z.1) (x, v) :=
      hc.comp' (f := Prod.fst) (x := (x, v)) continuousAt_fst
    have h1 : ContinuousAt (fun z : Vec d × Vec m => quad (C z.1) z.2) (x, v) :=
      hq.continuousAt.comp' (hc'.prodMk continuousAt_snd)
    have h0 : ContinuousAt (fun z : Vec d × Vec m => quad (C x) z.2) (x, v) :=
      hq.continuousAt.comp'
        (f := fun z : Vec d × Vec m => (C x, z.2))
        (continuousAt_const.prodMk continuousAt_snd)
    refine ((h0.const_mul (3 / 4)).eventually_lt h1 ?_).and
      (h1.eventually_lt (h0.const_mul (3 / 2)) ?_)
    · change (3 / 4 : ℝ) * quad (C x) v < quad (C x) v
      linarith
    · change quad (C x) v < (3 / 2 : ℝ) * quad (C x) v
      linarith
  filter_upwards [hu] with a ha
  intro v
  by_cases hv : v = 0
  · simp [hv, quad]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  let w : Vec m := ‖v‖⁻¹ • v
  have hw : w ∈ Metric.sphere (0 : Vec m) 1 := by
    unfold w
    rw [Metric.mem_sphere, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
  have he (M : Mat m) : quad M v = ‖v‖ ^ 2 * quad M w := by
    calc
      quad M v = quad M (‖v‖ • w) := by
        rw [show ‖v‖ • w = v from smul_inv_smul₀ hn v]
      _ = _ := bodyLocal_quad_scale M w ‖v‖
  obtain ⟨h₁, h₂⟩ := ha w hw
  rw [he (C x), he (C a)]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁.le (sq_nonneg ‖v‖)]
  · linarith only [mul_le_mul_of_nonneg_left h₂.le (sq_nonneg ‖v‖)]

private lemma bodyLocal_near {r : ℝ} {F : Vec d → Set (Vec m)}
    (hr : 1 < r) (hF : MovingBody r F) {x : Vec d} (hx : x ∈ box d r) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ Metric.ball x δ, ∀ o ∈ Metric.ball x δ,
      volLog F o - volLog F a ≤ 1 ∧
      ∀ v, (1 / 2 : ℝ) * quad (cov (unif (F o))) v ≤ quad (cov (unif (F a))) v ∧
        quad (cov (unif (F a))) v ≤ (1 / 2 : ℝ)⁻¹ * quad (cov (unif (F o))) v := by
  have hb : IsOpen (box d r) := by
    have he : box d r = Metric.ball (0 : Vec d) r := by
      ext y
      simp only [box, mem_setOf_eq, mem_ball_zero_iff,
        pi_norm_lt_iff (zero_lt_one.trans hr), Real.norm_eq_abs]
    rw [he]
    exact Metric.isOpen_ball
  have hx' := hb.mem_nhds hx
  obtain ⟨hw, hs⟩ := moving_regular hr hF
  have hc : ContinuousOn (fun y => cov (unif (F y))) (box d r) := by
    apply hw.cov_continuous.congr
    intro y hy
    exact congrArg cov (hs y hy).2.2.symm
  have hf := moving_facts hr hF
  have hp := (hf.2.2.2.2.2 x hx).1
  have hq := bodyLocal_quad_near (hc.continuousAt hx') hp
  have hi : Ioo (volLog F x - 1 / 2) (volLog F x + 1 / 2) ∈ 𝓝 (volLog F x) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hl := (hf.2.1.continuousAt hx').eventually_mem hi
  obtain ⟨δ, hδ, hd⟩ := Metric.eventually_nhds_iff_ball.mp (hl.and hq)
  refine ⟨δ, hδ, ?_⟩
  intro a ha o ho
  obtain ⟨⟨hal, _⟩, ha'⟩ := hd a ha
  obtain ⟨⟨_, hou⟩, ho'⟩ := hd o ho
  constructor
  · linarith
  intro v
  obtain ⟨ha₁, ha₂⟩ := ha' v
  obtain ⟨ho₁, ho₂⟩ := ho' v
  rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
  constructor <;> linarith

private lemma bodyLocal_mid {S : Set (Vec d)} (hS : Convex ℝ S)
    {a b : Vec d} (ha : a ∈ S) (hb : b ∈ S) : mid (a, b) ∈ S := by
  change (1 / 2 : ℝ) • (a + b) ∈ S
  rw [smul_add]
  exact hS ha hb (by norm_num) (by norm_num) (by norm_num)

-- Use two inverse square roots so that the same trace estimate applies
-- to the first logarithmic difference and to the three midpoint traces.
open scoped MatrixOrder in
private lemma bodyLocal_factor {P : Mat m} (hP : P.PosDef) :
    ∃ S : Mat m, S * Sᵀ = P⁻¹ ∧ Sᵀ * P * S = 1 := by
  let S := CFC.sqrt P⁻¹
  have hS : S.PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg P⁻¹)
  have hSS : S * Sᵀ = P⁻¹ := by
    rw [hS.isHermitian.isSymm.eq]
    exact CFC.sqrt_mul_sqrt_self _ hP.inv.posSemidef.nonneg
  have he : S * (Sᵀ * P) = 1 := by
    rw [← Matrix.mul_assoc, hSS,
      Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP.det_pos.ne')]
  exact ⟨S, hSS, mul_eq_one_comm.mp he⟩

private lemma bodyLocal_entry (S D T : Mat m) (i j : Fin m) :
    (Sᵀ * D * T) i j =
      (S *ᵥ (Pi.single i 1 : Vec m)) ⬝ᵥ
        (D *ᵥ (T *ᵥ (Pi.single j 1 : Vec m))) := by
  calc
    (Sᵀ * D * T) i j =
        (Pi.single i 1 : Vec m) ⬝ᵥ
          ((Sᵀ * D * T) *ᵥ (Pi.single j 1 : Vec m)) := by
      rw [single_one_dotProduct, Matrix.mulVec_single_one] <;> rfl
    _ = _ := by
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma bodyLocal_column {S P O : Mat m}
    (hS : Sᵀ * P * S = 1)
    (hP : ∀ v, (1 / 2 : ℝ) * quad O v ≤ quad P v) (i : Fin m) :
    quad O (S *ᵥ (Pi.single i 1 : Vec m)) ≤ 2 := by
  have he : quad P (S *ᵥ (Pi.single i 1 : Vec m)) = 1 := by
    rw [bodyLocal_dot, ← bodyLocal_entry S P S i i, hS, Matrix.one_apply_eq]
  linarith only [hP (S *ᵥ (Pi.single i 1 : Vec m)), he]

private lemma bodyLocal_mixed {D O : Mat m} (hD : D.IsHermitian)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ v, |quad D v| ≤ t * quad O v)
    {u w : Vec m} (hu : quad O u ≤ 2) (hw : quad O w ≤ 2) :
    |u ⬝ᵥ (D *ᵥ w)| ≤ 2 * t := by
  have hsym := Matrix.dotProduct_transpose_mulVec D w u
  rw [hD.isSymm.eq] at hsym
  have hd : quad D (u + w) - quad D (u - w) = 4 * (u ⬝ᵥ (D *ᵥ w)) := by
    simp only [bodyLocal_dot, Matrix.mulVec_add, Matrix.mulVec_sub,
      add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, hsym]
    ring
  have ho : quad O (u + w) + quad O (u - w) =
      2 * (quad O u + quad O w) := by
    simp only [bodyLocal_dot, Matrix.mulVec_add, Matrix.mulVec_sub,
      add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
    ring
  have hk : t * (quad O (u + w) + quad O (u - w)) ≤ t * 8 :=
    mul_le_mul_of_nonneg_left (by linarith only [ho, hu, hw]) ht
  obtain ⟨hp₁, hp₂⟩ := abs_le.mp (h (u + w))
  obtain ⟨hm₁, hm₂⟩ := abs_le.mp (h (u - w))
  apply abs_le.mpr
  constructor <;> linarith only [hd, hk, hp₁, hp₂, hm₁, hm₂]

private lemma bodyLocal_frob (X : Mat m) :
    frobSq X = (X * Xᵀ).trace := by
  simp only [frobSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, pow_two]

-- The entrywise estimate costs a factor m², which is bounded in this theorem.
private lemma bodyLocal_trace (hm : m ≤ r₀) {P Q O D : Mat m}
    (hP : P.PosDef) (hQ : Q.PosDef) (hD : D.IsHermitian)
    (hPO : ∀ v, (1 / 2 : ℝ) * quad O v ≤ quad P v)
    (hQO : ∀ v, (1 / 2 : ℝ) * quad O v ≤ quad Q v)
    {t : ℝ} (ht : 0 ≤ t) (h : ∀ v, |quad D v| ≤ t * quad O v) :
    (P⁻¹ * D * Q⁻¹ * D).trace ≤ ((r₀ : ℝ) * (2 * t)) ^ 2 := by
  obtain ⟨S, hSS, hS⟩ := bodyLocal_factor hP
  obtain ⟨T, hTT, hT⟩ := bodyLocal_factor hQ
  have he : (P⁻¹ * D * Q⁻¹ * D).trace = frobSq (Sᵀ * D * T) := by
    rw [bodyLocal_frob, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hD.isSymm.eq, ← Matrix.mul_assoc Tᵀ D S,
      Matrix.trace_mul_cycle' (Sᵀ * D * T) (Tᵀ * D) S, ← hSS, ← hTT]
    simp only [Matrix.mul_assoc]
  rw [he]
  calc
    frobSq (Sᵀ * D * T) ≤ ∑ _i : Fin m, ∑ _j : Fin m, (2 * t) ^ 2 := by
      unfold frobSq
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [bodyLocal_entry, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (bodyLocal_mixed hD ht h
          (bodyLocal_column hS hPO i) (bodyLocal_column hT hQO j)) 2
    _ = ((m : ℝ) * (2 * t)) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) (by positivity)) 2

private lemma bodyLocal_scalar {a b o K γ : ℝ}
    (hK : 0 < K) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (ho : 0 ≤ o)
    (hs : |a + b - 2 * o| ≤ K * o * γ)
    (hd : (a - b) ^ 2 ≤ K * o ^ 2 * γ) :
    |a + b - 2 * o| ≤ (K + 1) * γ * o ∧
    |a - b| ≤ (K + 1) * Real.sqrt γ * o ∧
    |a - o| ≤ (K + 1) * Real.sqrt γ * o ∧
    |b - o| ≤ (K + 1) * Real.sqrt γ * o := by
  have hγs : γ ≤ Real.sqrt γ :=
    (Real.le_sqrt hγ hγ).mpr (by nlinarith)
  have hs' : |a + b - 2 * o| ≤ (K + 1) * γ * o := by
    refine hs.trans ?_
    linarith only [mul_nonneg hγ ho]
  have hd' : |a - b| ≤ (K + 1) * Real.sqrt γ * o := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    refine hd.trans ?_
    calc
      K * o ^ 2 * γ = K * (o ^ 2 * γ) := by ring
      _ ≤ (K + 1) ^ 2 * (o ^ 2 * γ) :=
        mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg K]) (by positivity)
      _ = _ := by
        simp only [mul_pow, Real.sq_sqrt hγ]
        ring
  have hs'' : |a + b - 2 * o| ≤ (K + 1) * Real.sqrt γ * o :=
    hs'.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hγs (by positivity)) ho)
  obtain ⟨hl, hu⟩ := abs_le.mp hs''
  obtain ⟨hl', hu'⟩ := abs_le.mp hd'
  refine ⟨hs', hd', ?_, ?_⟩ <;> apply abs_le.mpr <;>
    constructor <;> linarith only [hl, hu, hl', hu']

private lemma bodyLocal_logs (r₀ : ℕ) {K : ℝ} (hK : 0 < K) :
    ∃ L : ℝ, ∀ (m : ℕ), m ≤ r₀ → ∀ (A B O : Mat m) (γ : ℝ),
      A.PosDef → B.PosDef → O.PosDef → 0 ≤ γ → γ ≤ 1 →
      (∀ v, (1 / 2 : ℝ) * quad O v ≤ quad A v ∧
        quad A v ≤ (1 / 2 : ℝ)⁻¹ * quad O v) →
      (∀ v, (1 / 2 : ℝ) * quad O v ≤ quad B v ∧
        quad B v ≤ (1 / 2 : ℝ)⁻¹ * quad O v) →
      (∀ v, |quad A v + quad B v - 2 * quad O v| ≤ K * quad O v * γ ∧
        (quad A v - quad B v) ^ 2 ≤ K * quad O v ^ 2 * γ) →
      frobSq (matLog A - matLog B) ≤ L * γ ∧
      Real.sqrt (frobSq (matLog A + matLog B - (2 : ℝ) • matLog O)) ≤ L * γ := by
  obtain ⟨C, hC, hsecond⟩ := frobSq_log_second_le
  let R := (r₀ : ℝ) * (2 * (K + 1))
  let J := C * (1 / 2 : ℝ)⁻¹ ^ 4 * (R + R ^ 2)
  have hR : 0 ≤ R := by
    unfold R
    positivity
  refine ⟨max (R ^ 2) J, ?_⟩
  intro m hm A B O γ hA hB hO hγ hγ₁ ha hb h
  have hq (v : Vec m) := bodyLocal_scalar hK hγ hγ₁ (bodyLocal_nonneg hO v)
    (h v).1 (h v).2
  have hoo (v : Vec m) : (1 / 2 : ℝ) * quad O v ≤ quad O v := by
    linarith [bodyLocal_nonneg hO v]
  have htrace (P Q D : Mat m) (hp : P.PosDef) (hq' : Q.PosDef)
      (hd : D.IsHermitian)
      (hp' : ∀ v, (1 / 2 : ℝ) * quad O v ≤ quad P v)
      (hq'' : ∀ v, (1 / 2 : ℝ) * quad O v ≤ quad Q v)
      (hd' : ∀ v, |quad D v| ≤ (K + 1) * Real.sqrt γ * quad O v) :
      (P⁻¹ * D * Q⁻¹ * D).trace ≤ R ^ 2 * γ := by
    refine (bodyLocal_trace hm hp hq' hd hp' hq''
      (t := (K + 1) * Real.sqrt γ) (by positivity) hd').trans_eq ?_
    calc
      ((r₀ : ℝ) * (2 * ((K + 1) * Real.sqrt γ))) ^ 2 =
          (R * Real.sqrt γ) ^ 2 := by
        unfold R
        ring
      _ = R ^ 2 * γ := by rw [mul_pow, Real.sq_sqrt hγ]
  have hab : (A⁻¹ * (A - B) * B⁻¹ * (A - B)).trace ≤ R ^ 2 * γ := by
    apply htrace A B (A - B) hA hB (hA.isHermitian.sub hB.isHermitian)
      (fun v => (ha v).1) (fun v => (hb v).1)
    intro v
    rw [bodyLocal_quad_sub]
    exact (hq v).2.1
  have hao : (O⁻¹ * (A - O) * O⁻¹ * (A - O)).trace ≤ R ^ 2 * γ := by
    apply htrace O O (A - O) hO hO (hA.isHermitian.sub hO.isHermitian) hoo hoo
    intro v
    rw [bodyLocal_quad_sub]
    exact (hq v).2.2.1
  have hbo : (O⁻¹ * (B - O) * O⁻¹ * (B - O)).trace ≤ R ^ 2 * γ := by
    apply htrace O O (B - O) hO hO (hB.isHermitian.sub hO.isHermitian) hoo hoo
    intro v
    rw [bodyLocal_quad_sub]
    exact (hq v).2.2.2
  have hsum : (O⁻¹ * (A + B - (2 : ℝ) • O) * O⁻¹ *
      (A + B - (2 : ℝ) • O)).trace ≤ (R * γ) ^ 2 := by
    have hd : (A + B - (2 : ℝ) • O).IsHermitian :=
      (hA.isHermitian.add hB.isHermitian).sub
        (hO.isHermitian.smul (IsSelfAdjoint.all (2 : ℝ)))
    have hd' (v : Vec m) :
        |quad (A + B - (2 : ℝ) • O) v| ≤ (K + 1) * γ * quad O v := by
      rw [bodyLocal_quad_second]
      exact (hq v).1
    refine (bodyLocal_trace hm hO hO hd hoo hoo
      (t := (K + 1) * γ) (by positivity) hd').trans_eq ?_
    unfold R
    ring
  have h₂ := hsecond m A B O (1 / 2) (R * γ) (R ^ 2 * γ)
    hA hB hO (by norm_num) (by norm_num) (by positivity) (by positivity)
    ha hb hsum hao hbo
  constructor
  · exact (frobSq_log_sub_le hA hB).trans
      (hab.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hγ))
  · calc
      Real.sqrt (frobSq (matLog A + matLog B - (2 : ℝ) • matLog O)) ≤
          C * (1 / 2 : ℝ)⁻¹ ^ 4 * (R * γ + R ^ 2 * γ) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, h₂⟩
      _ = J * γ := by
        unfold J
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hγ

-- Polynomial integrands are integrable against the uniform density.
private lemma bodyLocal_average {B : Set (Vec m)} (hB : ConvexBody B)
    {ι : Type} [Fintype ι] (f : ι → Vec m → ℝ)
    (hf : ∀ i, Continuous (f i)) :
    (∫ y, (∑ i, f i y) * unif B y) = ∑ i, ∫ y, f i y * unif B y := by
  simp_rw [Finset.sum_mul]
  refine integral_finsetSum (f := fun i y => f i y * unif B y) Finset.univ ?_
  intro i _
  have he : (fun y => f i y * unif B y) =
      B.indicator (fun y => f i y * (volume.real B)⁻¹) := by
    funext y
    by_cases hy : y ∈ B <;> simp [unif, hy]
  rw [he, integrable_indicator_iff hB.compact.measurableSet]
  exact ((hf i).mul continuous_const).continuousOn.integrableOn_compact hB.compact

private lemma bodyLocal_two {B : Set (Vec m)} (hB : ConvexBody B) (v : Vec m) :
    dirMoment B v 2 = quad (cov (unif B)) v := by
  let f : Fin m × Fin m → Vec m → ℝ := fun p y =>
    (v p.1 * v p.2) *
      ((y p.1 - mean (unif B) p.1) * (y p.2 - mean (unif B) p.2))
  have hf : ∀ p, Continuous (f p) := by
    intro p
    unfold f
    fun_prop
  have he (y : Vec m) :
      (∑ i, v i * (y i - mean (unif B) i)) ^ 2 = ∑ p, f p y := by
    rw [pow_two, Fintype.sum_mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    dsimp only [f]
    ring
  unfold dirMoment
  simp_rw [he]
  rw [bodyLocal_average hB f hf, Fintype.sum_prod_type]
  unfold quad
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only [f]
  simp_rw [mul_assoc (v i * v j)]
  rw [integral_const_mul]
  change (v i * v j) * cov (unif B) i j = v i * cov (unif B) i j * v j
  ring

private lemma bodyLocal_single (i j : Fin m) :
    |(Pi.single i 1 : Vec m) j| ≤ 1 := by
  by_cases h : j = i
  · subst j
    simp
  · rw [Pi.single_eq_of_ne h]
    norm_num

private lemma bodyLocal_sum_four {a b c d : ℝ}
    (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) (hd : |d| ≤ 1) :
    |a + b + c + d| ≤ 4 := by
  have h₁ := abs_add_le a b
  have h₂ := abs_add_le (a + b) c
  have h₃ := abs_add_le (a + b + c) d
  linarith

-- The two opposite choices of all four signs give equal summands.
-- Fixing the first sign leaves eight terms and the coefficient 192.
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 4000 in
private lemma bodyLocal_polar (z : Vec 4) (s : Bool → ℝ)
    (ht : s true = 1) (hf : s false = -1) :
    192 * (∏ j : Fin 4, z j) =
      ∑ b : Bool × Bool × Bool,
        (s b.1 * s b.2.1 * s b.2.2) *
          (z 0 + s b.1 * z 1 + s b.2.1 * z 2 + s b.2.2 * z 3) ^ 4 := by
  simp only [Fin.prod_univ_four, Fintype.sum_prod_type, Fintype.sum_bool, ht, hf]
  ring

private lemma bodyLocal_tests (p : Fin (m ^ 4)) :
    ∃ (w : Bool × Bool × Bool → Vec m) (k : Bool × Bool × Bool → ℝ),
      (∀ b, |k b| = 1) ∧ (∀ b j, |w b j| ≤ 4) ∧
      ∀ B : Set (Vec m), ConvexBody B →
        192 * fourth B p = ∑ b, k b * dirMoment B (w b) 4 := by
  let s : Bool → ℝ := fun b => if b then 1 else -1
  let i : Fin 4 → Fin m := finFunctionFinEquiv.symm p
  let e : Fin 4 → Vec m := fun j => Pi.single (i j) 1
  let w : Bool × Bool × Bool → Vec m := fun b =>
    e 0 + s b.1 • e 1 + s b.2.1 • e 2 + s b.2.2 • e 3
  let k : Bool × Bool × Bool → ℝ := fun b => s b.1 * s b.2.1 * s b.2.2
  have hs (b : Bool) : |s b| = 1 := by
    cases b <;> norm_num [s]
  refine ⟨w, k, ?_, ?_, ?_⟩
  · intro b
    simp only [k, abs_mul, hs, one_mul]
  · intro b j
    have he (a : Fin 4) : |e a j| ≤ 1 := bodyLocal_single (i a) j
    have hse (t : Bool) (a : Fin 4) : |(s t • e a) j| ≤ 1 := by
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, hs, one_mul]
      exact he a
    simp only [w, Pi.add_apply]
    exact bodyLocal_sum_four (he 0) (hse b.1 1) (hse b.2.1 2) (hse b.2.2 3)
  · intro B hB
    let f : Bool × Bool × Bool → Vec m → ℝ := fun b y =>
      k b * (w b ⬝ᵥ (y - mean (unif B))) ^ 4
    have hf : ∀ b, Continuous (f b) := by
      intro b
      simp only [f, dotProduct, Pi.sub_apply]
      fun_prop
    have hw (b : Bool × Bool × Bool) (z : Vec m) :
        w b ⬝ᵥ z =
          z (i 0) + s b.1 * z (i 1) + s b.2.1 * z (i 2) + s b.2.2 * z (i 3) := by
      simp only [w, e, add_dotProduct, smul_dotProduct,
        single_one_dotProduct, smul_eq_mul]
    have he (y : Vec m) :
        192 * (∏ j : Fin 4, (y (i j) - mean (unif B) (i j))) =
          ∑ b, f b y := by
      let z : Vec m := y - mean (unif B)
      change 192 * (∏ j : Fin 4, z (i j)) = ∑ b, k b * (w b ⬝ᵥ z) ^ 4
      simp_rw [hw]
      exact bodyLocal_polar (fun j => z (i j)) s rfl rfl
    calc
      192 * fourth B p = ∫ y, (∑ b, f b y) * unif B y := by
        unfold fourth
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        change 192 * ((∏ j : Fin 4, (y (i j) - mean (unif B) (i j))) *
          unif B y) = (∑ b, f b y) * unif B y
        rw [← mul_assoc, he y]
      _ = ∑ b, ∫ y, f b y * unif B y := bodyLocal_average hB f hf
      _ = ∑ b, k b * dirMoment B (w b) 4 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [dirMoment, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        exact mul_assoc _ _ _

private lemma bodyLocal_four {A B O : Set (Vec m)}
    (hA : ConvexBody A) (hB : ConvexBody B) (hO : ConvexBody O)
    {W : ℝ} (hW : 0 ≤ W)
    (h : ∀ v : Vec m, (∀ i, |v i| ≤ 4) →
      |dirMoment A v 4 + dirMoment B v 4 - 2 * dirMoment O v 4| ≤ W)
    (p : Fin (m ^ 4)) :
    |fourth A p + fourth B p - 2 * fourth O p| ≤ W := by
  obtain ⟨w, k, hk, hw, hf⟩ := bodyLocal_tests p
  have he : 192 * (fourth A p + fourth B p - 2 * fourth O p) =
      ∑ b, k b * (dirMoment A (w b) 4 + dirMoment B (w b) 4 -
        2 * dirMoment O (w b) 4) := by
    rw [mul_sub, mul_add, mul_left_comm (192 : ℝ) (2 : ℝ),
      hf A hA, hf B hB, hf O hO, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  have hh : |192 * (fourth A p + fourth B p - 2 * fourth O p)| ≤ 8 * W := by
    rw [he]
    calc
      _ ≤ ∑ _b : Bool × Bool × Bool, W := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun b _ => ?_)
        rw [abs_mul, hk, one_mul]
        exact h (w b) (hw b)
      _ = 8 * W := by
        simp only [Fintype.sum_prod_type, Fintype.sum_bool]
        ring
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 192)] at hh
  linarith only [hh, hW]

private lemma bodyLocal_sigma {q T : ℝ} (hq : 0 ≤ q) (hT : 1 ≤ T)
    (h : q ≤ T) :
    Real.sqrt q ≤ T ^ 2 ∧ Real.sqrt q ^ 4 ≤ T ^ 2 := by
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hT₂ : T ≤ T ^ 2 := by nlinarith
  constructor
  · exact (Real.sqrt_le_iff.mpr ⟨hT₀, h.trans hT₂⟩).trans hT₂
  · calc
      Real.sqrt q ^ 4 = (Real.sqrt q ^ 2) ^ 2 := by ring
      _ = q ^ 2 := by rw [Real.sq_sqrt hq]
      _ ≤ _ := pow_le_pow_left₀ hq h 2

private lemma bodyLocal_vec {F : Vec d → Set (Vec m)} {a b o : Vec d}
    {K γ : ℝ} (hm : m ≤ r₀) (hK : 0 < K) (hγ : 0 ≤ γ)
    (ha : ConvexBody (F a)) (hb : ConvexBody (F b)) (ho : ConvexBody (F o))
    (hp : (cov (unif (F o))).PosDef)
    (hmean : ∀ v : Vec m,
      |∑ i, v i * (mean (unif (F a)) i + mean (unif (F b)) i -
        2 * mean (unif (F o)) i)| ≤
        K * Real.sqrt (quad (cov (unif (F o))) v) * γ)
    (hfour : ∀ v : Vec m,
      |dirMoment (F a) v 4 + dirMoment (F b) v 4 - 2 * dirMoment (F o) v 4| ≤
        K * Real.sqrt (quad (cov (unif (F o))) v) ^ 4 * γ) :
    eLen (secVec True F a + secVec True F b - (2 : ℝ) • secVec True F o) ≤
      Real.sqrt ((r₀ + r₀ ^ 4 : ℕ) : ℝ) * K * (16 * (r₀ : ℝ) + 1) ^ 2 *
        Real.exp (2 * eLen (secLog F o)) * γ := by
  let O := cov (unif (F o))
  let L := eLen (secLog F o)
  let T := Real.exp L * (16 * (r₀ : ℝ) + 1)
  let W := K * T ^ 2 * γ
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hW : 0 ≤ W := by
    unfold W
    positivity
  have hr₀ : (0 : ℝ) ≤ (r₀ : ℝ) := by positivity
  have hT : 1 ≤ T :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_exp hL) (by linarith)
  have hlog : frobSq (matLog O) ≤ L ^ 2 := by
    have hn : 0 ≤ frobSq (matLog O) := by
      unfold frobSq
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    change frobSq (matLog O) ≤ Real.sqrt (sqNorm (flat (matLog O))) ^ 2
    rw [bodyLocal_flat, Real.sq_sqrt hn]
  have hq := quad_le_exp hp hL hlog
  have hs (v : Vec m) (hv : ∀ i, |v i| ≤ 4) :
      Real.sqrt (quad O v) ≤ T ^ 2 ∧ Real.sqrt (quad O v) ^ 4 ≤ T ^ 2 := by
    apply bodyLocal_sigma (bodyLocal_nonneg hp v) hT
    have hv' : sqNorm v ≤ 16 * (r₀ : ℝ) + 1 := by
      refine (bodyLocal_sq_bound hm hv).trans ?_
      linarith
    exact (hq v).trans (mul_le_mul_of_nonneg_left hv' (Real.exp_pos L).le)
  have hw (z : ℝ) (hz : z ≤ T ^ 2) : K * z * γ ≤ W :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz hK.le) hγ
  have hmeans (i : Fin m) :
      |secMean F a i + secMean F b i - 2 * secMean F o i| ≤ W := by
    have hv : ∀ j, |(Pi.single i 1 : Vec m) j| ≤ 4 := by
      intro j
      exact (bodyLocal_single i j).trans (by norm_num)
    have h := (hmean (Pi.single i 1)).trans (hw _ (hs _ hv).1)
    change |(Pi.single i 1 : Vec m) ⬝ᵥ
      (fun j => secMean F a j + secMean F b j - 2 * secMean F o j)| ≤ W at h
    rw [single_one_dotProduct] at h
    exact h
  have hfourth : ∀ p, |fourth (F a) p + fourth (F b) p - 2 * fourth (F o) p| ≤ W :=
    bodyLocal_four ha hb ho hW fun v hv => (hfour v).trans (hw _ (hs v hv).2)
  have hentry (p : Fin (m + m ^ 4)) :
      |(secVec True F a + secVec True F b - (2 : ℝ) • secVec True F o) p| ≤ W := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_) p
    · simpa [secVec, Fin.append_left, Pi.smul_apply, smul_eq_mul] using hmeans i
    · simpa [secVec, Fin.append_right, Pi.smul_apply, smul_eq_mul] using hfourth i
  have hdim : m + m ^ 4 ≤ r₀ + r₀ ^ 4 :=
    Nat.add_le_add hm (Nat.pow_le_pow_left hm 4)
  calc
    eLen (secVec True F a + secVec True F b - (2 : ℝ) • secVec True F o) ≤
        Real.sqrt ((r₀ + r₀ ^ 4 : ℕ) : ℝ) * W := by
      unfold eLen
      apply Real.sqrt_le_iff.mpr
      refine ⟨mul_nonneg (Real.sqrt_nonneg _) hW, ?_⟩
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact bodyLocal_sq_bound hdim hentry
    _ = _ := by
      dsimp only [W, T, L]
      rw [two_mul (eLen (secLog F o)), Real.exp_add]
      ring

private lemma bodyLocal_quad_four {A O : Mat m} (hO : O.PosDef)
    (h : ∀ v, (1 / 2 : ℝ) * quad O v ≤ quad A v ∧
      quad A v ≤ (1 / 2 : ℝ)⁻¹ * quad O v) (v : Vec m) :
    quad A v ≤ 4 * quad O v := by
  have hu := (h v).2
  rw [show (1 / 2 : ℝ)⁻¹ = 2 by norm_num] at hu
  linarith [bodyLocal_nonneg hO v]

private lemma bodyLocal_inclusion {r : ℝ} {F : Vec d → Set (Vec m)}
    (hF : MovingBody r F) {a b : Vec d}
    (ha : a ∈ box d r) (hb : b ∈ box d r) :
    ∀ y ∈ F a, ∀ z ∈ F b, (1 / 2 : ℝ) • (y + z) ∈ F (mid (a, b)) := by
  intro y hy z hz
  have h := hF.moving a ha b hb (1 / 2) ⟨by norm_num, by norm_num⟩ y hy z hz
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  simpa only [mid, smul_add] using h

end

set_option maxHeartbeats 1600000 in
/-- Moving convex bodies of bounded dimension: the bounds of Section 9 for short chords. -/
theorem body_local (r₀ : ℕ) : ∃ c : ℝ, 0 < c ∧
    ∀ (d m : ℕ) (r : ℝ) (F : Vec d → Set (Vec m)), m ≤ r₀ → 1 < r → MovingBody r F →
      ∀ x ∈ box d r, ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ box d r, ∀ b ∈ box d r,
        ‖a - x‖ < δ → ‖b - x‖ < δ →
          sqNorm (secLog F a - secLog F b) ≤ c * midGap (volLog F) a b ∧
          eLen (secLog F a + secLog F b - (2 : ℝ) • secLog F (mid (a, b))) ≤
            c * midGap (volLog F) a b ∧
          eLen (secVec True F a + secVec True F b - (2 : ℝ) • secVec True F (mid (a, b))) ≤
            c * Real.exp (c * eLen (secLog F (mid (a, b)))) * midGap (volLog F) a b := by
  obtain ⟨K, hK, hproj⟩ := projection_compare r₀
  obtain ⟨L, hlogs⟩ := bodyLocal_logs r₀ hK
  let G := Real.sqrt ((r₀ + r₀ ^ 4 : ℕ) : ℝ) * K * (16 * (r₀ : ℝ) + 1) ^ 2
  let c := max 2 (max L G)
  have hc₂ : 2 ≤ c := le_max_left _ _
  have hc : 0 < c := lt_of_lt_of_le (by norm_num) hc₂
  have hcL : L ≤ c := (le_max_left L G).trans (le_max_right _ _)
  have hcG : G ≤ c := (le_max_right L G).trans (le_max_right _ _)
  refine ⟨c, hc, ?_⟩
  intro d m r F hm hr hF x hx
  obtain ⟨δ, hδ, hnear⟩ := bodyLocal_near hr hF hx
  refine ⟨δ, hδ, ?_⟩
  intro a ha b hb hax hbx
  let o := mid (a, b)
  let γ := midGap (volLog F) a b
  let A := cov (unif (F a))
  let B := cov (unif (F b))
  let O := cov (unif (F o))
  have hf := moving_facts hr hF
  have ho : o ∈ box d r := bodyLocal_mid hf.1.1 ha hb
  have ha' : a ∈ Metric.ball x δ := by
    rwa [Metric.mem_ball, dist_eq_norm]
  have hb' : b ∈ Metric.ball x δ := by
    rwa [Metric.mem_ball, dist_eq_norm]
  have ho' : o ∈ Metric.ball x δ := bodyLocal_mid (convex_ball x δ) ha' hb'
  obtain ⟨hla, hao⟩ := hnear a ha' o ho'
  obtain ⟨hlb, hbo⟩ := hnear b hb' o ho'
  have hγ₁ : γ ≤ 1 := by
    change volLog F o - (volLog F a + volLog F b) / 2 ≤ 1
    linarith only [hla, hlb]
  have hA : A.PosDef := (hf.2.2.2.2.2 a ha).1
  have hB : B.PosDef := (hf.2.2.2.2.2 b hb).1
  have hO : O.PosDef := (hf.2.2.2.2.2 o ho).1
  have hFa := hF.body a ha
  have hFb := hF.body b hb
  have hFo := hF.body o ho
  have hp := hproj m hm (F a) (F b) (F o) hFa hFb hFo
    (bodyLocal_inclusion hF ha hb) γ rfl hγ₁
  have htest (v : Vec m) := hp v (Real.sqrt (quad O v)) rfl
    (bodyLocal_quad_four hO hao v) (bodyLocal_quad_four hO hbo v)
  have hγ : 0 ≤ γ := (htest 0).1
  have hquad (v : Vec m) :
      |quad A v + quad B v - 2 * quad O v| ≤ K * quad O v * γ ∧
      (quad A v - quad B v) ^ 2 ≤ K * quad O v ^ 2 * γ := by
    have h := (htest v).2.2 2 (Or.inl rfl)
    rw [bodyLocal_two hFa v, bodyLocal_two hFb v, bodyLocal_two hFo v] at h
    have hq := bodyLocal_nonneg hO v
    have he : Real.sqrt (quad O v) ^ (2 * 2 : ℕ) = quad O v ^ 2 := by
      rw [pow_mul, Real.sq_sqrt hq]
    rw [he, Real.sq_sqrt hq] at h
    exact h
  obtain ⟨h₁, h₂⟩ := hlogs m hm A B O γ hA hB hO hγ hγ₁ hao hbo hquad
  have h₃ := bodyLocal_vec (F := F) (a := a) (b := b) (o := o)
    hm hK hγ hFa hFb hFo hO
    (fun v => (htest v).2.1)
    (fun v => ((htest v).2.2 4 (Or.inr rfl)).1)
  refine ⟨?_, ?_, ?_⟩
  · change sqNorm (flat (matLog A - matLog B)) ≤ c * γ
    rw [bodyLocal_flat]
    exact h₁.trans (mul_le_mul_of_nonneg_right hcL hγ)
  · change Real.sqrt (sqNorm (flat (matLog A + matLog B -
        (2 : ℝ) • matLog O))) ≤ c * γ
    rw [bodyLocal_flat]
    exact h₂.trans (mul_le_mul_of_nonneg_right hcL hγ)
  · have hlen : 0 ≤ eLen (secLog F o) := Real.sqrt_nonneg _
    have hexp : Real.exp (2 * eLen (secLog F o)) ≤
        Real.exp (c * eLen (secLog F o)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc₂ hlen)
    calc
      eLen (secVec True F a + secVec True F b - (2 : ℝ) • secVec True F o) ≤
          G * Real.exp (2 * eLen (secLog F o)) * γ := h₃
      _ ≤ c * Real.exp (c * eLen (secLog F o)) * γ :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul hcG hexp (Real.exp_pos _).le hc.le) hγ

end CubeMarginal
