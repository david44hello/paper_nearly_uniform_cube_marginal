-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Core.FiberMarginal
public import CubeMarginal.Core.FiberLaw
public import CubeMarginal.Core.FiberContinuity
public import CubeMarginal.Core.LossFinite
public import CubeMarginal.Core.LossIdentity
public import CubeMarginal.Core.LossZero
public import CubeMarginal.Core.DensityTools
public import CubeMarginal.Core.MainTools
public import CubeMarginal.Core.CubeTools
public import Mathlib.Probability.Independence.CharacteristicFunction

@[expose] public section
noncomputable section
open MeasureTheory Set

namespace CubeMarginal

variable {d k : ℕ} {p : Vec d × Vec k → ℝ}

open Filter
open scoped ENNReal Topology

/-! ### The perturbation factor `(1 + a/2)₊²`

It is log-concave after a concave function and equals `1 + a + a²/4` up to third order. -/

private def rigidShear_phi (a : ℝ) : ℝ := max 0 (1 + a / 2) ^ 2

private lemma rigidShear_phi_cont : Continuous rigidShear_phi := by
  unfold rigidShear_phi; fun_prop

private lemma rigidShear_phi_nonneg (a : ℝ) : 0 ≤ rigidShear_phi a := sq_nonneg _

private lemma rigidShear_phi_first (a : ℝ) : |rigidShear_phi a - 1 - a| ≤ a ^ 2 := by
  unfold rigidShear_phi
  rcases le_total 0 (1 + a / 2) with h | h
  · rw [max_eq_right h, abs_le]
    constructor <;> nlinarith [sq_nonneg a]
  · rw [max_eq_left h, abs_le]
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg (a + 1)]

private lemma rigidShear_phi_second (a : ℝ) :
    |rigidShear_phi a - 1 - a - a ^ 2 / 4| ≤ |a| * a ^ 2 := by
  unfold rigidShear_phi
  rcases le_total 0 (1 + a / 2) with h | h
  · rw [max_eq_right h, show (1 + a / 2) ^ 2 - 1 - a - a ^ 2 / 4 = 0 by ring, abs_zero]
    positivity
  · have ha : a ≤ -2 := by linarith
    have h3 : 0 ≤ (-a - 2) * a ^ 2 := mul_nonneg (by linarith) (sq_nonneg a)
    rw [max_eq_left h, abs_of_nonpos (by linarith : a ≤ 0), abs_le]
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg (1 + a / 2)]

private lemma rigidShear_phi_concave {a b c t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (h : (1 - t) * a + t * b ≤ c) :
    rigidShear_phi a ^ (1 - t) * rigidShear_phi b ^ t ≤ rigidShear_phi c := by
  unfold rigidShear_phi
  have h1' : 0 < 1 - t := by linarith
  have hA : 0 ≤ max 0 (1 + a / 2) := le_max_left _ _
  have hB : 0 ≤ max 0 (1 + b / 2) := le_max_left _ _
  rw [← Real.rpow_pow_comm hA, ← Real.rpow_pow_comm hB, ← mul_pow]
  refine pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hA _) (Real.rpow_nonneg hB _)) ?_ 2
  rcases le_total (1 + a / 2) 0 with ha | ha
  · rw [max_eq_left ha, Real.zero_rpow h1'.ne', zero_mul]
    exact le_max_left _ _
  rcases le_total (1 + b / 2) 0 with hb | hb
  · rw [max_eq_left hb, Real.zero_rpow h0.ne', mul_zero]
    exact le_max_left _ _
  rw [max_eq_right ha, max_eq_right hb]
  refine (Real.geom_mean_le_arith_mean2_weighted h1'.le h0.le ha hb (by ring)).trans ?_
  refine le_trans ?_ (le_max_right _ _)
  linarith

/-! ### Limits of the perturbed inequality -/

private lemma rigidShear_log_tendsto {J : ℝ → ℝ} {α K : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (h : ∀ s : ℝ, 0 < s → |J s - 1 - s ^ n * α| ≤ K * s ^ (n + 1)) :
    Tendsto (fun s => Real.log (J s) / s ^ n) (𝓝[>] 0) (𝓝 α) ∧
      ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < J s := by
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  have hg : Tendsto (fun s => (J s - 1) / s ^ n) (𝓝[>] 0) (𝓝 α) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hK : Tendsto (fun s : ℝ => K * s) (𝓝[>] 0) (𝓝 0) := by
      simpa using hid.const_mul K
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hK
    filter_upwards [hpos] with s hs
    have hsn : 0 < s ^ n := pow_pos hs n
    have he : (J s - 1) / s ^ n - α = (J s - 1 - s ^ n * α) / s ^ n := by
      rw [sub_div (J s - 1), mul_div_cancel_left₀ _ hsn.ne']
    rw [he, Real.norm_eq_abs, abs_div, abs_of_pos hsn, div_le_iff₀ hsn]
    refine (h s hs).trans (le_of_eq ?_)
    ring
  have hJ : Tendsto J (𝓝[>] 0) (𝓝 1) := by
    have h1 := ((hid.pow n).mul hg).const_add 1
    rw [zero_pow (by omega), zero_mul, add_zero] at h1
    refine h1.congr' ?_
    filter_upwards [hpos] with s hs
    have hsn : s ^ n ≠ 0 := (pow_pos hs n).ne'
    rw [mul_div_cancel₀ _ hsn]
    ring
  have hJp : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < J s := hJ.eventually (lt_mem_nhds one_pos)
  refine ⟨?_, hJp⟩
  have hlow : Tendsto (fun s => (J s - 1) / s ^ n / J s) (𝓝[>] 0) (𝓝 α) := by
    have h1 := hg.div hJ one_ne_zero
    rw [div_one] at h1
    exact h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hg ?_ ?_
  · filter_upwards [hpos, hJp] with s hs hj
    rw [div_right_comm]
    refine div_le_div_of_nonneg_right ?_ (pow_pos hs n).le
    have h2 := Real.one_sub_inv_le_log_of_pos hj
    rwa [sub_div, div_self hj.ne', one_div]
  · filter_upwards [hpos, hJp] with s hs hj
    exact div_le_div_of_nonneg_right (Real.log_le_sub_one_of_pos hj) (pow_pos hs n).le

private lemma rigidShear_limit {Ja Jb Jo : ℝ → ℝ} {α β ω Ka Kb Ko t : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (ha : ∀ s : ℝ, 0 < s → |Ja s - 1 - s ^ n * α| ≤ Ka * s ^ (n + 1))
    (hb : ∀ s : ℝ, 0 < s → |Jb s - 1 - s ^ n * β| ≤ Kb * s ^ (n + 1))
    (ho : ∀ s : ℝ, 0 < s → |Jo s - 1 - s ^ n * ω| ≤ Ko * s ^ (n + 1))
    (h : ∀ s : ℝ, 0 < s → Ja s ^ (1 - t) * Jb s ^ t ≤ Jo s) :
    (1 - t) * α + t * β ≤ ω := by
  obtain ⟨la, pa⟩ := rigidShear_log_tendsto hn ha
  obtain ⟨lb, pb⟩ := rigidShear_log_tendsto hn hb
  obtain ⟨lo, -⟩ := rigidShear_log_tendsto hn ho
  have hpos : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
  refine le_of_tendsto_of_tendsto ((la.const_mul (1 - t)).add (lb.const_mul t)) lo ?_
  filter_upwards [hpos, pa, pb] with s hs ja jb
  have h1 := Real.rpow_pos_of_pos ja (1 - t)
  have h2 := Real.rpow_pos_of_pos jb t
  have hl := Real.log_le_log (mul_pos h1 h2) (h s hs)
  rw [Real.log_mul h1.ne' h2.ne', Real.log_rpow ja, Real.log_rpow jb] at hl
  have h3 := div_le_div_of_nonneg_right hl (pow_pos hs n).le
  refine le_trans (le_of_eq ?_) h3
  ring

/-! ### Perturbation of three log-concave densities -/

private lemma rigidShear_rpow_iff {a b c t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 < t) (ht' : t < 1) :
    ENNReal.ofReal a ^ (1 - t) * ENNReal.ofReal b ^ t ≤ ENNReal.ofReal c ↔
      a ^ (1 - t) * b ^ t ≤ c := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha (sub_nonneg.mpr ht'.le),
    ENNReal.ofReal_rpow_of_nonneg hb ht.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ha (1 - t)),
    ENNReal.ofReal_le_ofReal_iff hc]

private lemma rigidShear_pl {F G H : Vec k → ℝ} {t : ℝ} (h0 : 0 < t) (h1 : t < 1)
    (nF : ∀ y, 0 ≤ F y) (nG : ∀ y, 0 ≤ G y) (nH : ∀ y, 0 ≤ H y)
    (mF : Measurable F) (mG : Measurable G) (mH : Measurable H)
    (iF : Integrable F) (iG : Integrable G) (iH : Integrable H)
    (h : ∀ u v, F u ^ (1 - t) * G v ^ t ≤ H ((1 - t) • u + t • v)) :
    (∫ y, F y) ^ (1 - t) * (∫ y, G y) ^ t ≤ ∫ y, H y := by
  have e : 1 - (1 - t) = t := by ring
  have hc : ∀ u v : Vec k, ENNReal.ofReal (F u) ^ (1 - t) * ENNReal.ofReal (G v) ^ (1 - (1 - t)) ≤
      ENNReal.ofReal (H ((1 - t) • u + (1 - (1 - t)) • v)) := by
    intro u v
    rw [e]
    exact (rigidShear_rpow_iff (nF u) (nG v) (nH _) h0 h1).mpr (h u v)
  have hPL := PDE.PrekopaLeindlerProof.ennreal_vec k (l := 1 - t) (sub_pos.mpr h1)
    (sub_lt_self 1 h0) mF.ennreal_ofReal mG.ennreal_ofReal mH.ennreal_ofReal hc
  rw [e] at hPL
  apply (rigidShear_rpow_iff (integral_nonneg nF) (integral_nonneg nG) (integral_nonneg nH)
    h0 h1).mp
  rw [ofReal_integral_eq_lintegral_ofReal iF (Eventually.of_forall nF),
    ofReal_integral_eq_lintegral_ofReal iG (Eventually.of_forall nG),
    ofReal_integral_eq_lintegral_ofReal iH (Eventually.of_forall nH)]
  exact hPL

private lemma rigidShear_tame_of_le {b c : Vec k → ℝ} (hb : Tame b) (hc : Continuous c)
    (h : ∀ y, |c y| ≤ |b y|) : Tame c := by
  obtain ⟨-, K, N, hK, hb⟩ := hb
  exact ⟨hc, K, N, hK, fun y => (h y).trans (hb y)⟩

private lemma rigidShear_tame_phi {ψ : Vec k → ℝ} (h : Tame ψ) (s : ℝ) :
    Tame (fun y => rigidShear_phi (s * ψ y)) := by
  have hb : Tame (fun y => (1 + s / 2 * ψ y) ^ 2) :=
    ((Tame.const 1).add (h.const_mul (s / 2))).sq
  refine rigidShear_tame_of_le hb (rigidShear_phi_cont.comp (continuous_const.mul h.1))
    fun y => ?_
  rw [abs_of_nonneg (rigidShear_phi_nonneg _), abs_of_nonneg (sq_nonneg (1 + s / 2 * ψ y))]
  unfold rigidShear_phi
  rw [show 1 + s * ψ y / 2 = 1 + s / 2 * ψ y by ring]
  rcases le_total 0 (1 + s / 2 * ψ y) with h | h
  · rw [max_eq_right h]
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (1 + s / 2 * ψ y)]

private lemma rigidShear_first {f ψ : Vec k → ℝ} (hf : FiberDensity f) (h : Tame ψ) (s : ℝ) :
    |(∫ y, rigidShear_phi (s * ψ y) * f y) - 1 - s ^ 1 * ∫ y, ψ y * f y| ≤
      (∫ y, ψ y ^ 2 * f y) * s ^ (1 + 1) := by
  have i1 : Integrable (fun y => rigidShear_phi (s * ψ y) * f y) :=
    (rigidShear_tame_phi h s).integrable hf
  have i2 : Integrable (fun y => f y) := hf.integrable
  have i3 : Integrable (fun y => s * (ψ y * f y)) := (h.integrable hf).const_mul s
  have i4 : Integrable (fun y => ψ y ^ 2 * f y * s ^ (1 + 1)) :=
    (h.sq.integrable hf).mul_const _
  have i12 : Integrable (fun y => rigidShear_phi (s * ψ y) * f y - f y) := i1.sub i2
  have e : (∫ y, rigidShear_phi (s * ψ y) * f y) - 1 - s ^ 1 * ∫ y, ψ y * f y =
      ∫ y, (rigidShear_phi (s * ψ y) * f y - f y) - s * (ψ y * f y) := by
    rw [integral_sub i12 i3, integral_sub i1 i2, integral_const_mul, hf.mass, pow_one]
  rw [e, ← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono (i12.sub i3).abs i4 fun y => ?_)
  change |rigidShear_phi (s * ψ y) * f y - f y - s * (ψ y * f y)| ≤ ψ y ^ 2 * f y * s ^ (1 + 1)
  rw [show rigidShear_phi (s * ψ y) * f y - f y - s * (ψ y * f y) =
    (rigidShear_phi (s * ψ y) - 1 - s * ψ y) * f y by ring, abs_mul, abs_of_nonneg (hf.nonneg y)]
  refine (mul_le_mul_of_nonneg_right (rigidShear_phi_first _) (hf.nonneg y)).trans (le_of_eq ?_)
  ring

private lemma rigidShear_second {f ψ : Vec k → ℝ} (hf : FiberDensity f) (h : Tame ψ)
    (hz : (∫ y, ψ y * f y) = 0) {s : ℝ} (hs : 0 < s) :
    |(∫ y, rigidShear_phi (s * ψ y) * f y) - 1 - s ^ 2 * ((∫ y, ψ y ^ 2 * f y) / 4)| ≤
      (∫ y, |ψ y| * ψ y ^ 2 * f y) * s ^ (2 + 1) := by
  have i1 : Integrable (fun y => rigidShear_phi (s * ψ y) * f y) :=
    (rigidShear_tame_phi h s).integrable hf
  have i2 : Integrable (fun y => f y) := hf.integrable
  have i3 : Integrable (fun y => s * (ψ y * f y)) := (h.integrable hf).const_mul s
  have i4 : Integrable (fun y => s ^ 2 / 4 * (ψ y ^ 2 * f y)) :=
    (h.sq.integrable hf).const_mul _
  have i5 : Integrable (fun y => |ψ y| * ψ y ^ 2 * f y * s ^ (2 + 1)) :=
    ((h.abs.mul h.sq).integrable hf).mul_const _
  have i12 : Integrable (fun y => rigidShear_phi (s * ψ y) * f y - f y) := i1.sub i2
  have i123 : Integrable (fun y => rigidShear_phi (s * ψ y) * f y - f y - s * (ψ y * f y)) :=
    i12.sub i3
  have e : (∫ y, rigidShear_phi (s * ψ y) * f y) - 1 - s ^ 2 * ((∫ y, ψ y ^ 2 * f y) / 4) =
      ∫ y, (rigidShear_phi (s * ψ y) * f y - f y - s * (ψ y * f y)) -
        s ^ 2 / 4 * (ψ y ^ 2 * f y) := by
    rw [integral_sub i123 i4, integral_sub i12 i3, integral_sub i1 i2, integral_const_mul,
      integral_const_mul, hf.mass, hz]
    ring
  rw [e, ← integral_mul_const]
  refine abs_integral_le_integral_abs.trans (integral_mono (i123.sub i4).abs i5 fun y => ?_)
  change |rigidShear_phi (s * ψ y) * f y - f y - s * (ψ y * f y) - s ^ 2 / 4 * (ψ y ^ 2 * f y)| ≤
    |ψ y| * ψ y ^ 2 * f y * s ^ (2 + 1)
  rw [show rigidShear_phi (s * ψ y) * f y - f y - s * (ψ y * f y) - s ^ 2 / 4 * (ψ y ^ 2 * f y) =
    (rigidShear_phi (s * ψ y) - 1 - s * ψ y - (s * ψ y) ^ 2 / 4) * f y by ring, abs_mul,
    abs_of_nonneg (hf.nonneg y)]
  refine (mul_le_mul_of_nonneg_right (rigidShear_phi_second _) (hf.nonneg y)).trans (le_of_eq ?_)
  rw [abs_mul, abs_of_pos hs]
  ring

section Triple

variable {A B O a b o : Vec k → ℝ} {t : ℝ}

private lemma rigidShear_J (hA : FiberDensity A) (hB : FiberDensity B) (hO : FiberDensity O)
    (h0 : 0 < t) (h1 : t < 1) (hc : ∀ u v, A u ^ (1 - t) * B v ^ t ≤ O ((1 - t) • u + t • v))
    (ta : Tame a) (tb : Tame b) (tO : Tame o)
    (hψ : ∀ u v, (1 - t) * a u + t * b v ≤ o ((1 - t) • u + t • v)) {s : ℝ} (hs : 0 < s) :
    (∫ y, rigidShear_phi (s * a y) * A y) ^ (1 - t) *
      (∫ y, rigidShear_phi (s * b y) * B y) ^ t ≤ ∫ y, rigidShear_phi (s * o y) * O y := by
  refine rigidShear_pl h0 h1
    (fun y => mul_nonneg (rigidShear_phi_nonneg _) (hA.nonneg y))
    (fun y => mul_nonneg (rigidShear_phi_nonneg _) (hB.nonneg y))
    (fun y => mul_nonneg (rigidShear_phi_nonneg _) (hO.nonneg y))
    ((rigidShear_tame_phi ta s).1.measurable.mul hA.measurable)
    ((rigidShear_tame_phi tb s).1.measurable.mul hB.measurable)
    ((rigidShear_tame_phi tO s).1.measurable.mul hO.measurable)
    ((rigidShear_tame_phi ta s).integrable hA) ((rigidShear_tame_phi tb s).integrable hB)
    ((rigidShear_tame_phi tO s).integrable hO) fun u v => ?_
  rw [Real.mul_rpow (rigidShear_phi_nonneg _) (hA.nonneg u),
    Real.mul_rpow (rigidShear_phi_nonneg _) (hB.nonneg v), mul_mul_mul_comm]
  refine mul_le_mul (rigidShear_phi_concave h0 h1 ?_) (hc u v)
    (mul_nonneg (Real.rpow_nonneg (hA.nonneg u) _) (Real.rpow_nonneg (hB.nonneg v) _))
    (rigidShear_phi_nonneg _)
  have := mul_le_mul_of_nonneg_left (hψ u v) hs.le
  linarith

/-- First order: averages of concave functions are concave. -/
private lemma rigidShear_T1 (hA : FiberDensity A) (hB : FiberDensity B) (hO : FiberDensity O)
    (h0 : 0 < t) (h1 : t < 1) (hc : ∀ u v, A u ^ (1 - t) * B v ^ t ≤ O ((1 - t) • u + t • v))
    (ta : Tame a) (tb : Tame b) (tO : Tame o)
    (hψ : ∀ u v, (1 - t) * a u + t * b v ≤ o ((1 - t) • u + t • v)) :
    (1 - t) * (∫ y, a y * A y) + t * (∫ y, b y * B y) ≤ ∫ y, o y * O y :=
  rigidShear_limit le_rfl (fun s _ => rigidShear_first hA ta s)
    (fun s _ => rigidShear_first hB tb s) (fun s _ => rigidShear_first hO tO s)
    fun _ hs => rigidShear_J hA hB hO h0 h1 hc ta tb tO hψ hs

/-- Second order: variances are concave. -/
private lemma rigidShear_T2 (hA : FiberDensity A) (hB : FiberDensity B) (hO : FiberDensity O)
    (h0 : 0 < t) (h1 : t < 1) (hc : ∀ u v, A u ^ (1 - t) * B v ^ t ≤ O ((1 - t) • u + t • v))
    (ta : Tame a) (tb : Tame b) (tO : Tame o)
    (hψ : ∀ u v, (1 - t) * a u + t * b v ≤ o ((1 - t) • u + t • v))
    (za : (∫ y, a y * A y) = 0) (zb : (∫ y, b y * B y) = 0) (zo : (∫ y, o y * O y) = 0) :
    (1 - t) * (∫ y, a y ^ 2 * A y) + t * (∫ y, b y ^ 2 * B y) ≤ ∫ y, o y ^ 2 * O y := by
  have h := rigidShear_limit (t := t) one_le_two (fun s hs => rigidShear_second hA ta za hs)
    (fun s hs => rigidShear_second hB tb zb hs) (fun s hs => rigidShear_second hO tO zo hs)
    fun _ hs => rigidShear_J hA hB hO h0 h1 hc ta tb tO hψ hs
  linarith

end Triple

/-! ### A family of densities over the cube -/

private structure RigidShearFlat (f : Vec d → Vec k → ℝ) : Prop where
  dens : ∀ x ∈ openCube d, FiberDensity (f x)
  comb : ∀ a ∈ openCube d, ∀ b ∈ openCube d, ∀ t : ℝ, 0 < t → t < 1 → ∀ u v,
    f a u ^ (1 - t) * f b v ^ t ≤ f ((1 - t) • a + t • b) ((1 - t) • u + t • v)
  even : ∀ x y, f (-x) (-y) = f x y

private lemma rigidShear_zero_mem : (0 : Vec d) ∈ openCube d := fun i => by simp

private lemma rigidShear_neg_mem {x : Vec d} (hx : x ∈ openCube d) : -x ∈ openCube d :=
  fun i => by simpa using hx i

private lemma rigidShear_convex {a b : Vec d} (ha : a ∈ openCube d) (hb : b ∈ openCube d)
    {t : ℝ} (h0 : 0 < t) (h1 : t < 1) : (1 - t) • a + t • b ∈ openCube d := by
  intro i
  obtain ⟨a1, a2⟩ := abs_lt.mp (ha i)
  obtain ⟨b1, b2⟩ := abs_lt.mp (hb i)
  have h1' : 0 < 1 - t := by linarith
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩

private lemma rigidShear_tame_dual (β : StrongDual ℝ (Vec k)) (c : ℝ) :
    Tame (fun y => β y - c) := by
  refine ⟨by fun_prop, ‖β‖ + |c|, 1, by positivity, fun y => ?_⟩
  have h1 := β.le_opNorm y
  have h2 := norm_sub_le (β y) c
  rw [Real.norm_eq_abs] at h1 h2
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at h2
  rw [pow_one]
  nlinarith [mul_nonneg (abs_nonneg c) (norm_nonneg y), norm_nonneg β]

private lemma rigidShear_mean_dual {f : Vec k → ℝ} (hf : FiberDensity f)
    (β : StrongDual ℝ (Vec k)) : (∫ y, β y * f y) = β (mean f) := by
  obtain ⟨b, hb⟩ : ∃ b : Fin k → ℝ, ∀ y : Vec k, β y = ∑ i, y i * b i :=
    ⟨_, fun y => LinearMap.pi_apply_eq_sum_univ (β : Vec k →ₗ[ℝ] ℝ) y⟩
  have hi (i : Fin k) : Integrable (fun y : Vec k => b i * (y i * f y)) :=
    ((Tame.coord i).integrable hf).const_mul _
  have e : (fun y => β y * f y) = fun y => ∑ i, b i * (y i * f y) := by
    funext y
    rw [hb, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, integral_finsetSum _ fun i _ => hi i, hb]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, mean, mul_comm]

private lemma rigidShear_mean_sub {f : Vec k → ℝ} (hf : FiberDensity f)
    (β : StrongDual ℝ (Vec k)) (c : ℝ) :
    (∫ y, (β y - c) * f y) = β (mean f) - c := by
  have i1 : Integrable (fun y => β y * f y) := by
    simpa using (rigidShear_tame_dual β 0).integrable hf
  have i2 : Integrable (fun y => c * f y) := hf.integrable.const_mul c
  simp only [sub_mul]
  rw [integral_sub i1 i2, integral_const_mul, hf.mass, mul_one, rigidShear_mean_dual hf]

section Family

variable {f : Vec d → Vec k → ℝ}

private lemma rigidShear_flip (hf : RigidShearFlat f) (G : Vec k → ℝ) (x : Vec d) :
    (∫ y, G y * f (-x) y) = ∫ y, G (-y) * f x y := by
  rw [← integral_neg_eq_self]
  simp only [hf.even]

private lemma rigidShear_mean_odd (hf : RigidShearFlat f) (x : Vec d) :
    mean (f (-x)) = -mean (f x) := by
  funext i
  simp only [mean, Pi.neg_apply]
  rw [rigidShear_flip hf (fun y => y i), ← integral_neg]
  simp only [Pi.neg_apply, neg_mul]

private lemma rigidShear_mean_affine (hf : RigidShearFlat f) {a b : Vec d}
    (ha : a ∈ openCube d) (hb : b ∈ openCube d) {t : ℝ} (h0 : 0 < t) (h1 : t < 1) :
    mean (f ((1 - t) • a + t • b)) = (1 - t) • mean (f a) + t • mean (f b) := by
  have ho := rigidShear_convex ha hb h0 h1
  funext i
  have h2 := rigidShear_T1 (hf.dens a ha) (hf.dens b hb) (hf.dens _ ho) h0 h1
    (hf.comb a ha b hb t h0 h1) (Tame.coord i) (Tame.coord i) (Tame.coord i)
    fun u v => by simp
  have h3 := rigidShear_T1 (hf.dens a ha) (hf.dens b hb) (hf.dens _ ho) h0 h1
    (hf.comb a ha b hb t h0 h1) ((Tame.coord i).const_mul (-1)) ((Tame.coord i).const_mul (-1))
    ((Tame.coord i).const_mul (-1)) fun u v => by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact le_of_eq (by ring)
  have e (x : Vec d) : (∫ y : Vec k, (-1 * y i) * f x y) = -∫ y : Vec k, y i * f x y := by
    rw [← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  rw [e, e, e] at h3
  simp only [mean, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith

end Family

/-- An odd affine map of the open cube is linear. -/
private lemma rigidShear_linear {M : Vec d → Vec k}
    (haff : ∀ a ∈ openCube d, ∀ b ∈ openCube d, ∀ t : ℝ, 0 < t → t < 1 →
      M ((1 - t) • a + t • b) = (1 - t) • M a + t • M b)
    (hodd : ∀ x, M (-x) = -M x) :
    ∃ L : Vec d →ₗ[ℝ] Vec k, ∀ x ∈ openCube d, M x = L x := by
  have hM0 : M 0 = 0 := by
    have h := hodd 0
    rw [neg_zero] at h
    exact self_eq_neg.mp h
  have hhom : ∀ x ∈ openCube d, ∀ s : ℝ, 0 < s → s ≤ 1 → M (s • x) = s • M x := by
    intro x hx s h0 h1
    rcases h1.eq_or_lt with rfl | h1
    · simp
    · have h := haff 0 rigidShear_zero_mem x hx s h0 h1
      rwa [smul_zero, zero_add, hM0, smul_zero, zero_add] at h
  have hin : ∀ (x : Vec d) (r : ℝ), ‖x‖ < r → r⁻¹ • x ∈ openCube d := by
    intro x r hr i
    have hr0 : 0 < r := (norm_nonneg x).trans_lt hr
    have h := (norm_le_pi_norm x i).trans_lt hr
    rw [Real.norm_eq_abs] at h
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hr0), inv_mul_lt_iff₀ hr0,
      mul_one]
    exact h
  have key : ∀ (x : Vec d) (r q : ℝ), ‖x‖ < r → r ≤ q →
      q • M (q⁻¹ • x) = r • M (r⁻¹ • x) := by
    intro x r q hr hq
    have hr0 : 0 < r := (norm_nonneg x).trans_lt hr
    have hq0 : 0 < q := hr0.trans_le hq
    have h1 := hhom _ (hin x r hr) (r / q) (div_pos hr0 hq0) ((div_le_one hq0).mpr hq)
    have e : (r / q) • r⁻¹ • x = q⁻¹ • x := by
      rw [smul_smul]; congr 1; field_simp
    rw [e] at h1
    rw [h1, smul_smul]
    congr 1
    field_simp
  obtain ⟨g, hgdef⟩ : ∃ g : Vec d → Vec k,
    ∀ x, g x = (1 + ‖x‖) • M ((1 + ‖x‖)⁻¹ • x) := ⟨_, fun _ => rfl⟩
  have hlt : ∀ x : Vec d, ‖x‖ < 1 + ‖x‖ := fun x => by linarith
  have hg : ∀ (x : Vec d) (r : ℝ), ‖x‖ < r → g x = r • M (r⁻¹ • x) := by
    intro x r hr
    have hr0 : 0 < r := (norm_nonneg x).trans_lt hr
    rw [hgdef]
    exact (key x _ ((1 + ‖x‖) + r) (hlt x) (by linarith)).symm.trans
      (key x r _ hr (by linarith [norm_nonneg x]))
  have hadd : ∀ x y, g (x + y) = g x + g y := by
    intro x y
    obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 1 + ‖x‖ + ‖y‖ := ⟨_, rfl⟩
    have hx : ‖x‖ < r := by linarith [norm_nonneg y]
    have hy : ‖y‖ < r := by linarith [norm_nonneg x]
    have hxy : ‖x + y‖ < 2 * r := by linarith [norm_add_le x y, norm_nonneg x, norm_nonneg y]
    rw [hg x r hx, hg y r hy, hg (x + y) (2 * r) hxy]
    have h := haff _ (hin x r hx) _ (hin y r hy) (1 / 2) (by norm_num) (by norm_num)
    have e : (1 - (1 / 2 : ℝ)) • r⁻¹ • x + (1 / 2 : ℝ) • r⁻¹ • y = (2 * r)⁻¹ • (x + y) := by
      rw [mul_inv]; module
    rw [e] at h
    rw [h]
    module
  have hneg : ∀ x, g (-x) = -g x := by
    intro x
    rw [hgdef, hgdef, norm_neg, smul_neg, hodd, smul_neg]
  have hpos : ∀ (c : ℝ) (x : Vec d), 0 < c → g (c • x) = c • g x := by
    intro c x hc
    have h1 : ‖c • x‖ < c * (1 + ‖x‖) := by
      rw [norm_smul, Real.norm_of_nonneg hc.le]
      exact mul_lt_mul_of_pos_left (hlt x) hc
    have e : (c * (1 + ‖x‖))⁻¹ • c • x = (1 + ‖x‖)⁻¹ • x := by
      rw [smul_smul]
      congr 1
      have : 0 < 1 + ‖x‖ := by positivity
      field_simp
    rw [hg _ _ h1, e, hgdef, smul_smul]
  have hsmul : ∀ (c : ℝ) (x : Vec d), g (c • x) = c • g x := by
    intro c x
    rcases lt_trichotomy c 0 with hc | rfl | hc
    · have h := hpos (-c) x (by linarith)
      rw [neg_smul, hneg, neg_smul] at h
      exact neg_injective h
    · rw [zero_smul, zero_smul, hgdef, smul_zero, hM0, smul_zero]
    · exact hpos c x hc
  refine ⟨{ toFun := g, map_add' := hadd, map_smul' := hsmul }, fun x hx => ?_⟩
  change M x = g x
  have h1 : 0 < 1 + ‖x‖ := by positivity
  rw [hgdef, hhom x hx _ (inv_pos.mpr h1) (inv_le_one_of_one_le₀ (by linarith [norm_nonneg x])),
    smul_smul, mul_inv_cancel₀ h1.ne', one_smul]

/-! ### The comparison with the central fiber -/

private lemma rigidShear_tame_comp {ψ : Vec k → ℝ} (h : Tame ψ) {g : ℝ → ℝ} (hg : Continuous g)
    {K : ℝ} (hb : ∀ a, |g a| ≤ K * (1 + a ^ 2)) : Tame (fun y => g (ψ y)) := by
  have h1 : Tame (fun y => K * (1 + ψ y ^ 2)) := ((Tame.const 1).add h.sq).const_mul K
  exact rigidShear_tame_of_le h1 (hg.comp h.1) fun y => (hb _).trans (le_abs_self _)

private lemma rigidShear_cos_mid {κ : ℝ} (hκ : |κ| ≤ 1) (a b : ℝ) :
    ((κ * Real.cos a - a ^ 2) + (κ * Real.cos b - b ^ 2)) / 2 ≤
      κ * Real.cos ((a + b) / 2) - ((a + b) / 2) ^ 2 := by
  obtain ⟨m, hm⟩ : ∃ m, m = (a + b) / 2 := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = (a - b) / 2 := ⟨_, rfl⟩
  have ea : a = m + h := by rw [hm, hh]; ring
  have eb : b = m - h := by rw [hm, hh]; ring
  rw [← hm, ea, eb, Real.cos_add, Real.cos_sub]
  have h1 : -1 ≤ κ * Real.cos m := by
    have : |κ * Real.cos m| ≤ 1 := by
      rw [abs_mul]
      nlinarith [abs_nonneg κ, abs_nonneg (Real.cos m), Real.abs_cos_le_one m]
    exact (abs_le.mp this).1
  have h2 : 1 - h ^ 2 / 2 ≤ Real.cos h := Real.one_sub_sq_div_two_le_cos
  have h3 : 0 ≤ 1 - Real.cos h := by linarith [Real.cos_le_one h]
  nlinarith [mul_nonneg (by linarith : 0 ≤ κ * Real.cos m + 1) h3, sq_nonneg h]

private lemma rigidShear_sin_zero {S K : ℝ} (h : ∀ e : ℝ, Real.sin e * S ≤ K * e ^ 2) : S = 0 := by
  have hd : HasDerivAt (fun e : ℝ => K * e ^ 2 - Real.sin e * S)
      (K * (2 * (0 : ℝ) ^ 1 * 1) - Real.cos 0 * S) 0 := by
    have h1 : HasDerivAt (fun e : ℝ => K * e ^ 2) (K * (2 * (0 : ℝ) ^ 1 * 1)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).fun_pow 2).const_mul K
    have h2 : HasDerivAt (fun e : ℝ => Real.sin e * S) (Real.cos 0 * S) 0 :=
      (Real.hasDerivAt_sin 0).mul_const S
    exact h1.fun_sub h2
  have hm : IsLocalMin (fun e : ℝ => K * e ^ 2 - Real.sin e * S) 0 :=
    Eventually.of_forall fun e => by
      simp only [Real.sin_zero]
      linarith [h e]
  have h0 := hm.hasDerivAt_eq_zero hd
  simp only [Real.cos_zero] at h0
  linarith

section Family

variable {f : Vec d → Vec k → ℝ}

/-- Even concave functions of a translated linear form are largest over the centre. -/
private lemma rigidShear_even_le (hf : RigidShearFlat f) (β : StrongDual ℝ (Vec k)) {g : ℝ → ℝ}
    (hg : Continuous g) {K : ℝ} (hb : ∀ a, |g a| ≤ K * (1 + a ^ 2))
    (hm : ∀ a b, (g a + g b) / 2 ≤ g ((a + b) / 2)) (he : ∀ a, g (-a) = g a)
    {x : Vec d} (hx : x ∈ openCube d) (c : ℝ) :
    (∫ y, g (β y - c) * f x y) ≤ ∫ y, g (β y - 0) * f 0 y := by
  have hx' := rigidShear_neg_mem hx
  have e0 : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • -x = 0 := by module
  have hc := hf.comb x hx (-x) hx' (1 / 2) (by norm_num) (by norm_num)
  rw [e0] at hc
  have h := rigidShear_T1 (hf.dens x hx) (hf.dens _ hx') (hf.dens 0 rigidShear_zero_mem)
    (by norm_num) (by norm_num) hc
    (rigidShear_tame_comp (rigidShear_tame_dual β c) hg hb)
    (rigidShear_tame_comp (rigidShear_tame_dual β (-c)) hg hb)
    (rigidShear_tame_comp (rigidShear_tame_dual β 0) hg hb) fun u v => by
      have h1 := hm (β u - c) (β v - -c)
      have h2 : β ((1 - (1 / 2 : ℝ)) • u + (1 / 2 : ℝ) • v) - 0 =
          ((β u - c) + (β v - -c)) / 2 := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
      rw [h2]
      linarith
  rw [rigidShear_flip hf (fun y => g (β y - -c))] at h
  have h3 : (fun y => g (β (-y) - -c) * f x y) = fun y => g (β y - c) * f x y := by
    funext y
    rw [← he (β y - c), map_neg]
    congr 2
    ring
  rw [h3] at h
  linarith

private lemma rigidShear_var_le (hf : RigidShearFlat f) (β : StrongDual ℝ (Vec k))
    {x : Vec d} (hx : x ∈ openCube d) :
    (∫ y, (β y - β (mean (f x))) ^ 2 * f x y) ≤ ∫ y, (β y - 0) ^ 2 * f 0 y := by
  obtain ⟨c, hcdef⟩ : ∃ c, c = β (mean (f x)) := ⟨_, rfl⟩
  have hx' := rigidShear_neg_mem hx
  have e0 : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • -x = 0 := by module
  have hc := hf.comb x hx (-x) hx' (1 / 2) (by norm_num) (by norm_num)
  rw [e0] at hc
  have hmean0 : mean (f 0) = 0 := by
    have h := rigidShear_mean_odd hf 0
    rw [neg_zero] at h
    exact self_eq_neg.mp h
  have h := rigidShear_T2 (hf.dens x hx) (hf.dens _ hx') (hf.dens 0 rigidShear_zero_mem)
    (by norm_num) (by norm_num) hc (rigidShear_tame_dual β c) (rigidShear_tame_dual β (-c))
    (rigidShear_tame_dual β 0) (fun u v => by
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      exact le_of_eq (by ring))
    (by rw [rigidShear_mean_sub (hf.dens x hx), hcdef, sub_self])
    (by rw [rigidShear_mean_sub (hf.dens _ hx'), rigidShear_mean_odd hf, map_neg, hcdef, sub_self])
    (by rw [rigidShear_mean_sub (hf.dens 0 rigidShear_zero_mem), hmean0, map_zero, sub_self])
  rw [rigidShear_flip hf (fun y => (β y - -c) ^ 2)] at h
  have h3 : (fun y => (β (-y) - -c) ^ 2 * f x y) = fun y => (β y - c) ^ 2 * f x y := by
    funext y
    rw [map_neg]
    ring
  rw [h3] at h
  rw [← hcdef]
  linarith

private lemma rigidShear_bound {κ : ℝ} (hκ : |κ| ≤ 1) (a : ℝ) :
    |κ * Real.cos a - a ^ 2| ≤ 1 * (1 + a ^ 2) := by
  have h1 : |κ * Real.cos a| ≤ 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg κ, abs_nonneg (Real.cos a), Real.abs_cos_le_one a]
  obtain ⟨h2, h3⟩ := abs_le.mp h1
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg a]

/-- The centred projections have the same law over every base point. -/
private lemma rigidShear_trig (hf : RigidShearFlat f) (β : StrongDual ℝ (Vec k))
    {x : Vec d} (hx : x ∈ openCube d) :
    (∫ y, Real.cos (β y - β (mean (f x))) * f x y) = ∫ y, Real.cos (β y - 0) * f 0 y ∧
      (∫ y, Real.sin (β y - β (mean (f x))) * f x y) = 0 := by
  have hv := rigidShear_var_le hf β hx
  have hzero := rigidShear_mean_sub (hf.dens x hx) β (β (mean (f x)))
  rw [sub_self] at hzero
  obtain ⟨c, hc⟩ : ∃ c, c = β (mean (f x)) := ⟨_, rfl⟩
  rw [← hc] at hv hzero ⊢
  have hF := hf.dens x hx
  have hF0 := hf.dens 0 rigidShear_zero_mem
  have tcos (e : ℝ) : Tame (fun y => Real.cos (β y - e)) :=
    rigidShear_tame_comp (K := 1) (rigidShear_tame_dual β e) Real.continuous_cos fun a =>
      (Real.abs_cos_le_one a).trans (by nlinarith [sq_nonneg a])
  have tsin (e : ℝ) : Tame (fun y => Real.sin (β y - e)) :=
    rigidShear_tame_comp (K := 1) (rigidShear_tame_dual β e) Real.continuous_sin fun a =>
      (Real.abs_sin_le_one a).trans (by nlinarith [sq_nonneg a])
  have split {q : Vec k → ℝ} (hq : FiberDensity q) (κ e : ℝ) :
      (∫ y, (κ * Real.cos (β y - e) - (β y - e) ^ 2) * q y) =
        κ * (∫ y, Real.cos (β y - e) * q y) - ∫ y, (β y - e) ^ 2 * q y := by
    have i1 : Integrable (fun y => κ * (Real.cos (β y - e) * q y)) :=
      ((tcos e).integrable hq).const_mul κ
    have i2 : Integrable (fun y => (β y - e) ^ 2 * q y) :=
      (rigidShear_tame_dual β e).sq.integrable hq
    rw [← integral_const_mul, ← integral_sub i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  have main (κ : ℝ) (hκ : |κ| ≤ 1) (e : ℝ) :
      κ * (∫ y, Real.cos (β y - e) * f x y) - (∫ y, (β y - e) ^ 2 * f x y) ≤
        κ * (∫ y, Real.cos (β y - 0) * f 0 y) - ∫ y, (β y - 0) ^ 2 * f 0 y := by
    have h := rigidShear_even_le hf β (g := fun a => κ * Real.cos a - a ^ 2) (by fun_prop)
      (rigidShear_bound hκ) (rigidShear_cos_mid hκ) (fun a => by rw [Real.cos_neg, neg_sq]) hx e
    rwa [split hF, split hF0] at h
  have m0 := main 0 (by simp) c
  have m1 := main 1 (by simp) c
  have m2 := main (-1) (by simp) c
  have hC : (∫ y, Real.cos (β y - c) * f x y) = ∫ y, Real.cos (β y - 0) * f 0 y := by
    linarith
  refine ⟨hC, rigidShear_sin_zero (K := |∫ y, Real.cos (β y - 0) * f 0 y| + 1) fun e => ?_⟩
  have m3 := main 1 (by simp) (c + e)
  have i1 : Integrable (fun y => Real.cos e * (Real.cos (β y - c) * f x y)) :=
    ((tcos c).integrable hF).const_mul _
  have i2 : Integrable (fun y => Real.sin e * (Real.sin (β y - c) * f x y)) :=
    ((tsin c).integrable hF).const_mul _
  have e1 : (∫ y, Real.cos (β y - (c + e)) * f x y) =
      Real.cos e * (∫ y, Real.cos (β y - c) * f x y) +
        Real.sin e * ∫ y, Real.sin (β y - c) * f x y := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    change Real.cos (β y - (c + e)) * f x y = _
    rw [show β y - (c + e) = (β y - c) - e by ring, Real.cos_sub]
    ring
  have j1 : Integrable (fun y => (β y - c) ^ 2 * f x y) :=
    (rigidShear_tame_dual β c).sq.integrable hF
  have j2 : Integrable (fun y => 2 * e * ((β y - c) * f x y)) :=
    ((rigidShear_tame_dual β c).integrable hF).const_mul _
  have j3 : Integrable (fun y => e ^ 2 * f x y) := hF.integrable.const_mul _
  have j12 : Integrable (fun y => (β y - c) ^ 2 * f x y - 2 * e * ((β y - c) * f x y)) :=
    j1.sub j2
  have e2 : (∫ y, (β y - (c + e)) ^ 2 * f x y) = (∫ y, (β y - c) ^ 2 * f x y) + e ^ 2 := by
    have h1 : (∫ y, (β y - c) ^ 2 * f x y - 2 * e * ((β y - c) * f x y) + e ^ 2 * f x y) =
        (∫ y, (β y - c) ^ 2 * f x y) + e ^ 2 := by
      rw [integral_add j12 j3, integral_sub j1 j2, integral_const_mul, integral_const_mul, hzero,
        hF.mass]
      ring
    rw [← h1]
    exact integral_congr_ae (Eventually.of_forall fun y => by ring)
  rw [e1, e2, hC] at m3
  obtain ⟨C, hCd⟩ : ∃ C, C = ∫ y, Real.cos (β y - 0) * f 0 y := ⟨_, rfl⟩
  rw [← hCd] at m0 m1 m3 ⊢
  have h2 : 1 - e ^ 2 / 2 ≤ Real.cos e := Real.one_sub_sq_div_two_le_cos
  have h3 : 0 ≤ 1 - Real.cos e := by linarith [Real.cos_le_one e]
  have h4 : C * (1 - Real.cos e) ≤ |C| * (e ^ 2 / 2) :=
    (mul_le_mul_of_nonneg_right (le_abs_self C) h3).trans
      (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg C))
  have h5 : 0 ≤ |C| * e ^ 2 := by positivity
  nlinarith

/-- The characteristic function of a centred projection. -/
private lemma rigidShear_char (hf : RigidShearFlat f) (β : StrongDual ℝ (Vec k))
    {x : Vec d} (hx : x ∈ openCube d) :
    (∫ y, (f x y : ℂ) * Complex.exp (((β y - β (mean (f x)) : ℝ) : ℂ) * Complex.I)) =
      ((∫ y, Real.cos (β y - 0) * f 0 y : ℝ) : ℂ) := by
  obtain ⟨h1, h2⟩ := rigidShear_trig hf β hx
  obtain ⟨c, hc⟩ : ∃ c, c = β (mean (f x)) := ⟨_, rfl⟩
  rw [← hc] at h1 h2 ⊢
  have hF := hf.dens x hx
  have i1 : Integrable (fun y => Real.cos (β y - c) * f x y) :=
    (rigidShear_tame_comp (K := 1) (rigidShear_tame_dual β c) Real.continuous_cos fun a =>
      (Real.abs_cos_le_one a).trans (by nlinarith [sq_nonneg a])).integrable hF
  have i2 : Integrable (fun y => Real.sin (β y - c) * f x y) :=
    (rigidShear_tame_comp (K := 1) (rigidShear_tame_dual β c) Real.continuous_sin fun a =>
      (Real.abs_sin_le_one a).trans (by nlinarith [sq_nonneg a])).integrable hF
  have c1 : Integrable (fun y => ((Real.cos (β y - c) * f x y : ℝ) : ℂ)) := i1.ofReal
  have c2 : Integrable (fun y => ((Real.sin (β y - c) * f x y : ℝ) : ℂ) * Complex.I) :=
    i2.ofReal.mul_const _
  have e : (fun y => (f x y : ℂ) * Complex.exp (((β y - c : ℝ) : ℂ) * Complex.I)) =
      fun y => ((Real.cos (β y - c) * f x y : ℝ) : ℂ) +
        ((Real.sin (β y - c) * f x y : ℝ) : ℂ) * Complex.I := by
    funext y
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_mul,
      Complex.ofReal_mul]
    ring
  rw [e, integral_add c1 c2, integral_mul_const, integral_complex_ofReal,
    integral_complex_ofReal, h1, h2, Complex.ofReal_zero, zero_mul, add_zero]

end Family

/-! ### The conditional laws of a density with a uniform base -/

private lemma rigidShear_mass (hp : EvenLogConcaveDensity p) : (∫ x, marginal p x) = 1 := by
  rw [← hp.mass, Measure.volume_eq_prod, integral_prod]
  · rfl
  · exact Integrable.of_integral_ne_zero (by
      rw [← Measure.volume_eq_prod, hp.mass]; exact one_ne_zero)

private lemma rigidShear_base (hp : EvenLogConcaveDensity p) (hb : CubeBase p)
    (hu : ∀ x ∈ openCube d, logRatio p x = 0) : baseLaw p = cubeProb d := by
  have h := marginal_ae_tilt hp hb (u := fun _ => 0) hu (rigidShear_mass hp)
  rw [baseLaw_tilt h]
  simp

private lemma rigidShear_marginal_const (hb : CubeBase p)
    (hu : ∀ x ∈ openCube d, logRatio p x = 0) {x : Vec d} (hx : x ∈ openCube d) :
    marginal p x = marginal p 0 := by
  have h1 := hu x hx
  have h2 := hu 0 rigidShear_zero_mem
  have p1 := hb.positive x hx
  have p2 := hb.positive 0 rigidShear_zero_mem
  unfold logRatio at h1 h2
  have h3 : Real.log (relDensity p x) = Real.log (relDensity p 0) := by linarith
  have h4 := Real.log_injOn_pos (show relDensity p x ∈ Ioi 0 from mul_pos (by positivity) p1)
    (show relDensity p 0 ∈ Ioi 0 from mul_pos (by positivity) p2) h3
  exact mul_left_cancel₀ (by positivity : (2 : ℝ) ^ d ≠ 0) h4

private lemma rigidShear_marginal_even (hp : EvenLogConcaveDensity p) (x : Vec d) :
    marginal p (-x) = marginal p x := by
  unfold marginal
  rw [← integral_neg_eq_self]
  exact integral_congr_ae (Eventually.of_forall fun y => hp.even (x, y))

private lemma rigidShear_flat (hp : EvenLogConcaveDensity p) (hb : CubeBase p)
    (hu : ∀ x ∈ openCube d, logRatio p x = 0) : RigidShearFlat (fiber p) := by
  have hm0 := hb.positive 0 rigidShear_zero_mem
  have hfib : ∀ x ∈ openCube d, ∀ y, fiber p x y = p (x, y) / marginal p 0 := fun x hx y => by
    rw [fiber, rigidShear_marginal_const hb hu hx]
  have hcomb : ∀ a ∈ openCube d, ∀ b ∈ openCube d, ∀ t : ℝ, 0 < t → t < 1 → ∀ u v,
      fiber p a u ^ (1 - t) * fiber p b v ^ t ≤
        fiber p ((1 - t) • a + t • b) ((1 - t) • u + t • v) := by
    intro a ha b hb' t h0 h1 u v
    rw [hfib a ha, hfib b hb', hfib _ (rigidShear_convex ha hb' h0 h1),
      Real.div_rpow (hp.nonneg _) hm0.le, Real.div_rpow (hp.nonneg _) hm0.le, div_mul_div_comm,
      ← Real.rpow_add hm0, show 1 - t + t = 1 by ring, Real.rpow_one]
    exact div_le_div_of_nonneg_right (hp.logConcave (a, u) (b, v) t h0 h1) hm0.le
  refine ⟨fun x hx => ⟨fun y => ?_, ?_, fun u v t h0 h1 => ?_, ?_⟩, hcomb, fun x y => ?_⟩
  · exact div_nonneg (hp.nonneg _) (hb.positive x hx).le
  · exact (hp.measurable.comp (measurable_const.prodMk measurable_id)).div_const _
  · have h := hcomb x hx x hx t h0 h1 u v
    rwa [show (1 - t) • x + t • x = x by module] at h
  · unfold fiber
    rw [integral_div]
    exact div_self (hb.positive x hx).ne'
  · rw [fiber, fiber, rigidShear_marginal_even hp]
    congr 1
    exact hp.even (x, y)

/-- The joint characteristic function factors. -/
private lemma rigidShear_joint (hp : EvenLogConcaveDensity p) (hb : CubeBase p)
    (hu : ∀ x ∈ openCube d, logRatio p x = 0) {L : Vec d →ₗ[ℝ] Vec k}
    (hL : ∀ x ∈ openCube d, mean (fiber p x) = L x)
    (α : StrongDual ℝ (Vec d)) (β : StrongDual ℝ (Vec k)) :
    (∫ z, Complex.exp ((α z.1 : ℂ) * Complex.I) *
      Complex.exp ((β (z.2 - L z.1) : ℂ) * Complex.I) ∂densityLaw p) =
      (∫ x, (marginal p x : ℂ) * Complex.exp ((α x : ℂ) * Complex.I)) *
        ((∫ y, Real.cos (β y - 0) * fiber p 0 y : ℝ) : ℂ) := by
  have hflat := rigidShear_flat hp hb hu
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hR : Continuous (fun z : Vec d × Vec k => z.2 - L z.1) :=
    continuous_snd.sub (hLc.comp continuous_fst)
  have hE1 : Continuous (fun z : Vec d × Vec k => Complex.exp ((α z.1 : ℂ) * Complex.I)) := by
    fun_prop
  have hE2 : Continuous (fun z : Vec d × Vec k =>
      Complex.exp ((β (z.2 - L z.1) : ℂ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (β.continuous.comp hR)).mul continuous_const)
  have hpi : Integrable p ((volume : Measure (Vec d)).prod (volume : Measure (Vec k))) := by
    rw [← Measure.volume_eq_prod]; exact lossFinite_integrable hp
  have hint : Integrable (fun z : Vec d × Vec k => (p z : ℂ) *
      (Complex.exp ((α z.1 : ℂ) * Complex.I) * Complex.exp ((β (z.2 - L z.1) : ℂ) * Complex.I)))
      ((volume : Measure (Vec d)).prod (volume : Measure (Vec k))) := by
    refine hpi.mono ((Complex.measurable_ofReal.comp hp.measurable).mul
      (hE1.mul hE2).measurable).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I,
      Complex.norm_real, mul_one, mul_one]
  have e0 : (∫ z, Complex.exp ((α z.1 : ℂ) * Complex.I) *
      Complex.exp ((β (z.2 - L z.1) : ℂ) * Complex.I) ∂densityLaw p) =
      ∫ z : Vec d × Vec k, (p z : ℂ) * (Complex.exp ((α z.1 : ℂ) * Complex.I) *
        Complex.exp ((β (z.2 - L z.1) : ℂ) * Complex.I)) := by
    unfold densityLaw
    rw [integral_withDensity_eq_integral_toReal_smul hp.measurable.ennreal_ofReal
      (Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [ENNReal.toReal_ofReal (hp.nonneg z), Complex.real_smul]
  have ho := (ae_restrict_iff' (measurableSet_cube d)).mp
    ((cubeProb_ac d).ae_le (ae_mem_openCube d))
  rw [e0, Measure.volume_eq_prod, integral_prod _ hint, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [hb.supported, ho, hpi.prod_right_ae] with x hx hx' hi
  by_cases hc : x ∈ cube d
  · have hxo := hx' hc
    have hm := hb.positive x hxo
    have h1 := rigidShear_char hflat β hxo
    rw [← h1, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have h2 : p (x, y) = marginal p x * fiber p x y := by
      rw [fiber, mul_div_cancel₀ _ hm.ne']
    simp only [h2, hL x hxo, map_sub, Complex.ofReal_mul]
    ring
  · have hm := hx hc
    have h0 : (fun y => p (x, y)) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun y => hp.nonneg (x, y)) hi).mp hm
    rw [hm, Complex.ofReal_zero, zero_mul, zero_mul]
    refine integral_eq_zero_of_ae (h0.mono fun y hy => ?_)
    have hy' : p (x, y) = 0 := hy
    simp only [hy', Complex.ofReal_zero, zero_mul, Pi.zero_apply]

private lemma rigidShear_indep (hp : EvenLogConcaveDensity p) (hb : CubeBase p)
    (hu : ∀ x ∈ openCube d, logRatio p x = 0) {L : Vec d →ₗ[ℝ] Vec k}
    (hL : ∀ x ∈ openCube d, mean (fiber p x) = L x) :
    ProbabilityTheory.IndepFun (fun z : Vec d × Vec k => z.1) (fun z => z.2 - L z.1)
      (densityLaw p) := by
  have : IsFiniteMeasure (densityLaw p) :=
    isFiniteMeasure_withDensity_ofReal (lossFinite_integrable hp).2
  have hLc : Continuous L := L.continuous_of_finiteDimensional
  have hR : Continuous (fun z : Vec d × Vec k => z.2 - L z.1) :=
    continuous_snd.sub (hLc.comp continuous_fst)
  refine (ProbabilityTheory.indepFun_iff_charFunDual_prod measurable_fst.aemeasurable
    hR.measurable.aemeasurable).mpr fun l => ?_
  obtain ⟨α, hα⟩ : ∃ α : StrongDual ℝ (Vec d), α = l.comp (.inl ℝ (Vec d) (Vec k)) := ⟨_, rfl⟩
  obtain ⟨β, hβ⟩ : ∃ β : StrongDual ℝ (Vec k), β = l.comp (.inr ℝ (Vec d) (Vec k)) := ⟨_, rfl⟩
  have hl (x : Vec d) (y : Vec k) : l (x, y) = α x + β y := by
    rw [hα, hβ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
    simp
  have h1 : charFunDual ((densityLaw p).map fun z => (z.1, z.2 - L z.1)) l =
      ∫ z, Complex.exp ((α z.1 : ℂ) * Complex.I) *
        Complex.exp ((β (z.2 - L z.1) : ℂ) * Complex.I) ∂densityLaw p := by
    rw [charFunDual_apply, integral_map (continuous_fst.prodMk hR).measurable.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [hl]
    rw [← Complex.exp_add, Complex.ofReal_add, add_mul]
  have h2 : charFunDual ((densityLaw p).map fun z => z.1) α =
      ∫ z, Complex.exp ((α z.1 : ℂ) * Complex.I) *
        Complex.exp (((0 : StrongDual ℝ (Vec k)) (z.2 - L z.1) : ℂ) * Complex.I)
          ∂densityLaw p := by
    rw [charFunDual_apply, integral_map measurable_fst.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp
  have h3 : charFunDual ((densityLaw p).map fun z => z.2 - L z.1) β =
      ∫ z, Complex.exp (((0 : StrongDual ℝ (Vec d)) z.1 : ℂ) * Complex.I) *
        Complex.exp ((β (z.2 - L z.1) : ℂ) * Complex.I) ∂densityLaw p := by
    rw [charFunDual_apply, integral_map hR.measurable.aemeasurable
      (Continuous.aestronglyMeasurable (by fun_prop))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp
  have m0 : (∫ x, (marginal p x : ℂ) *
      Complex.exp (((0 : StrongDual ℝ (Vec d)) x : ℂ) * Complex.I)) = 1 := by
    have e : (fun x => (marginal p x : ℂ) *
        Complex.exp (((0 : StrongDual ℝ (Vec d)) x : ℂ) * Complex.I)) =
        fun x => (marginal p x : ℂ) := by
      funext x; simp
    rw [e, integral_complex_ofReal, rigidShear_mass hp, Complex.ofReal_one]
  have c0 : (∫ y, Real.cos ((0 : StrongDual ℝ (Vec k)) y - 0) * fiber p 0 y) = 1 := by
    have e : (fun y => Real.cos ((0 : StrongDual ℝ (Vec k)) y - 0) * fiber p 0 y) =
        fun y => fiber p 0 y := by
      funext y; simp
    rw [e]
    exact ((rigidShear_flat hp hb hu).dens 0 rigidShear_zero_mem).mass
  rw [← hα, ← hβ, h1, h2, h3, rigidShear_joint hp hb hu hL, rigidShear_joint hp hb hu hL,
    rigidShear_joint hp hb hu hL, m0, c0, Complex.ofReal_one, mul_one, one_mul]

/-- If the base density is constant, the conditional laws are translates of each other by a
linear function of the base point. Small log-concave perturbations of the density show that the
conditional means are linear and that the characteristic functions of the centered conditional
laws do not depend on the base point. -/
theorem uniform_base_shear (hd : 1 ≤ d) (hk : 1 ≤ k) (hp : EvenLogConcaveDensity p)
    (hb : CubeBase p) (hu : ∀ x ∈ openCube d, logRatio p x = 0) : UniformShear p := by
  have hflat := rigidShear_flat hp hb hu
  obtain ⟨L, hL⟩ := rigidShear_linear (M := fun x => mean (fiber p x))
    (fun a ha b hb' t h0 h1 => rigidShear_mean_affine hflat ha hb' h0 h1)
    (rigidShear_mean_odd hflat)
  exact ⟨rigidShear_base hp hb hu, L, rigidShear_indep hp hb hu hL⟩

end CubeMarginal
