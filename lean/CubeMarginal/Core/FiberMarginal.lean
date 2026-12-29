-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeLocal.Brunn.PDEFoundation.FunctionalInequalities.PrekopaLeindler.Induction

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CubeMarginal

variable {d k : ℕ} {p : Vec d × Vec k → ℝ} {r : ℝ}

private lemma fiberMarginal_rpow_le_iff {a b c t : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (ht : 0 < t) (ht' : t < 1) :
    ENNReal.ofReal a ^ (1 - t) * ENNReal.ofReal b ^ t ≤ ENNReal.ofReal c ↔
      a ^ (1 - t) * b ^ t ≤ c := by
  rw [ENNReal.ofReal_rpow_of_nonneg ha (sub_nonneg.mpr ht'.le),
    ENNReal.ofReal_rpow_of_nonneg hb ht.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg ha (1 - t)),
    ENNReal.ofReal_le_ofReal_iff hc]

/-- The marginal of a log-concave function is log-concave (Prékopa). -/
theorem marginal_logConcave (hn : ∀ z, 0 ≤ p z) (hm : Measurable p) (hc : LogConcave p)
    (hi : ∀ x, Integrable fun y => p (x, y)) : LogConcave (marginal p) := by
  let F : Vec d → Vec k → ℝ≥0∞ := fun x y => ENNReal.ofReal (p (x, y))
  have hF (x : Vec d) : Measurable (F x) := by
    have hpair : Measurable (fun y : Vec k => (x, y)) := by
      fun_prop
    exact (hm.comp hpair).ennreal_ofReal
  have hInt (x : Vec d) : ENNReal.ofReal (marginal p x) = ∫⁻ y, F x y := by
    exact ofReal_integral_eq_lintegral_ofReal (hi x)
      (Filter.Eventually.of_forall fun y => hn (x, y))
  have hnn (x : Vec d) : 0 ≤ marginal p x := by
    unfold marginal
    exact integral_nonneg fun y => hn (x, y)
  intro x x' t ht ht'
  let z : Vec d := (1 - t) • x + t • x'
  have ht_eq : 1 - (1 - t) = t := by ring
  have hcombo : ∀ u v : Vec k,
      F x u ^ (1 - t) * F x' v ^ (1 - (1 - t)) ≤
        F z ((1 - t) • u + (1 - (1 - t)) • v) := by
    intro u v
    rw [ht_eq]
    exact (fiberMarginal_rpow_le_iff (hn (x, u)) (hn (x', v))
      (hn (z, (1 - t) • u + t • v)) ht ht').mpr
        (hc (x, u) (x', v) t ht ht')
  have hPL := PDE.PrekopaLeindlerProof.ennreal_vec k (l := 1 - t)
    (sub_pos.mpr ht') (sub_lt_self 1 ht) (hF x) (hF x') (hF z) hcombo
  rw [ht_eq] at hPL
  apply (fiberMarginal_rpow_le_iff (hnn x) (hnn x') (hnn z) ht ht').mp
  rw [hInt x, hInt x', hInt z]
  exact hPL

end CubeMarginal
