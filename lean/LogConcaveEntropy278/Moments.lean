-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Horizontal

@[expose] public section
noncomputable section
open MeasureTheory Filter LogConcaveEntropy278.Affine
open scoped Topology

namespace LogConcaveEntropy278.Cube

variable {n k : ℕ} {f : Vec n → ℝ} {M : ℝ}

private theorem centered_cov (u : Vec n → ℝ) (hu : (∫ x, u x) = 1)
    (i j : Fin n) (hi : Integrable (fun x => x i * u x))
    (hj : Integrable (fun x => x j * u x)) (hij : Integrable (fun x => x i * x j * u x)) :
    cov u i j = (∫ x, x i * x j * u x) - mean u i * mean u j := by
  have h : Integrable u := Integrable.of_integral_ne_zero (hu ▸ one_ne_zero)
  have e : (fun x => (x - mean u) i * (x - mean u) j * u x) =
      fun x => x i * x j * u x - (x i * u x) * mean u j -
        (x j * u x) * mean u i + u x * (mean u i * mean u j) := by
    funext x
    simp only [Pi.sub_apply]
    ring
  rw [cov, Matrix.of_apply, e, integral_add ((hij.sub' (hi.mul_const _)).sub' (hj.mul_const _))
    (h.mul_const _), integral_sub (hij.sub' (hi.mul_const _)) (hj.mul_const _),
    integral_sub hij (hi.mul_const _), integral_mul_const, integral_mul_const, integral_mul_const, hu]
  unfold mean
  ring

namespace BoundedLaw

theorem integrable_horizontal (hf : BoundedLaw f M) (hk : 1 ≤ k) {g : Vec n → ℝ}
    (hm : Measurable g) (hi : Integrable (fun x => g x * f x)) :
    Integrable (fun x => g x * horizontal (roof f M k) k x) := by
  simp_rw [horizontal, ← mul_div_assoc]
  exact (hf.integrable_weighted hk hm hi).div_const _

theorem tendsto_mean (hf : BoundedLaw f M) (h2 : FiniteSecondMoments f) (i : Fin n) :
    Tendsto (fun k => mean (horizontal (roof f M k) k) i) atTop (𝓝 (mean f i)) :=
  hf.tendsto_horizontal (g := fun x => x i) (by fun_prop) (integrable_coord hf.toLaw h2 i)

theorem tendsto_cov_entry (hf : BoundedLaw f M) (h2 : FiniteSecondMoments f) (i j : Fin n) :
    Tendsto (fun k => cov (horizontal (roof f M k) k) i j) atTop (𝓝 (cov f i j)) := by
  have hi := integrable_coord hf.toLaw h2 i
  have hj := integrable_coord hf.toLaw h2 j
  have hij := integrable_coord_mul hf.toLaw h2 i j
  rw [centered_cov f hf.mass i j hi hj hij]
  have ht := hf.tendsto_horizontal (g := fun x => x i * x j) (by fun_prop) hij
  refine (ht.sub ((hf.tendsto_mean h2 i).mul (hf.tendsto_mean h2 j))).congr' ?_
  filter_upwards [eventually_ge_atTop 1, hf.eventually_mass_pos] with k hk hm
  have hone : (∫ x, horizontal (roof f M k) k x) = 1 := by
    unfold horizontal
    rw [integral_div]
    exact div_self hm.ne'
  exact (centered_cov _ hone i j
    (hf.integrable_horizontal hk (g := fun x => x i) (by fun_prop) hi)
    (hf.integrable_horizontal hk (g := fun x => x j) (by fun_prop) hj)
    (hf.integrable_horizontal hk (g := fun x => x i * x j) (by fun_prop) hij)).symm

theorem tendsto_cov_det (hf : BoundedLaw f M) (h2 : FiniteSecondMoments f) :
    Tendsto (fun k => (cov (horizontal (roof f M k) k)).det) atTop (𝓝 (cov f).det) := by
  have h : Tendsto (fun k i j => cov (horizontal (roof f M k) k) i j)
      atTop (𝓝 (fun i j => cov f i j)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hf.tendsto_cov_entry h2 i j
  have hd : Continuous (fun A : Fin n → Fin n → ℝ => (Matrix.of A).det) :=
    (continuous_matrix fun i j => (continuous_apply j).comp (continuous_apply i)).matrix_det
  exact (hd.tendsto _).comp h

end BoundedLaw
end LogConcaveEntropy278.Cube
