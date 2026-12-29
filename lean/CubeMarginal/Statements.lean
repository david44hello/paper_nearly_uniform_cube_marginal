-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.AllMain
public import CubeMarginal.Inputs.Proved
public import CubeMarginal.BaseForm
public import CubeMarginal.Sharpness

@[expose] public section
namespace CubeMarginal

/-- Theorem 1.1. Let d, k ≥ 1 and let (X,Y) have an even log-concave probability density on
ℝᵈ × ℝᵏ. Assume that X is supported on the cube Q = [-1,1]ᵈ, that its density ρ relative to the
uniform probability on Q is positive in the interior of Q and that log ρ is integrable for this
probability. There are absolute constants 0 < ε₀ < 1 and C > 0 such that ε ≤ ε₀ implies the
following. The loss G(X) + E_ρ G(μ_X) - G(X,Y) lies between 0 and C Λ(ε) Δ, and
G(X,Y) ≥ E_ρ G(μ_X) + Δ/2. The loss is zero exactly when the conditional mean of Y is linear in X
and the conditional covariance is constant, almost surely. The number Δ is nonnegative, and it is
zero exactly when X is uniform on Q and Y - LX is independent of X for some linear map L. -/
theorem log_concave_pairs : Theorem11 := lift Inputs.songZhang

/-- Theorem 1.2. Let d, k ≥ 1, let K = -K be a convex body in ℝᵈ × ℝᵏ whose projection to ℝᵈ is
the cube Q, and let V be an even bounded convex function on the interior of Q. Let Z = (X,Y) have
density proportional to e^{-V(x)} on K. There are absolute constants 0 < ε₀ < 1 and C > 0 such that
ε ≤ ε₀ implies the following. The loss G(X) + E_ρ G(K_X) - G(Z) lies between 0 and C Λ(ε) Δ, and
G(Z) ≥ E_ρ G(K_X) + Δ/2. The loss equals log det Cov(Y - LX) - E_ρ log det Cov(Y | X) for the
regression matrix L = Cov(Y,X) (Cov X)⁻¹. It is zero exactly when the conditional mean is linear and
the conditional covariance is constant, almost surely. The number Δ is nonnegative, and it is zero
exactly when V is constant on the interior of Q and K is a product after a linear shear
y ↦ y - Lx. -/
theorem convex_bodies : Theorem12 := transfer_of_lift log_concave_pairs

/-- Theorem 1.3. Let K, V, Z and ε be as in Theorem 1.2. Suppose that in one fixed direct sum
decomposition of ℝᵏ the section over every interior point of Q is a product of N planar convex
bodies and m ellipsoids of dimensions l_j ≥ 1. No symmetry of the planar bodies is assumed, and N
or m may be zero. Put P = Q × [-1,1]^{2N} × ∏ B_{l_j}. There are absolute constants ε₀, c > 0 such
that ε ≤ ε₀ implies the following. We have G(Z) - ∑ G(B_{l_j}) ≥ c inf_T TV(Z, U_{TP}), where T
ranges over the invertible linear maps. For ε ≤ ε₀ the left side is zero exactly when V is constant
on the interior of Q, K is a product after a linear shear and every planar factor over the interior
is a parallelogram. -/
theorem planar_and_ellipsoid_sections : Theorem13 := skew_of_transfer convex_bodies

/-- Theorem 8.1. Let K, V, Z, ε and Δ be as in Theorem 1.2. Suppose that in fixed direct sum
coordinates of ℝᵏ the section over every interior point of Q is a product of ellipsoids of
dimensions k_i ≥ 1. Put P = Q × ∏ B_{k_i}. There are absolute constants ε₀, C > 0 such that ε ≤ ε₀
implies the following. We have G(Z) - ∑ G(B_{k_i}) ≥ Δ/2 and inf_L TV(Z, U_{LP}) ≤ C Δ, where L
ranges over the invertible linear maps. For ε ≤ ε₀ equality G(Z) = ∑ G(B_{k_i}) holds exactly when
V is constant on the interior of Q and K is a product after a linear shear. -/
theorem ellipsoid_sections : Theorem81 := balls_of_transfer convex_bodies

/-- Theorem 9.1. Let K, V, Z, ε and Δ be as in Theorem 1.2 and let r ≥ 1. Suppose that in one
fixed direct sum decomposition of ℝᵏ the section over every interior point of Q is a product of N
convex bodies K_{i,x} of dimensions between 1 and r and m ellipsoids of dimensions l_j ≥ 1, where N
or m may be zero. There is ε_r > 0 depending only on r such that ε ≤ ε_r implies
G(Z) - ∑ G(B_{l_j}) ≥ Δ/2 + E_ρ ∑ G(K_{i,X}). Suppose in addition that every K_{i,x} is symmetric
about its centroid and that for almost every x its total variation distance to the parallelepipeds
with the same centroid is at most A G(K_{i,x}), where A > 0. Then ε ≤ ε_r also implies
G(Z) - ∑ G(B_{l_j}) ≥ c inf_L TV(Z, U_{LP}) for P = Q × ∏ [-1,1]^{k_i} × ∏ B_{l_j}, with c > 0
depending only on r and A and with L ranging over the invertible linear maps. For ε ≤ ε_r and under
these additional hypotheses the left side is zero exactly when V is constant on the interior of Q,
K is a product after a linear shear and every K_{i,x} is a parallelepiped. Conversely, for the
uniform law on any invertible linear image of P the gap equals ∑ G(B_{l_j}). -/
theorem bounded_sections : Theorem91 := alignment_of_transfer convex_bodies

/-- The form of the bounds in the abstract and after Theorem 1.1. Let (X,Y) be as in Theorem 1.1.
There are absolute constants 0 < ε₀ < 1 and C > 0 such that ε ≤ ε₀ implies Δ ≤ 2ε, Δ ≤ 2 G(X) and
G(X) + E_ρ G(μ_X) - G(X,Y) ≤ C Λ(ε) G(X). For ε ≤ ε₀ we also have G(X,Y) ≥ E_ρ G(μ_X), with
equality exactly when X is uniform on Q and Y - LX is independent of X for some linear map L. -/
theorem loss_by_base_gap : BaseForm := baseForm_of_lift log_concave_pairs

/-- Section 7, the planar example. For R > 2 let (X,Y) have density proportional to e^{-|y|} on the
set |x| ≤ 1, |y| ≤ R - |x|. There is an absolute c > 0 such that for all large R this density
satisfies the assumptions of Theorem 1.1 with ε > 0 and Δ > 0, and the loss is at least c Λ(ε) Δ and
at least c Λ(ε) G(X), while ε tends to zero as R grows. So the order Λ(ε) in Theorem 1.1 is best
possible. -/
theorem planar_sharpness : SharpOrder := sharp_order

end CubeMarginal
