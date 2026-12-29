-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import LogConcaveEntropy278.Prerequisites

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal

namespace CubeMarginal

/-! ### Coordinates, the cube and log-concave densities -/

abbrev Vec (n : ℕ) := Fin n → ℝ
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Squared Euclidean length. The function type `Vec n` carries the sup norm, so
Euclidean lengths are always written with `sqNorm`. -/
def sqNorm {n : ℕ} (x : Vec n) : ℝ := ∑ i, x i ^ 2

/-- The cube `Q = [-1,1]^n`. -/
def cube (n : ℕ) : Set (Vec n) := {x | ∀ i, |x i| ≤ 1}

/-- The interior `(-1,1)^n` of the cube. -/
def openCube (n : ℕ) : Set (Vec n) := {x | ∀ i, |x i| < 1}

/-- The uniform probability on the cube. -/
def cubeProb (n : ℕ) : Measure (Vec n) := ((2 : ℝ≥0∞) ^ n)⁻¹ • volume.restrict (cube n)

/-- Log-concavity of a nonnegative function on a real vector space. -/
def LogConcave {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) : Prop :=
  ∀ x y : E, ∀ t : ℝ, 0 < t → t < 1 → f x ^ (1 - t) * f y ^ t ≤ f ((1 - t) • x + t • y)

/-- An even log-concave probability density. -/
structure EvenLogConcaveDensity {E : Type*} [AddCommGroup E] [Module ℝ E] [MeasureSpace E]
    (f : E → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ f z
  measurable : Measurable f
  logConcave : LogConcave f
  even : ∀ z, f (-z) = f z
  mass : (∫ z, f z) = 1

/-- The probability with Lebesgue density `f`. -/
def densityLaw {E : Type*} [MeasureSpace E] (f : E → ℝ) : Measure E :=
  volume.withDensity fun z => ENNReal.ofReal (f z)

/-! ### Entropy, covariance and the gap -/

/-- Differential entropy with natural logarithms. -/
def entropy {E : Type*} [MeasureSpace E] (f : E → ℝ) : ℝ := -(∫ z, f z * Real.log (f z))

def mean {n : ℕ} (f : Vec n → ℝ) : Vec n := fun i => ∫ x, x i * f x

def cov {n : ℕ} (f : Vec n → ℝ) : Mat n :=
  Matrix.of fun i j => ∫ x, (x i - mean f i) * (x j - mean f j) * f x

/-- The gap `G = 2h - n log 12 - log det Cov` of a density on `ℝⁿ`. -/
def gap {n : ℕ} (f : Vec n → ℝ) : ℝ :=
  2 * entropy f - n * Real.log 12 - Real.log (cov f).det

/-- Coordinates of a point of `ℝᵈ × ℝᵏ`. -/
def jointCoord {d k : ℕ} (z : Vec d × Vec k) : Fin d ⊕ Fin k → ℝ := Sum.elim z.1 z.2

def jointMean {d k : ℕ} (p : Vec d × Vec k → ℝ) : Fin d ⊕ Fin k → ℝ :=
  fun i => ∫ z, jointCoord z i * p z

def jointCov {d k : ℕ} (p : Vec d × Vec k → ℝ) : Matrix (Fin d ⊕ Fin k) (Fin d ⊕ Fin k) ℝ :=
  Matrix.of fun i j => ∫ z, (jointCoord z i - jointMean p i) *
    (jointCoord z j - jointMean p j) * p z

/-- The gap of a density on `ℝᵈ × ℝᵏ`. -/
def jointGap {d k : ℕ} (p : Vec d × Vec k → ℝ) : ℝ :=
  2 * entropy p - (d + k) * Real.log 12 - Real.log (jointCov p).det

/-! ### The marginal, the conditional laws and the loss -/

section Split

variable {d k : ℕ}

/-- Lebesgue density of `X`. -/
def marginal (p : Vec d × Vec k → ℝ) (x : Vec d) : ℝ := ∫ y, p (x, y)

/-- Density of the conditional law `μ_x` of `Y` given `X = x`. -/
def fiber (p : Vec d × Vec k → ℝ) (x : Vec d) (y : Vec k) : ℝ := p (x, y) / marginal p x

/-- Law of `X`. -/
def baseLaw (p : Vec d × Vec k → ℝ) : Measure (Vec d) := densityLaw (marginal p)

/-- Average gap of the conditional laws, `E_ρ G(μ_X)`. -/
def fiberGap (p : Vec d × Vec k → ℝ) : ℝ := ∫ x, gap (fiber p x) ∂baseLaw p

/-- The loss `G(X) + E_ρ G(μ_X) - G(X,Y)`. -/
def loss (p : Vec d × Vec k → ℝ) : ℝ := gap (marginal p) + fiberGap p - jointGap p

/-- Density `ρ` of `X` relative to the uniform probability on the cube. -/
def relDensity (p : Vec d × Vec k → ℝ) (x : Vec d) : ℝ := 2 ^ d * marginal p x

/-- The function `u = log ρ - E log ρ`, with the mean under the uniform probability. -/
def logRatio (p : Vec d × Vec k → ℝ) (x : Vec d) : ℝ :=
  Real.log (relDensity p x) - ∫ z, Real.log (relDensity p z) ∂cubeProb d

/-- The number `ε = -inf u`, with the infimum over the interior of the cube. It is an
extended real, so a logarithm that is unbounded below gives `⊤` and never a small value. -/
def nearness (p : Vec d × Vec k → ℝ) : EReal := ⨆ x ∈ openCube d, ((-logRatio p x : ℝ) : EReal)

/-- The polynomial `D(x) = 3|x|² - d`. -/
def score (x : Vec d) : ℝ := 3 * sqNorm x - d

/-- The number `Δ = -E[D u]`. -/
def Delta (p : Vec d × Vec k → ℝ) : ℝ := -∫ x, score x * logRatio p x ∂cubeProb d

/-- The function `Λ(ε) = ε log⁴(2/ε)`. It is zero at zero. -/
def Lam (ε : ℝ) : ℝ := ε * Real.log (2 / ε) ^ 4

/-- The assumptions on `X` in Theorem 1.1. -/
structure CubeBase (p : Vec d × Vec k → ℝ) : Prop where
  supported : ∀ᵐ x, x ∉ cube d → marginal p x = 0
  positive : ∀ x ∈ openCube d, 0 < marginal p x
  logIntegrable : Integrable (fun x => Real.log (relDensity p x)) (cubeProb d)

/-- Coefficients of the linear regression of `Y` on `X`, `L = Cov(Y,X) (Cov X)⁻¹`. -/
def regression (p : Vec d × Vec k → ℝ) : Matrix (Fin k) (Fin d) ℝ :=
  (jointCov p).submatrix Sum.inr Sum.inl * (cov (marginal p))⁻¹

/-- The covariance of `Y - LX`. -/
def residualCov (p : Vec d × Vec k → ℝ) : Mat k :=
  let r : Vec d × Vec k → Vec k := fun z => z.2 - (regression p).mulVec z.1
  Matrix.of fun i j => ∫ z, (r z i - ∫ w, r w i * p w) * (r z j - ∫ w, r w j * p w) * p z

/-- The conditional mean is a linear function of `X`, almost surely. -/
def LinearMean (p : Vec d × Vec k → ℝ) : Prop :=
  ∃ L : Vec d →ₗ[ℝ] Vec k, ∀ᵐ x ∂baseLaw p, mean (fiber p x) = L x

/-- The conditional covariance is constant, almost surely. -/
def ConstantCov (p : Vec d × Vec k → ℝ) : Prop :=
  ∃ S : Mat k, ∀ᵐ x ∂baseLaw p, cov (fiber p x) = S

/-- `X` is uniform on the cube and `Y - LX` is independent of `X` for a linear map `L`. -/
def UniformShear (p : Vec d × Vec k → ℝ) : Prop :=
  baseLaw p = cubeProb d ∧ ∃ L : Vec d →ₗ[ℝ] Vec k,
    ProbabilityTheory.IndepFun (fun z : Vec d × Vec k => z.1) (fun z => z.2 - L z.1)
      (densityLaw p)

end Split

/-! ### Convex bodies -/

section Bodies

/-- Total variation distance of two densities. -/
def tv {E : Type*} [MeasureSpace E] (f g : E → ℝ) : ℝ := (∫ z, |f z - g z|) / 2

/-- Density of the uniform law on a set of finite positive volume. -/
def unif {E : Type*} [MeasureSpace E] (K : Set E) : E → ℝ :=
  K.indicator fun _ => (volume.real K)⁻¹

/-- A convex body: compact, convex, with nonempty interior. -/
structure ConvexBody {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    (K : Set E) : Prop where
  compact : IsCompact K
  convex : Convex ℝ K
  interior_nonempty : (interior K).Nonempty

variable {d k : ℕ}

/-- The section `K_x`. -/
def fiberSet (K : Set (Vec d × Vec k)) (x : Vec d) : Set (Vec k) := {y | (x, y) ∈ K}

/-- An unnormalized density `e^{-V(x)}` on the points of `K` over the open cube. -/
def rawWeight (K : Set (Vec d × Vec k)) (V : Vec d → ℝ) : Vec d × Vec k → ℝ :=
  {z | z ∈ K ∧ z.1 ∈ openCube d}.indicator fun z => Real.exp (-V z.1)

/-- The probability density proportional to `e^{-V(x)}` on `K`. The boundary of the
cube is a null set, so the values of `V` there are immaterial. -/
def weighted (K : Set (Vec d × Vec k)) (V : Vec d → ℝ) : Vec d × Vec k → ℝ :=
  fun z => rawWeight K V z / ∫ w, rawWeight K V w

/-- The hypotheses of Theorem 1.2 on the body and the weight. -/
structure BodyData (K : Set (Vec d × Vec k)) (V : Vec d → ℝ) : Prop where
  body : ConvexBody K
  symm : ∀ z ∈ K, -z ∈ K
  projection : Prod.fst '' K = cube d
  convex : ConvexOn ℝ (openCube d) V
  even : ∀ x ∈ openCube d, V (-x) = V x
  bounded : ∃ B : ℝ, ∀ x ∈ openCube d, |V x| ≤ B

/-- `K` is a product `Q × B` after the linear shear `y ↦ y - Lx`. -/
def ShearProduct (K : Set (Vec d × Vec k)) : Prop :=
  ∃ (L : Vec d →ₗ[ℝ] Vec k) (B : Set (Vec k)), K = {z | z.1 ∈ cube d ∧ z.2 - L z.1 ∈ B}

/-- The Euclidean unit ball. -/
def ball (n : ℕ) : Set (Vec n) := {x | sqNorm x ≤ 1}

/-- An ellipsoid with nonempty interior and arbitrary center. -/
def Ellipsoid {n : ℕ} (E : Set (Vec n)) : Prop :=
  ∃ (T : Vec n ≃ₗ[ℝ] Vec n) (c : Vec n), E = (fun x => T x + c) '' ball n

/-- A parallelepiped with nonempty interior and arbitrary center. -/
def Parallelepiped {n : ℕ} (P : Set (Vec n)) : Prop :=
  ∃ (T : Vec n ≃ₗ[ℝ] Vec n) (c : Vec n), P = (fun x => T x + c) '' cube n

/-- Gap of the uniform law on a set. -/
def bodyGap {n : ℕ} (K : Set (Vec n)) : ℝ := gap (unif K)

end Bodies

/-! # The five theorems as propositions
In Theorems 1.1, 1.2, 1.3 and 8.1 each constant is chosen before the dimensions and the law, so
it is absolute. In Theorem 9.1 the threshold depends on the bound `r₀` for the dimensions of the
convex factors, and the constant `c` on `r₀` and on the constant `a` of the sectional hypothesis.
-/

/-- The conclusions of Theorem 1.1 for one law, with `ε = nearness p`. -/
structure LiftConclusion {d k : ℕ} (C : ℝ) (p : Vec d × Vec k → ℝ) : Prop where
  loss_nonneg : 0 ≤ loss p
  loss_le : loss p ≤ C * Lam (nearness p).toReal * Delta p
  transfer : fiberGap p + Delta p / 2 ≤ jointGap p
  loss_zero : loss p = 0 ↔ LinearMean p ∧ ConstantCov p
  delta_nonneg : 0 ≤ Delta p
  delta_zero : Delta p = 0 ↔ UniformShear p

/-- Theorem 1.1. -/
def Theorem11 : Prop :=
  ∃ ε₀ C : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ 0 < C ∧
    ∀ (d k : ℕ), 1 ≤ d → 1 ≤ k → ∀ p : Vec d × Vec k → ℝ,
      EvenLogConcaveDensity p → CubeBase p → nearness p ≤ (ε₀ : EReal) → LiftConclusion C p

/-- The conclusions of Theorem 1.2 for one body and weight, with `p` the law of `Z`. -/
structure TransferConclusion {d k : ℕ} (C : ℝ) (K : Set (Vec d × Vec k)) (V : Vec d → ℝ)
    (p : Vec d × Vec k → ℝ) : Prop where
  loss_nonneg : 0 ≤ gap (marginal p) + (∫ x, bodyGap (fiberSet K x) ∂baseLaw p) - jointGap p
  loss_le : gap (marginal p) + (∫ x, bodyGap (fiberSet K x) ∂baseLaw p) - jointGap p ≤
    C * Lam (nearness p).toReal * Delta p
  transfer : (∫ x, bodyGap (fiberSet K x) ∂baseLaw p) + Delta p / 2 ≤ jointGap p
  loss_eq : gap (marginal p) + (∫ x, bodyGap (fiberSet K x) ∂baseLaw p) - jointGap p =
    Real.log (residualCov p).det -
      ∫ x, Real.log (cov (unif (fiberSet K x))).det ∂baseLaw p
  loss_zero : gap (marginal p) + (∫ x, bodyGap (fiberSet K x) ∂baseLaw p) - jointGap p = 0 ↔
    (∃ L : Vec d →ₗ[ℝ] Vec k, ∀ᵐ x ∂baseLaw p, mean (unif (fiberSet K x)) = L x) ∧
      ∃ S : Mat k, ∀ᵐ x ∂baseLaw p, cov (unif (fiberSet K x)) = S
  delta_nonneg : 0 ≤ Delta p
  delta_zero : Delta p = 0 ↔ (∃ c : ℝ, ∀ x ∈ openCube d, V x = c) ∧ ShearProduct K

/-- Theorem 1.2. -/
def Theorem12 : Prop :=
  ∃ ε₀ C : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ 0 < C ∧
    ∀ (d k : ℕ), 1 ≤ d → 1 ≤ k → ∀ (K : Set (Vec d × Vec k)) (V : Vec d → ℝ),
      BodyData K V → nearness (weighted K V) ≤ (ε₀ : EReal) →
        TransferConclusion C K V (weighted K V)

/-! ### Products of sections in a fixed direct sum -/

/-- Coordinates of a direct sum of spaces of dimensions `s i`. -/
abbrev Sum' {ι : Type} (s : ι → ℕ) := (i : ι) → Vec (s i)

/-- For every interior `x` the section is a product of the sets `F i x`, in the fixed
direct sum decomposition given by the linear coordinates `A`. -/
def ProductSections {d k : ℕ} (K : Set (Vec d × Vec k)) {ι : Type} (s : ι → ℕ)
    (A : Sum' s ≃ₗ[ℝ] Vec k) (F : (i : ι) → Vec d → Set (Vec (s i))) : Prop :=
  ∀ x ∈ openCube d, fiberSet K x = A '' {w | ∀ i, w i ∈ F i x}

/-- Infimum of the total variation distances from `p` to the uniform laws on the images
`T(Q × ∏ R_i)`, over the invertible linear maps `T`. -/
def distImages {d k : ℕ} (p : Vec d × Vec k → ℝ) {ι : Type} (s : ι → ℕ)
    (R : (i : ι) → Set (Vec (s i))) : ℝ :=
  ⨅ T : (Vec d × Sum' s) ≃ₗ[ℝ] (Vec d × Vec k),
    tv p (unif (T '' {w | w.1 ∈ cube d ∧ ∀ i, w.2 i ∈ R i}))

/-- Theorem 8.1. All sections are products of ellipsoids. -/
def Theorem81 : Prop :=
  ∃ ε₀ C : ℝ, 0 < ε₀ ∧ 0 < C ∧
    ∀ (d k : ℕ), 1 ≤ d → 1 ≤ k → ∀ (K : Set (Vec d × Vec k)) (V : Vec d → ℝ),
      BodyData K V → nearness (weighted K V) ≤ (ε₀ : EReal) →
      ∀ (n : ℕ) (s : Fin n → ℕ) (A : Sum' s ≃ₗ[ℝ] Vec k) (E : (i : Fin n) → Vec d → Set (Vec (s i))),
        (∀ i, 1 ≤ s i) → ProductSections K s A E → (∀ x ∈ openCube d, ∀ i, Ellipsoid (E i x)) →
          Delta (weighted K V) / 2 ≤ jointGap (weighted K V) - ∑ i, bodyGap (ball (s i)) ∧
          distImages (weighted K V) s (fun i => ball (s i)) ≤ C * Delta (weighted K V) ∧
          (jointGap (weighted K V) = ∑ i, bodyGap (ball (s i)) ↔
            (∃ c : ℝ, ∀ x ∈ openCube d, V x = c) ∧ ShearProduct K)

/-- The reference factors: cubes in the first list and balls in the second. -/
def reference {N m : ℕ} (r : Fin N → ℕ) (l : Fin m → ℕ) :
    (i : Fin N ⊕ Fin m) → Set (Vec (Sum.elim r l i))
  | .inl i => cube (r i)
  | .inr j => ball (l j)

/-- Infimum of the total variation distances from the uniform law on `B` to those on the
parallelepipeds with the same centroid. -/
def boxDist {n : ℕ} (B : Set (Vec n)) : ℝ :=
  ⨅ T : Vec n ≃ₗ[ℝ] Vec n, tv (unif B) (unif ((fun x => T x + mean (unif B)) '' cube n))

/-- Theorem 9.1, first part and stability part, with the equality cases. The last clause is the
converse for every invertible linear image of `Q × ∏ [-1,1]^(r i) × ∏ B_(l j)`. -/
def Theorem91 : Prop :=
  (∀ r₀ : ℕ, 1 ≤ r₀ → ∃ ε₀ : ℝ, 0 < ε₀ ∧
    (∀ (d k : ℕ), 1 ≤ d → 1 ≤ k → ∀ (K : Set (Vec d × Vec k)) (V : Vec d → ℝ),
      BodyData K V → nearness (weighted K V) ≤ (ε₀ : EReal) →
      ∀ (N m : ℕ) (r : Fin N → ℕ) (l : Fin m → ℕ) (A : Sum' (Sum.elim r l) ≃ₗ[ℝ] Vec k)
        (F : (i : Fin N ⊕ Fin m) → Vec d → Set (Vec (Sum.elim r l i))),
        (∀ i, 1 ≤ r i ∧ r i ≤ r₀) → (∀ j, 1 ≤ l j) → ProductSections K (Sum.elim r l) A F →
        (∀ x ∈ openCube d, (∀ i, ConvexBody (F (.inl i) x)) ∧ ∀ j, Ellipsoid (F (.inr j) x)) →
          Delta (weighted K V) / 2 +
              ∫ x, ∑ i, bodyGap (F (.inl i) x) ∂baseLaw (weighted K V) ≤
            jointGap (weighted K V) - ∑ j, bodyGap (ball (l j))) ∧
    ∀ a : ℝ, 0 < a → ∃ c : ℝ, 0 < c ∧
      ∀ (d k : ℕ), 1 ≤ d → 1 ≤ k → ∀ (K : Set (Vec d × Vec k)) (V : Vec d → ℝ),
      BodyData K V → nearness (weighted K V) ≤ (ε₀ : EReal) →
      ∀ (N m : ℕ) (r : Fin N → ℕ) (l : Fin m → ℕ) (A : Sum' (Sum.elim r l) ≃ₗ[ℝ] Vec k)
        (F : (i : Fin N ⊕ Fin m) → Vec d → Set (Vec (Sum.elim r l i))),
        (∀ i, 1 ≤ r i ∧ r i ≤ r₀) → (∀ j, 1 ≤ l j) → ProductSections K (Sum.elim r l) A F →
        (∀ x ∈ openCube d, (∀ i, ConvexBody (F (.inl i) x)) ∧ ∀ j, Ellipsoid (F (.inr j) x)) →
        (∀ x ∈ openCube d, ∀ i, ∀ y ∈ F (.inl i) x,
          (2 : ℝ) • mean (unif (F (.inl i) x)) - y ∈ F (.inl i) x) →
        (∀ᵐ x ∂cubeProb d, ∀ i, boxDist (F (.inl i) x) ≤ a * bodyGap (F (.inl i) x)) →
          c * distImages (weighted K V) (Sum.elim r l) (reference r l) ≤
            jointGap (weighted K V) - ∑ j, bodyGap (ball (l j)) ∧
          (jointGap (weighted K V) = ∑ j, bodyGap (ball (l j)) ↔
            (∃ c' : ℝ, ∀ x ∈ openCube d, V x = c') ∧ ShearProduct K ∧
              ∀ x ∈ openCube d, ∀ i, Parallelepiped (F (.inl i) x))) ∧
  ∀ (d k : ℕ), 1 ≤ d → 1 ≤ k → ∀ (N m : ℕ) (r : Fin N → ℕ) (l : Fin m → ℕ),
    (∀ i, 1 ≤ r i) → (∀ j, 1 ≤ l j) →
    ∀ T : (Vec d × Sum' (Sum.elim r l)) ≃ₗ[ℝ] (Vec d × Vec k),
      jointGap (unif (T '' {w | w.1 ∈ cube d ∧ ∀ i, w.2 i ∈ reference r l i})) =
        ∑ j, bodyGap (ball (l j))

/-- Theorem 1.3. Planar convex bodies without symmetry, and ellipsoids. -/
def Theorem13 : Prop :=
  ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧
    ∀ (d k : ℕ), 1 ≤ d → 1 ≤ k → ∀ (K : Set (Vec d × Vec k)) (V : Vec d → ℝ),
      BodyData K V → nearness (weighted K V) ≤ (ε₀ : EReal) →
      ∀ (N m : ℕ) (l : Fin m → ℕ) (A : Sum' (Sum.elim (fun _ : Fin N => 2) l) ≃ₗ[ℝ] Vec k)
        (F : (i : Fin N ⊕ Fin m) → Vec d → Set (Vec (Sum.elim (fun _ : Fin N => 2) l i))),
        (∀ j, 1 ≤ l j) → ProductSections K (Sum.elim (fun _ : Fin N => 2) l) A F →
        (∀ x ∈ openCube d, (∀ i, ConvexBody (F (.inl i) x)) ∧ ∀ j, Ellipsoid (F (.inr j) x)) →
          c * distImages (weighted K V) (Sum.elim (fun _ : Fin N => 2) l)
              (reference (fun _ : Fin N => 2) l) ≤
            jointGap (weighted K V) - ∑ j, bodyGap (ball (l j)) ∧
          (jointGap (weighted K V) = ∑ j, bodyGap (ball (l j)) ↔
            (∃ c' : ℝ, ∀ x ∈ openCube d, V x = c') ∧ ShearProduct K ∧
              ∀ x ∈ openCube d, ∀ i, Parallelepiped (F (.inl i) x))

/-- The estimates for the base that Section 1 quotes, and the bound of the loss by the gap of `X`. -/
def BaseForm : Prop :=
  ∃ ε₀ C : ℝ, 0 < ε₀ ∧ ε₀ < 1 ∧ 0 < C ∧
    ∀ (d k : ℕ), 1 ≤ d → 1 ≤ k → ∀ p : Vec d × Vec k → ℝ,
      EvenLogConcaveDensity p → CubeBase p → nearness p ≤ (ε₀ : EReal) →
        Delta p ≤ 2 * (nearness p).toReal ∧
        Delta p ≤ 2 * gap (marginal p) ∧
        loss p ≤ C * Lam (nearness p).toReal * gap (marginal p) ∧
        fiberGap p ≤ jointGap p ∧
        (jointGap p = fiberGap p ↔ UniformShear p)

/-- The function `e^{-|y|}` on the set `|x| ≤ 1`, `|y| ≤ R - |x|`, and zero elsewhere. -/
def cutRaw (R : ℝ) (z : Vec 1 × Vec 1) : ℝ :=
  if |z.1 0| ≤ 1 ∧ |z.2 0| ≤ R - |z.1 0| then Real.exp (-|z.2 0|) else 0

/-- The probability density proportional to `cutRaw R`. -/
def cutDensity (R : ℝ) (z : Vec 1 × Vec 1) : ℝ := cutRaw R z / ∫ w, cutRaw R w

/-- The order `Λ(ε)` in Theorem 1.1 is best possible in the plane, relative to `Δ` and to the
gap of `X`. -/
def SharpOrder : Prop :=
  ∃ c : ℝ, 0 < c ∧ (∀ η : ℝ, 0 < η → ∃ R₀ : ℝ, 2 < R₀ ∧ ∀ R : ℝ, R₀ ≤ R →
    EvenLogConcaveDensity (cutDensity R) ∧ CubeBase (cutDensity R) ∧
    0 < nearness (cutDensity R) ∧ nearness (cutDensity R) ≤ (η : EReal) ∧
    0 < Delta (cutDensity R) ∧
    c * Lam (nearness (cutDensity R)).toReal * Delta (cutDensity R) ≤ loss (cutDensity R) ∧
    c * Lam (nearness (cutDensity R)).toReal * gap (marginal (cutDensity R)) ≤
      loss (cutDensity R))

end CubeMarginal
