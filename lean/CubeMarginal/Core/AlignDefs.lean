-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import CubeMarginal.Core.Basic
public import CubeMarginal.Definitions

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal Pointwise

namespace CubeMarginal

/-! # Notation for the stability theorems (Sections 8 to 10) -/

/-- Euclidean length. -/
def eLen {m : ℕ} (v : Vec m) : ℝ := Real.sqrt (sqNorm v)

/-- The entries of a square matrix as a vector, so `sqNorm (flat A) = frobSq A`. -/
def flat {m : ℕ} (A : Mat m) : Vec (m * m) :=
  fun p => A (finProdFinEquiv.symm p).1 (finProdFinEquiv.symm p).2

/-! ### Face weights -/

/-- The weight `1 - x_i²`. -/
def edge {d : ℕ} (x : Vec d) (i : Fin d) : ℝ := 1 - x i ^ 2

/-- Second derivative of a scalar function as a bilinear form. -/
def hess {d : ℕ} (g : Vec d → ℝ) (x v w : Vec d) : ℝ := fderiv ℝ (fderiv ℝ g) x v w

/-- The slope of the face estimate, in a form without derivatives. -/
def slope {d : ℕ} (g : Vec d → ℝ) (i : Fin d) : ℝ :=
  15 / 2 * ∫ x, x i * (1 - x i ^ 2) * g x ∂cubeProb d

/-- The affine part with these slopes. -/
def facePart {d m : ℕ} (F : Vec d → Vec m) (x : Vec d) : Vec m :=
  fun j => (∫ y, F y j ∂cubeProb d) + ∑ i, slope (fun y => F y j) i * x i

/-- The weighted curvature `-tr(W ∇²w W)`. -/
def faceCurv {d : ℕ} (w : Vec d → ℝ) (x : Vec d) : ℝ :=
  -∑ i, edge x i ^ 2 * hess w x (Pi.single i 1) (Pi.single i 1)

/-- The midpoint defect of a function. -/
def midGap {d : ℕ} (l : Vec d → ℝ) (a b : Vec d) : ℝ := l (mid (a, b)) - (l a + l b) / 2

/-! ### Blocks -/

section Blocks

variable {d : ℕ} {ι : Type} [Fintype ι] {s q : ι → ℕ}

/-- Total length of the shape vectors. -/
def blockLen (T : (i : ι) → Vec d → Vec (s i)) (x : Vec d) : ℝ :=
  Real.sqrt (∑ i, sqNorm (T i x))

/-- Smooth data of finitely many blocks. The first and second derivatives of the shapes `T i`
and the second derivatives of the vectors `G i` are controlled by the curvature of `l i`. -/
structure SmoothBlocks (c ε : ℝ) (u : Vec d → ℝ) (l : ι → Vec d → ℝ)
    (T : (i : ι) → Vec d → Vec (s i)) (G : (i : ι) → Vec d → Vec (q i)) : Prop where
  smooth_u : ContDiff ℝ 2 u
  smooth_l : ∀ i, ContDiff ℝ 2 (l i)
  smooth_T : ∀ i, ContDiff ℝ 2 (T i)
  smooth_G : ∀ i, ContDiff ℝ 2 (G i)
  even_u : ∀ x ∈ cube d, u (-x) = u x
  even_l : ∀ i, ∀ x ∈ cube d, l i (-x) = l i x
  even_T : ∀ i, ∀ x ∈ cube d, T i (-x) = T i x
  mean_u : (∫ x, u x ∂cubeProb d) = 0
  mean_l : ∀ i, (∫ x, l i x ∂cubeProb d) = 0
  mean_T : ∀ i j, (∫ x, T i x j ∂cubeProb d) = 0
  lower : ∀ x ∈ cube d, -ε ≤ u x
  rest : ∀ x ∈ cube d, ∀ v, hess u x v v ≤ ∑ i, hess (l i) x v v
  concave : ∀ i, ∀ x ∈ cube d, ∀ v, hess (l i) x v v ≤ 0
  first : ∀ i, ∀ x ∈ cube d, ∀ v, sqNorm (fderiv ℝ (T i) x v) ≤ c * -hess (l i) x v v
  second : ∀ i, ∀ x ∈ cube d, ∀ v,
    eLen (fun j => hess (fun y => T i y j) x v v) ≤ c * -hess (l i) x v v
  third : ∀ i, ∀ x ∈ cube d, ∀ v,
    eLen (fun j => hess (fun y => G i y j) x v v) ≤
      c * Real.exp (c * eLen (T i x)) * -hess (l i) x v v

/-- The same data without derivatives, on a cube larger than `Q`. The inequalities are only
asked for short chords. -/
structure LocalBlocks (c ε r : ℝ) (u : Vec d → ℝ) (l : ι → Vec d → ℝ)
    (T : (i : ι) → Vec d → Vec (s i)) (G : (i : ι) → Vec d → Vec (q i)) : Prop where
  profile : EvenProfile u ε r
  concave : ∀ i, ConcaveOn ℝ (box d r) (l i)
  rest : ConcaveOn ℝ (box d r) fun x => u x - ∑ i, l i x
  even_l : ∀ i, ∀ x ∈ box d r, l i (-x) = l i x
  even_T : ∀ i, ∀ x ∈ box d r, T i (-x) = T i x
  mean_l : ∀ i, (∫ x, l i x ∂cubeProb d) = 0
  mean_T : ∀ i j, (∫ x, T i x j ∂cubeProb d) = 0
  cont_T : ∀ i, ContinuousOn (T i) (box d r)
  cont_G : ∀ i, ContinuousOn (G i) (box d r)
  near : ∀ i, ∀ x ∈ box d r, ∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ box d r, ∀ b ∈ box d r,
    ‖a - x‖ < δ → ‖b - x‖ < δ →
      sqNorm (T i a - T i b) ≤ c * midGap (l i) a b ∧
      eLen (T i a + T i b - (2 : ℝ) • T i (mid (a, b))) ≤ c * midGap (l i) a b ∧
      eLen (G i a + G i b - (2 : ℝ) • G i (mid (a, b))) ≤
        c * Real.exp (c * eLen (T i (mid (a, b)))) * midGap (l i) a b

/-- The conclusion for the blocks: all sums are at most `C Δ`. -/
structure BlockBound (C : ℝ) (u : Vec d → ℝ) (l : ι → Vec d → ℝ)
    (T : (i : ι) → Vec d → Vec (s i)) (G : (i : ι) → Vec d → Vec (q i)) : Prop where
  logs : ∑ i, (∫ x, |l i x| ∂cubeProb d) ≤ C * deltaOf u
  shapes : ∑ i, (∫ x, eLen (T i x) ∂cubeProb d) ≤ C * deltaOf u
  vectors : ∑ i, (∫ x, eLen (G i x - facePart (G i) x) ∂cubeProb d) ≤ C * deltaOf u
  large : (∫ x, Real.exp (u x) * max (blockLen T x - 1 / 2) 0 ^ 2 ∂cubeProb d) ≤
    C * deltaOf u ^ 2

end Blocks

/-! ### Moving sections -/

section Moving

variable {d m : ℕ}

/-- Logarithm of the volume of the section. -/
def volLog (F : Vec d → Set (Vec m)) (x : Vec d) : ℝ := Real.log (volume.real (F x))

def secMean (F : Vec d → Set (Vec m)) (x : Vec d) : Vec m := mean (unif (F x))

/-- Logarithm of the covariance of the section, as a vector. -/
def secLog (F : Vec d → Set (Vec m)) (x : Vec d) : Vec (m * m) := flat (matLog (cov (unif (F x))))

/-- The centered fourth moments of the uniform law on a set, as a vector. -/
def fourth (B : Set (Vec m)) : Vec (m ^ 4) :=
  fun p => ∫ y, (∏ j : Fin 4, (y (finFunctionFinEquiv.symm p j) -
    mean (unif B) (finFunctionFinEquiv.symm p j))) * unif B y

open Classical in
/-- The mean, and for a block of bounded dimension also the fourth moments. -/
def secVec (bounded : Prop) (F : Vec d → Set (Vec m)) (x : Vec d) : Vec (m + m ^ 4) :=
  Fin.append (secMean F x) (if bounded then fourth (F x) else 0)

/-- Convex bodies over the box of half side `r`, with the convex inclusion along segments
and with opposite sections over opposite points. -/
structure MovingBody (r : ℝ) (F : Vec d → Set (Vec m)) : Prop where
  body : ∀ x ∈ box d r, ConvexBody (F x)
  moving : ∀ a ∈ box d r, ∀ b ∈ box d r, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ F a, ∀ z ∈ F b,
    (1 - t) • y + t • z ∈ F ((1 - t) • a + t • b)
  symm : ∀ x ∈ box d r, ∀ y, y ∈ F x ↔ -y ∈ F (-x)

/-- The section after a linear change `A` of its coordinates and the shear `L`. -/
def adjust (A : Vec m ≃ₗ[ℝ] Vec m) (L : Vec d →ₗ[ℝ] Vec m) (F : Vec d → Set (Vec m))
    (x : Vec d) : Set (Vec m) := (fun y => A y - L x) '' F x

/-- The ball of covariance the identity. -/
def stdBall (m : ℕ) : Set (Vec m) := {x | sqNorm x ≤ m + 2}

/-- The cube of covariance the identity, turned by `O`. -/
def stdCube {m : ℕ} (O : Mat m) : Set (Vec m) :=
  (fun x => O.mulVec x) '' {x | ∀ i, |x i| ≤ Real.sqrt 3}

/-- The area gained by averaging a planar body with its reflection. -/
def skew (B : Set (Vec 2)) : ℝ := volume.real ((1 / 2 : ℝ) • (B - B)) / volume.real B - 1

/-- The part of the body over `sQ`, rescaled to `Q`. -/
def shrink {k : ℕ} (s : ℝ) (K : Set (Vec d × Vec k)) : Set (Vec d × Vec k) :=
  {z | z.1 ∈ cube d ∧ (s • z.1, z.2) ∈ K}

end Moving

end CubeMarginal
