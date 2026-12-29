# A guide to the Lean proofs

Dave Goel

## Start with the statements

[Definitions.lean](CubeMarginal/Definitions.lean) holds every definition that the compared theorems use, and the theorems as propositions. [Statements.lean](CubeMarginal/Statements.lean) links each of them to its proof. The comments there name all hypotheses.

Points of ℝⁿ are functions on `Fin n`. This type carries the sup norm in Mathlib, so Euclidean lengths are written with `sqNorm`. A law is given by its Lebesgue density. `marginal p` is the density of X and `fiber p x` that of the conditional law of Y given X = x. `nearness p` is the number ε. It is an extended real number, so a logarithm of the density that is unbounded below gives ∞ and never a small value. `Delta p` is Δ, `Lam` is Λ, and `loss p` is G(X) plus the average conditional gap minus G(X,Y). `weighted K V` is the density proportional to exp(−V(x)) on the part of K over the open cube. The rest of K is a null set. `ShearProduct K` says that K is a product of Q with a fixed set after a linear shear y ↦ y − Lx. `distImages` is the infimum of total variation distances over all invertible linear images of a reference product.

In Lean an integral that does not converge has the value zero. Under the assumptions of Theorem 1.1 and for finite ε the theorem `finite_integrals` in [LossFinite.lean](CubeMarginal/Core/LossFinite.lean) proves that the integrals for the entropies of (X,Y) and X, for the second moments and for the averages of the conditional gap and of the logarithm of the conditional covariance determinant converge. It also proves that all these covariances are positive definite, for the conditional laws almost surely. The theorem `weighted_spec` in [BodiesLaw.lean](CubeMarginal/Core/BodiesLaw.lean) shows that the laws of Theorem 1.2 satisfy the assumptions of Theorem 1.1, with the uniform laws on the sections as conditional laws.

Each threshold and constant in `Theorem11`, `Theorem12`, `Theorem13` and `Theorem81` is chosen before the dimensions and the law, so it is absolute. In `Theorem91` the threshold is chosen after the bound for the dimensions, and the second constant after the threshold and the constant A of the sectional hypothesis. As in the paper, the equality cases are stated for ε below the threshold. The exact formula for the loss, its sign and its zero cases also hold without a threshold, whenever ε is finite. See `loss_eq`, `loss_nonneg` and `loss_eq_zero_iff` in the files LossIdentity.lean and LossZero.lean of [Core](CubeMarginal/Core).

[Examples.lean](CubeMarginal/Examples.lean) gives, for every positive threshold, a planar hexagon that satisfies the assumptions of Theorems 1.1, 1.2 and 8.1 and has Δ > 0. So the assumptions can be met away from the equality cases.

## The route of the proof

[AllMain.lean](CubeMarginal/Core/AllMain.lean) derives the five theorems from one Poincaré inequality, and [Proved.lean](CubeMarginal/Inputs/Proved.lean) supplies this inequality. The files below are in [Core](CubeMarginal/Core).

* **Order of the theorems.** The paper proves Theorem 1.2 for bodies first and passes to densities by adding cube coordinates. Here Theorem 1.1 is proved directly for log-concave densities in Main.lean, and Theorem 1.2 is its special case for the law on the body (BodiesTransfer.lean). There is no approximation of densities by bodies.
* **Estimates on the cube.** SignedVector.lean proves the linear face estimate of Lemma 2.1 for twice continuously differentiable functions. The vector case follows from the scalar one by random signs. BaseFirst.lean, BaseGap.lean, BaseTv.lean and BaseTail.lean contain the estimates of Lemma 2.2 for functions that are even, concave and at least −ε on a slightly larger open cube, with uniform mean zero on Q. SmoothFace.lean has the first estimate for smooth functions on the cube itself, which the products of sections use.
* **The random chord.** Kernel.lean constructs the pair of points of Lemma 3.1 and proves the properties that the comparison uses. The estimate for exponents slightly above two does not use interpolation between exponents. It tests the operator of the midpoint defect against a power of the function (KernelPower.lean).
* **Transport between sections.** The files whose names begin with Smooth, except SmoothFace.lean, treat smooth potentials along a line of sections. The Poincaré inequality bounds the centered speed. A step of the flow is an explicit map with a dominated limit, so neither elliptic regularity nor a Hamilton–Jacobi equation occurs. OptimalPlan.lean states the duality theorem for the quadratic cost with attainment, and Midpoint.lean bounds the density of the midpoint of an optimal pair. PerturbLaw.lean compares the moments of a law with those of a law that it nearly dominates. Lemma 4.1 itself, with its nonsmooth families of bodies, is not stated in the library.
* **Comparison on the chord.** The files whose names begin with Compare contain the moment estimates of Section 5, and the three files MatrixLogFirst.lean, MatrixLogSecond.lean and MatrixLogContinuous.lean treat the logarithms of covariance matrices that need not commute. LossIdentity.lean bounds the loss by the cost of the conditional means and covariances. The cost of an exceptional set is absorbed by Young's inequality with a weight depending on Λ(ε).
* **Passage to the whole cube.** The estimates are proved over slightly smaller cubes. ExhaustRegular.lean shows that the laws over smaller cubes satisfy the hypotheses, ExhaustLimit.lean that the quantities in the final inequalities converge, and Main.lean passes to the limit. LevelData.lean and LevelLimit.lean do the same for products of sections.
* **Equality.** LossZero.lean uses strict concavity of the logarithm of the determinant. RigidShear.lean shows that a uniform X makes the conditional laws translates of each other. It perturbs the density by small log-concave factors and compares characteristic functions.
* **Products of sections.** BallsMain.lean proves Theorem 8.1, AlignMain.lean Theorem 9.1 and SkewMain.lean Theorem 1.3. SkewPlane.lean contains Lemma 10.1 for planar convex bodies without symmetry. Its proof uses the planar stability lemma for symmetric bodies from the companion paper on parallel sections, which is proved in the folder [Fibers](Fibers).

[BaseForm.lean](CubeMarginal/BaseForm.lean) proves the bound by the gap of X, and [Sharpness.lean](CubeMarginal/Sharpness.lean) treats the planar density of Section 7. The asymptotic constants of that section are not stated. Lean proves the lower bound by a positive absolute multiple of Λ(ε) Δ and of Λ(ε) G(X). The second example of Section 7, with bodies of growing dimension, is not formalized.

## The Poincaré inequality

The paper cites Song and Zhang, arXiv:2610.01447v3, Theorem 6.1. [Published.lean](CubeMarginal/Inputs/Published.lean) states the inequality in the form that the proof uses, for isotropic log-concave densities and bounded smooth functions with bounded gradient. The theorem `songZhang` in Proved.lean proves it from the KLS project in [LeanPool/KLS](LeanPool/KLS). That project formalizes the bound of Bizeul, Klartag and Lehec, arXiv:2610.05474. The bridge changes coordinates to Euclidean space, checks the moments and treats dimension zero separately.

## Libraries in this folder

* [CubeMarginal](CubeMarginal) is the proof for this paper. Its subfolder External/Duality contains results of Tetsuya Kaji on quadratic transport duality.
* [LogConcaveEntropy278](LogConcaveEntropy278) contains entropy identities, marginals and moments of log-concave densities. It also approximates densities by convex bodies, which this proof does not use. Its subfolder Port has declarations from TauCeti and from formal-papers.
* [CubeLocal](CubeLocal) comes from the Lean proof of the paper on local maximality of the cube. It contains the face estimates and the Brunn–Minkowski and Prékopa–Leindler inequalities.
* [Fibers](Fibers) contains parts of the Lean proof of the companion paper on parallel sections.
* [LeanPool](LeanPool) and [TauCeti](TauCeti) contain the KLS project and its dependencies.

The [notices](../NOTICE) give authors, revisions and licenses.

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## Checks

[PrintAxioms.lean](PrintAxioms.lean) prints the axioms of the compared theorems. Only Lean's three standard axioms appear. [check.sh](scripts/check.sh) builds the proofs, tests this report and runs Lake Comparator with [comparator.json](comparator.json). Comparator checks that the proved theorems are the ones stated in [RegistryChallenge.lean](RegistryChallenge.lean), which imports only Mathlib. In a separate run nanoda checked the exported proofs.
