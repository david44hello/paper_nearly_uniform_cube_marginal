<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

All main theorems of the paper are proved using only Lean's three standard axioms, with no external results assumed.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean checked the proofs of the five theorems, of the bound by the gap of X and of the planar example of Section 7. | Passed |
| nanoda | A separate kernel checked the exported proofs of the seven comparison declarations. | Passed |
| Comparator | The seven proved declarations match their Lean statements in `RegistryChallenge.lean`. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_nearly_uniform_cube_marginal/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# A Nearly Uniform Cube Projection Carries the Sharp Slicing Bound from the Sections to the Whole Symmetric Convex Body

Dave Goel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_nearly_uniform_cube_marginal).

## Results

For a random vector in ℝⁿ the gap G is twice the differential entropy minus n log 12 minus the logarithm of the covariance determinant, with natural logarithms. The pair (X,Y) takes values in ℝᵈ × ℝᵏ with d, k ≥ 1. The law of X lives on the cube Q = [−1,1]ᵈ. The number ε is the uniform mean of the logarithm of its density minus the infimum of this logarithm over the interior. Δ is minus the uniform mean of (3|x|² − d) log ρ(x), and Λ(ε) = ε log⁴(2/ε). The loss is G(X) plus the average gap of the conditional laws of Y minus G(X,Y). All constants are absolute unless a dependence is named.

* **Theorem 1.1, log-concave densities.** The probability density of (X,Y) is even and log-concave, X is supported on Q, its density is positive in the interior and the logarithm of this density is integrable over Q. If ε is below an absolute threshold, the loss lies between 0 and C Λ(ε) Δ, and G(X,Y) is at least the average conditional gap plus Δ/2. For these ε the loss is zero exactly when the conditional mean of Y is linear in X and the conditional covariance is constant, almost surely. Δ is nonnegative, and it is zero exactly when X is uniform and Y − LX is independent of X for some linear map L.
* **Theorem 1.2, convex bodies.** The same bounds hold for an origin-symmetric convex body with projection Q and a density proportional to exp(−V(x)) on it, where V is even, bounded and convex on the interior of Q, again for ε below an absolute threshold. The loss has the exact covariance formula of the paper. Δ is zero exactly when V is constant on the interior of Q and the body is a product after a linear shear. The next three theorems concern the bodies and densities of Theorem 1.2.
* **Theorem 1.3, planar and ellipsoidal sections.** For ε below an absolute threshold and sections over the interior that are products of planar convex bodies and ellipsoids in one fixed direct sum, the excess of the gap over that of the reference product controls the total variation distance to its invertible linear images. The planar bodies need no symmetry. For these ε the zero cases are characterized.
* **Theorem 8.1, ellipsoidal sections.** For ε below an absolute threshold and sections over the interior that are products of ellipsoids in one fixed direct sum, the excess is at least Δ/2 and the distance is at most C Δ. For these ε the equality cases are characterized.
* **Theorem 9.1, sections of bounded dimension.** The sections over the interior are products of convex bodies of dimensions from 1 to r and ellipsoids in one fixed direct sum, and ε is below a threshold that depends only on r. The lower bound by Δ/2 plus the average gaps of the convex factors needs no symmetry of these factors. Now suppose that each convex factor is symmetric about its centroid and that for almost every x its total variation distance to the parallelepipeds with the same centroid is at most A > 0 times its gap. Then the excess controls the distance with a constant that depends only on r and A. The zero cases are characterized under these assumptions, and the converse holds for every invertible linear image of the reference product.
* **The bound by the gap of X.** Under the assumptions of Theorem 1.1 and for ε below an absolute threshold we have Δ ≤ 2ε and Δ ≤ 2G(X), and the loss is at most C Λ(ε) G(X). For these ε the gap of (X,Y) is also at least the average conditional gap, with equality exactly when X is uniform on Q and Y − LX is independent of X for some linear map L.
* **Best possible order.** For the planar density proportional to exp(−|y|) on |x| ≤ 1, |y| ≤ R − |x| the loss is at least a positive absolute multiple of Λ(ε) Δ and of Λ(ε) G(X) for all large R, while ε tends to zero.

The second example of Section 7, with uniform laws on bodies of growing dimension, is not formalized. Some lemmas of the paper appear in a different form, because the Lean proof takes a different route in several places. The [guide](WHAT_TO_READ.md) describes them, and the [claim map](CLAIM_MAP.tsv) lists the statements. The sharp slicing conjecture for symmetric bodies remains open.

## Assumptions and sources

There are no assumed theorems, no added axioms and no unchecked numerical inputs. The paper cites Song and Zhang for a dimension-free Poincaré inequality of isotropic log-concave laws. Here this inequality is proved, too. The proof comes from the KLS project in Lean Pool, which formalizes the bound of Bizeul, Klartag and Lehec. The duality theorem for the quadratic transport cost, the Brunn–Minkowski and Prékopa–Leindler inequalities and the planar stability lemma of the companion paper also have proofs in this source tree.

The [notices](../NOTICE) credit the authors of the included contributions from Lean Pool, TauCeti, formal-papers, EllipticRegularityLean, log-rank and lean-empirical-process. Their license texts are in [licenses/](licenses/).

## How to verify

Install [Elan](https://github.com/leanprover/elan), Git and Python 3. Use the pinned Lean and Mathlib versions in this directory. In a fresh checkout, from `lean/`, run

```sh
lake exe cache get
./scripts/check.sh
```

The script builds the solution, checks the seven axiom reports and runs Lake Comparator. A successful comparison ends with `Your solution is okay!` and exit status zero. The seven open bodies in [RegistryChallenge.lean](RegistryChallenge.lean) are the statements used for comparison. The proof library and [RegistrySolution.lean](RegistrySolution.lean) do not import them.

Copyright (C) Dave Goel 2026–now. All rights reserved for the original Lean work and documentation. See [LICENSE](../LICENSE).
