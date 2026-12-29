# A Nearly Uniform Cube Projection Carries the Sharp Slicing Bound from the Sections to the Whole Symmetric Convex Body

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-29)  
**Permanent record:** https://mathpreprints.org/PWRFP.PZNXV  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25763906  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25675794

## Abstract

The entropy form of the sharp slicing conjecture for symmetric convex bodies states that the gap G(Z) = 2h(Z) − n log 12 − log det Cov(Z) is never negative when the random vector Z in ℝ^n has an even log-concave density, where h is the differential entropy. The gap is zero for the uniform law on a cube. We split Z = (X, Y) and compare its gap with the gap of X plus the average gap of the conditional laws of Y given X. The difference between this sum and G(Z) is a nonnegative loss. It equals the log determinant of the covariance left after linear regression of Y on X minus the mean log determinant of the conditional covariance of Y given X. Suppose that X is supported on a cube, with density ρ relative to the uniform probability there, and let ε be the uniform mean of log ρ minus its infimum over the interior of the cube. We prove that for 0 < ε ≤ ε_* the loss is at most C ε log^4(2/ε) G(X), where the constants ε_* > 0 and C do not depend on the dimensions of X and Y. The order of this bound is best possible already for densities in the plane. It follows that the gap of Z is at least the average conditional gap, and strictly larger unless X is uniform and Y − LX is independent of X for some linear map L. The conditional laws need not be symmetric, and their gaps may be negative. For uniform laws on centrally symmetric convex bodies with such a projection we also obtain linear stability, when the sections are products of planar convex bodies and ellipsoids in fixed complementary subspaces. The gap minus that of the corresponding product P of a cube and Euclidean balls is then at least an absolute constant times the total variation distance to the uniform laws on linear images of P. The planar factors need not be centrally symmetric. The conjecture remains open in general.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_nearly_uniform_cube_marginal/tree/main/lean

All main theorems of version 2 of the paper (Theorems 1.1, 1.2, 1.3, 8.1, and 9.1, together with the abstract's bound of the loss by `G(X)` and the planar sharpness example of Section 7; 7 compared declarations in all, plus 15 supporting library results) are proved unconditionally in Lean 4 (`v4.37.1`) using only Lean's three standard axioms, with no assumed external theorems, no custom axioms, and no unchecked numerical inputs. The Song–Zhang dimension-free Poincaré inequality is proved in-tree from the KLS project in Lean Pool. All seven compared declarations match their Lean statements in `RegistryChallenge.lean` under `lake comparator`, and all seven checker runs passed across five distinct kernel implementations (`Lean 4`, `leanchecker-paranoid`, `lean4lean`, `nanoda`, `con-leche`, and `con-ron`). The second example of Section 7, the asymptotic constants of the planar example, and the printed form of Lemma 4.1 are not formalized; see [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for exact statements, alternate lemma forms, and verification instructions.

Theorem numbers as in version 2 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_nearly_uniform_cube_marginal/

## Contents

- `paper/nearly_uniform_cube_marginal_v2.pdf`: the paper (v2, 26 pages).
- `paper/nearly_uniform_cube_marginal_v2.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. All rights reserved.
- Earlier public files and adapted portions listed by path or revision in `NOTICE` retain their original Apache-2.0 terms (see `NOTICE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_nearly_uniform_cube_marginal/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_nearly_uniform_cube_marginal/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 05:00:21 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981793** (`2026-12-27 05:11:33 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_nearly_uniform_cube_marginal/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_nearly_uniform_cube_marginal/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-29 17:51:39 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982205** (`2026-12-29 19:19:59 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_nearly_uniform_cube_marginal/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_nearly_uniform_cube_marginal/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (1,093 files in `lean/`) | RFC 3161 (DigiCert): `2026-12-29 17:29:05 UTC` (verified) | Bitcoin (OpenTimestamps): submitted (confirmation pending)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
