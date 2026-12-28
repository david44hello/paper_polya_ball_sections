# Pólya's (1954) Drum Conjecture Holds for Every Solid Stacked from Round Disks, Including Every 3D Ellipsoid

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v3` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/CSDQB.DKBWF  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25678648  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25649530

## Abstract

Pólya conjectured in 1954 that the number of Dirichlet eigenvalues up to any energy is at most the leading term of Weyl's law. We prove strict inequality at every positive energy for open sets of finite positive volume in dimension two or higher whose sections perpendicular to one fixed direction are single open balls or empty at almost every height. The centers and radii may vary. Every three-dimensional ellipsoid admits such a slicing. We prove a sharp Fourier multiplier inequality on balls and use Blanchi's counting argument to combine the sections. We also prove the strict bound at every positive energy after sufficient linear stretching. One long direction suffices for smooth bounded convex bodies in three dimensions and for ellipsoids in every dimension from two onward. Two long directions suffice for any smooth bounded open set in dimensions three and higher, even with holes. Here length is measured relative to the smallest singular value of the map. Combining the two arguments covers every invertible linear image of a sufficiently small smooth perturbation of the three-dimensional ball. We prove two-term Weyl laws for stretched compact smooth families, and uniformly as frequency times inradius grows for ellipsoids and for convex polytopes with a bounded number of facets. In three dimensions one index threshold gives strict inequality for all higher eigenvalues of all convex polytopes with a prescribed bound on the number of facets, including all tetrahedra however thin. We prove strict inequality at every positive energy also for every Cartesian product of at least 16 open sets of finite positive volume, in arbitrary positive dimensions and without any assumption on their shapes or eigenvalues. For a product of two such sets the strict bound holds once the first is shrunk below an explicit size, if the second has dimension at least two and the integral of the perimeters of its parallel sections in one direction is finite. The stretch and index thresholds of the stretching and polytope results are qualitative, whereas this two-factor product threshold is explicit.

## Contents

- `paper/polya_ball_sections_v3.pdf`: the paper (v3, 36 pages).
- `paper/polya_ball_sections_v3.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization of the main results (see [`lean/README.md`](lean/README.md)).
- `LICENSE`, `NOTICE`, `third_party/`: repository license and preserved third-party/earlier-grant notices.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## Lean 4 Verification

<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

Seven main results are proved without additional hypotheses. The other four are proved given the six cited analytic inputs listed below. There are no custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean’s kernel checked the proofs. | Passed |
| nanoda | An independent kernel checked the exported proofs. | Passed |
| Comparator | The proved theorems match their stated Lean declarations. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_polya_ball_sections/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 3 of the paper.

Lean 4 source: https://github.com/david44hello/paper_polya_ball_sections/tree/main/lean

The proofs were checked with lake comparator and nanoda. Comparator matches the selected Lean statements with their proofs.

The comparison includes 34 declarations. Of these, 25 are proved without additional assumptions and 9 are proved given six cited results from the literature. The 21 result declarations comprise 12 direct and 9 conditional results. The other 13 declarations are helpers used in definitions.

Theorems A1.1–A1.4, Proposition A5.1 and Corollary A8.1 use explicit external hypotheses. These are formulations of Ivrii’s local spectral estimates, the normal trace bound for the Dirichlet graph norm, and the wave measure and ray results of Burq, Dehman and Le Rousseau. Those six inputs are not proved here. The [claim map](lean/CLAIM_MAP.tsv) identifies the results and their hypotheses.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. All rights reserved.
- Earlier grants and third-party licenses remain in force for reused or adapted material; see `NOTICE` and `third_party/`.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya_ball_sections/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya_ball_sections/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 07:45:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981662** (`2026-12-26 08:00:02 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya_ball_sections/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya_ball_sections/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 21:08:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981742** (`2026-12-26 21:20:45 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya_ball_sections/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya_ball_sections/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 07:13:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981806** (`2026-12-27 07:19:59 UTC`)
- **`v3_lean`** — [`timestamps/v3_lean/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya_ball_sections/blob/main/timestamps/v3_lean/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3_lean/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya_ball_sections/blob/main/timestamps/v3_lean/SHA256SUMS.txt) (856 files: `lean/` formalization) | RFC 3161 (DigiCert): `2026-12-28 16:59:23 UTC` (verified) | Bitcoin (OpenTimestamps): submitted `2026-12-28 16:59 UTC` (pending block confirmation)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
