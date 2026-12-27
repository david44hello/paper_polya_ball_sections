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
- `lean/`: placeholder folder (will hold the Lean proof of this paper when available).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya_ball_sections/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya_ball_sections/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 07:45:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981662** (`2026-12-26 08:00:02 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya_ball_sections/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya_ball_sections/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 21:08:36 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981742** (`2026-12-26 21:20:45 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_polya_ball_sections/blob/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_polya_ball_sections/blob/main/timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 07:13:13 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981806** (`2026-12-27 07:19:59 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
