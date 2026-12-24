# The Nelson-Kosterlitz (1977) Universal Jump Equals 2/pi in Two-Dimensional XY and Villain Models

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v5` (2026-12-23)  
**Permanent record:** https://mathpreprints.org/XUCPA.UPJAP  
**Preprint (Zenodo, v5):** https://doi.org/10.5281/zenodo.25582107  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25230924  
**Hexagon Math:** https://hexagonmath.org/2612.02327

## Abstract

We prove the Nelson-Kosterlitz universal jump, its square-root cusp, and the low-temperature spin-field scaling limit across the Berezinskii-Kosterlitz-Thouless phase diagram for the two-dimensional square-lattice cosine XY and Villain models. Finite-volume Fourier duality equates the phase-twisted Dirichlet helicity modulus to the dual affine height variance a_N(b)/(4 pi^2). Its thermodynamic limit Upsilon(b) vanishes on (0, b_c), jumps to Upsilon(b_c) = 2/pi, is C^1 and strictly increasing on (b_c, infty) with Upsilon'(b) >= Upsilon(b)^2/b^2 and Upsilon(b) = b + O(1), and obeys Upsilon(b) = 2/pi + C_NK sqrt(b - b_c) + o(sqrt(b - b_c)) as b -> b_c+, with cross-transition product A_XY * C_NK = 1. On rectangular tori of aspect ratio tau, the twisted helicity modulus converges to the Prokof'ev-Svistunov-Hasenbusch winding variance (0.636508... on square tori at b_c). For every b > b_c, axis two-point spin correlations follow pure power laws with exponent eta(b) = (2 pi Upsilon(b))^-1 and no logarithmic factor, and the normalized spin field converges to the imaginary Gaussian multiplicative chaos V_{Upsilon(b), (-1,1)^2}.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_nelson-kosterlitz-universal-jump/tree/v3/lean (checked with lake comparator using nanoda 0.4.32). 8 of 10 checked statements are general lemmas proved without cited results (steps of the proofs in Sections 2–7, 7 of them taking estimates proved or cited in this paper as hypotheses, among them the hyperbolic flow of Proposition 3.2, a criterion for one continuous derivative used in Theorem 4.3, the Poisson summation identity for twisted tori, and bounds that enclose the square-torus value 0.636508…), and 2 (abstract versions of parts of Theorems 1.1–1.5, without the correlation length in Theorem 1.2 and without the convergence of the spin field) are proved from properties of the two lattice models that this paper proves by hand, in part from cited results, and that already contain the critical value 2/π and the square-root law, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems 1.1–1.5 are not formalized as stated.

## Contents

- `paper/goel_nelson_kosterlitz_xy_v5.pdf`: the paper (v5, 50 pages).
- `paper/goel_nelson_kosterlitz_xy_v5.tex`: its LaTeX source.
- `paper/fig1_nk_phase_diagram.pdf, paper/fig2_twisted_torus_jump.pdf`: the figures.
- `lean/` and `comparator/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_nelson-kosterlitz-universal-jump/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_nelson-kosterlitz-universal-jump/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:44:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)
- **`v5`** — [`timestamps/v5/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_nelson-kosterlitz-universal-jump/blob/main/timestamps/v5/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v5/SHA256SUMS.txt`](https://github.com/david44hello/paper_nelson-kosterlitz-universal-jump/blob/main/timestamps/v5/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 22:35:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981359** (`2026-12-23 23:27:11 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
