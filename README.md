# The Nelson–Kosterlitz (1977) Universal Jump Equals 2/π in Two-Dimensional XY and Villain Models

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** v4  
**Permanent record:** https://mathpreprints.org/XUCPA.UPJAP  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25550904  
**Preprint (Zenodo, all versions):** https://doi.org/10.5281/zenodo.25230924  
**Preprint (Hexagon):** https://hexagonmath.org/2612.02327

## Paper (`v4`)

- **Standalone paper (`v4`, 44 pages, 2 figures):**
  - Proves the Nelson–Kosterlitz (1977) universal jump $\Upsilon(b_c) = 2/\pi$, its exact square-root cusp $\Upsilon(b) = \frac{2}{\pi} + C_{\mathrm{NK}}\sqrt{b - b_c} + o(\sqrt{b - b_c})$ as $b \downarrow b_c$, and the zero-parameter cross-transition amplitude product $A_{\mathrm{XY}} \cdot C_{\mathrm{NK}} = 1$ for the two-dimensional square-lattice cosine XY and Villain models.
  - Establishes $C^1$ regularity and strict monotonicity $\Upsilon'(b) \ge \Upsilon(b)^2/b^2 > 0$ across the entire low-temperature phase $(b_c, \infty)$ with $\Upsilon(b) = b + O(1)$, together with the exact Prokof'ev–Svistunov–Hasenbusch twisted-torus universal jump on rectangular tori of arbitrary aspect ratio $\tau$ ($0.6365081781905168\ldots$ on square tori at $b_c$).
  - Closes the entire intermediate low-temperature phase $(b_c, b_0)$ for both cosine XY and Villain models: pure power-law spin correlations $C_b(r) = B_{\mathrm{XY}}(b) r^{-\eta(b)}(1 + o(1))$ with $\eta(b) = (2\pi\Upsilon(b))^{-1}$ and zero logarithmic factor, and full convergence of the normalized spin field to the imaginary Gaussian multiplicative chaos $V_{\Upsilon(b), (-1,1)^2}$.
  - **Version 3 (`v3`, December 17, 2026):** Adds the Lean 4 formalization in [`lean/`](lean/) and [`comparator/`](comparator/). The mathematical text is unchanged from `v2`.
  - **Version 2 (`v2`, December 17, 2026):** Added citations to Park & Wu (`arXiv:2610.10083v1`) and Park (*Comm. Math. Phys.* 406, 2025, `arXiv:2211.14367v2`) and updated Acknowledgments.

## What is in this repository

- `paper/Goel_nelson_kosterlitz_universal_jump.pdf` — PDF of `v4`.
- `tex/goel_nelson_kosterlitz_xy_v4.tex` — LaTeX source (`v4`).
- `tex/fig1_nk_phase_diagram.pdf` (MD5 `eb9d2e370f5d63a8d99c86c188e56052`) and `tex/fig2_twisted_torus_jump.pdf` (MD5 `80eee96a1f55393528b5954af9efa5ab`) — vector figures compiled cleanly with `pdflatex`.
- `lean/` — Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization; start with `notes/WHAT_TO_READ.md`.
- `comparator/` — frozen Comparator challenge statements (`Challenge.lean`) and configuration (`comparator.json`).
- Earlier versions remain available at tags [`v1.09`](https://github.com/david44hello/paper_nelson-kosterlitz-universal-jump/tree/v1.09), [`v2`](https://github.com/david44hello/paper_nelson-kosterlitz-universal-jump/tree/v2), and [`v3`](https://github.com/david44hello/paper_nelson-kosterlitz-universal-jump/tree/v3).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_nelson-kosterlitz-universal-jump/tree/v3/lean (checked with `lake comparator` using `nanoda` 0.4.32). 8 of 10 checked statements are proved unconditionally (steps of the proofs in Sections 2–7, among them the hyperbolic flow of Proposition 3.2, a criterion for one continuous derivative used in Theorem 4.3, the Poisson summation identity for twisted tori, and bounds that enclose the square-torus value 0.636508…), and 2 (abstract versions of Theorems 1.1–1.5 without the convergence of the spin field) are proved from properties of the two lattice models that this paper proves by hand, in part from cited results, and that already contain the critical value 2/π and the square-root law, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). Theorems 1.1–1.5 are not formalized as stated.

## Rights

- Manuscript (`paper/`, `tex/`): Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (`lean/` and `comparator/`): Licensed under the Apache License, Version 2.0 (see `LICENSE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 03:44:19 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981270** (`2026-12-23 03:56:44 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
