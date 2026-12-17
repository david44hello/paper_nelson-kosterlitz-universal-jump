# The Nelson–Kosterlitz (1977) Universal Jump Equals 2/π in Two-Dimensional XY and Villain Models

Author: Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

## Paper (`v3`)

- **Standalone paper (`v3`, 44 pages, 2 figures, first version December 14, 2026; this version December 17, 2026):**
  - Proves the Nelson–Kosterlitz (1977) universal jump $\Upsilon(b_c) = 2/\pi$, its exact square-root cusp $\Upsilon(b) = \frac{2}{\pi} + C_{\mathrm{NK}}\sqrt{b - b_c} + o(\sqrt{b - b_c})$ as $b \downarrow b_c$, and the zero-parameter cross-transition amplitude product $A_{\mathrm{XY}} \cdot C_{\mathrm{NK}} = 1$ for the two-dimensional square-lattice cosine XY and Villain models.
  - Establishes $C^1$ regularity and strict monotonicity $\Upsilon'(b) \ge \Upsilon(b)^2/b^2 > 0$ across the entire low-temperature phase $(b_c, \infty)$ with $\Upsilon(b) = b + O(1)$, together with the exact Prokof'ev–Svistunov–Hasenbusch twisted-torus universal jump on rectangular tori of arbitrary aspect ratio $\tau$ ($0.6365081781905168\ldots$ on square tori at $b_c$).
  - Closes the entire intermediate low-temperature phase $(b_c, b_0)$ for both cosine XY and Villain models: pure power-law spin correlations $C_b(r) = B_{\mathrm{XY}}(b) r^{-\eta(b)}(1 + o(1))$ with $\eta(b) = (2\pi\Upsilon(b))^{-1}$ and zero logarithmic factor, and full convergence of the normalized spin field to the imaginary Gaussian multiplicative chaos $V_{\Upsilon(b), (-1,1)^2}$.
  - **Version 3 (`v3`, December 17, 2026):** Adds the verified Lean 4 formalization in [`lean/`](lean/) and [`comparator/`](comparator/) (Abstract closing sentence and Page-1 footnotes 1–2). The mathematical text is unchanged from `v2`.
  - **Version 2 (`v2`, December 17, 2026):** Added citations to Park & Wu (`arXiv:2610.10083v1`) and Park (*Comm. Math. Phys.* 406, 2025, `arXiv:2211.14367v2`) and updated Acknowledgments.
  - **Preprints:** Zenodo DOI [`https://doi.org/10.5281/zenodo.25230924`](https://doi.org/10.5281/zenodo.25230924) (latest version); Hexagon [`https://hexagonmath.org/2612.02327`](https://hexagonmath.org/2612.02327) (`hexagon:2612.02327`).

## What is in this repository

- `paper/Goel_nelson_kosterlitz_universal_jump.pdf` — frozen PDF of `v3` (MD5 `7356a59bdf8b9ba6e1f3182962945f78`, SHA-256 `e9ef41251a11f54c4bcbc67102608ce8d0bac8f292582527023d3b60c2745a06`).
- `tex/goel_nelson_kosterlitz_xy_v3.tex` — standalone public LaTeX source (MD5 `73404caa4399064afbaf69414450348e`).
- `tex/fig1_nk_phase_diagram.pdf` (MD5 `eb9d2e370f5d63a8d99c86c188e56052`) and `tex/fig2_twisted_torus_jump.pdf` (MD5 `80eee96a1f55393528b5954af9efa5ab`) — vector figures compiled cleanly with `pdflatex`.
- `lean/` — Lean 4 (`v4.35.0`, Mathlib `v4.35.0`) formalization; start with `notes/WHAT_TO_READ.md`.
- `comparator/` — frozen Comparator challenge statements (`Challenge.lean`) and configuration (`comparator.json`).
- Earlier versions remain available at tags [`v1.09`](https://github.com/david44hello/paper_nelson-kosterlitz-universal-jump/tree/v1.09) and [`v2`](https://github.com/david44hello/paper_nelson-kosterlitz-universal-jump/tree/v2).

## Formal Verification Companion

Elementary steps of the proofs are formalized in Lean 4 (zero custom axioms; checked with `lake comparator` using `nanoda 0.4.32`). Ten Lean theorems are compared. Eight use no external input and prove structural steps of Sections 2–7 (finite-volume duality, the hyperbolic flow and Lyapunov tail, the shrinking-window step and the identity $A_{\mathrm{XY}} \cdot C_{\mathrm{NK}} = 1$, gapped decay and the $C^1$ criterion, Bessel and contour-shift bounds, the Poisson-summation identity with certified bounds $0.636508 < \cdot < 0.636509$ on the square-torus value, the restoration and winding-limit steps, the power-law assembly and stiffness uniqueness, and the Villain critical-trajectory and matrix steps showing $P_{\mathrm{DG}} \in (0, \infty)$). The other two derive the paper's stiffness, twisted-torus, and spin power-law conclusions from explicit hypotheses that package the lattice and renormalization-group inputs; separate Lean statements show that both hypothesis packages are satisfiable. The lattice Gibbs measures, renormalization-group maps, cylinder localization, combined vector convergence (7.6), and imaginary Gaussian multiplicative chaos convergence are not formalized.

## Rights

- Manuscript (`paper/`, `tex/`): Copyright © Dave Goel 2026–now. All rights reserved.
- Formal verification code (`lean/` and `comparator/`): Licensed under the Apache License, Version 2.0 (see `LICENSE`).
