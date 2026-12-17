# What to Read — `NelsonKosterlitzXY`

Quick guide for verifying the Lean 4 formalization of *The Nelson--Kosterlitz (1977) Universal Jump Equals $2/\pi$ in Two-Dimensional XY and Villain Models*.

## Reading Order

1. **`comparator/Challenge.lean` and `comparator/comparator.json`** — The 10 frozen headline theorem statements checked by Lake Comparator under definitional declaration-type equality against `NelsonKosterlitzXY`, restricted to `[propext, Classical.choice, Quot.sound]`.
2. **`lean/NelsonKosterlitzXY/Core.lean`** — All shared definitions (`gridAdjBool`, `neumannLaplacian`, `gridInner`, `affineTest1`, `affineTest2`, `hypX`, `hypY`, `cuspAmp`, `massAmp`, `spinExponent`, `besselI`, `jacobiTheta`, `twistedTorusDirect`, `twistedTorusPoisson`, `critStepMatrix`, `critUnstableVec`, `critStableVec`, `critProj`) and the two structured intermediate interfaces (`NKXYModelInput` and `TorusAndLowTempInput`).
3. **`notes/CLAIM_MAP.tsv`** — Target-by-target mapping to exact paper sections, equations, scope classes (`unconditional` vs. `quantitative_reduction`), and explicit boundaries of what remains in the paper.
4. **`lean/NelsonKosterlitzXY/ConsistencyWitnesses.lean`** — Explicit synthetic analytical witnesses proving `nonempty_nk_xy_model_input` and `nonempty_torus_and_low_temp_input`. These establish internal consistency of the two interfaces without claiming to construct microscopic lattice XY or Villain Gibbs measures.
5. **Unconditional structural modules (8 targets):**
   - `lean/NelsonKosterlitzXY/DirichletDuality.lean` (`target1_dirichlet_duality_and_basic_upsilon`)
   - `lean/NelsonKosterlitzXY/HyperbolicLyapunov.lean` (`target2_hyperbolic_ode_and_lyapunov_tail`)
   - `lean/NelsonKosterlitzXY/ShrinkingWindowCusp.lean` (`target3_shrinking_window_and_cusp_amplitude`)
   - `lean/NelsonKosterlitzXY/GappedDecayAndC1.lean` (`target4_gapped_decay_and_c1_regularity`)
   - `lean/NelsonKosterlitzXY/ContourMGFBounds.lean` (`target6_bessel_contour_mgf_and_villain_mgf`)
   - `lean/NelsonKosterlitzXY/JacobiThetaTorus.lean` (`target7_jacobi_theta_poisson_and_square_torus_jump`)
   - `lean/NelsonKosterlitzXY/TorusRestoration.lean` (`target8_two_stage_restoration_and_winding_limit`)
   - `lean/NelsonKosterlitzXY/VillainMatrixAndLowTemp.lean` (`target9_villain_critical_matrix_and_low_temp_asymptotics`)
6. **Quantitative reduction modules (2 targets):**
   - `lean/NelsonKosterlitzXY/NKJumpAssembly.lean` (`target5_nk_jump_cusp_c1_reduction`)
   - `lean/NelsonKosterlitzXY/TorusAndLowTempAssembly.lean` (`target10_torus_jump_low_temp_and_villain_assembly`)
7. **`lean/NelsonKosterlitzXY.lean` and `lean/PrintAxioms.lean`** — Root export module and kernel axiom audit for all 10 targets and both consistency witnesses.

## Key Scope Notes

| Item | Formalized in Lean | Remains in the Paper |
| --- | --- | --- |
| Targets 1--4, 6--9 | Unconditional structural mechanisms (Laplacian telescoping, finite-support Fourier duality, hyperbolic ODE and Lyapunov tail, shrinking-window contraction, gapped decay and Cauchy-window $C^1$ theorem, Bessel/contour-shift MGF bounds, exact Jacobi theta Poisson summation and certified critical jump $0.636508 < \Upsilon_1^{\mathrm{tw}}(2/\pi) < 0.636509$, two-stage algebraic restoration and uniform exponential moment plus pointwise ratio limit, Villain $1/j$ asymptotic and $2 \times 2$ matrix components, power-law assembly and stiffness uniqueness). | Microscopic XY/Villain Gibbs measures, Banach-analytic RG maps, infinite-sum Bessel current transform, cylinder localization, combined vector convergence Eq. (7.6) from Eq. (7.5) and alignment, and external references. |
| Targets 5 & 10 | End-to-end quantitative reductions from `NKXYModelInput` and `TorusAndLowTempInput`, with explicit non-vacuity witnesses in `ConsistencyWitnesses.lean`. | Instantiating `NKXYModelInput` and `TorusAndLowTempInput` from the lattice XY and Villain models and $H_{\mathrm{loc}}^{-3}$ convergence. |
