-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

import NelsonKosterlitzXY

/-!
# Axiom Footprint Audit for `NelsonKosterlitzXY`

Prints the kernel axiom dependencies of all 10 headline targets and both consistency witnesses.
-/

#print axioms NelsonKosterlitzXY.target1_dirichlet_duality_and_basic_upsilon
#print axioms NelsonKosterlitzXY.target2_hyperbolic_ode_and_lyapunov_tail
#print axioms NelsonKosterlitzXY.target3_shrinking_window_and_cusp_amplitude
#print axioms NelsonKosterlitzXY.target4_gapped_decay_and_c1_regularity
#print axioms NelsonKosterlitzXY.target5_nk_jump_cusp_c1_reduction
#print axioms NelsonKosterlitzXY.target6_bessel_contour_mgf_and_villain_mgf
#print axioms NelsonKosterlitzXY.target7_jacobi_theta_poisson_and_square_torus_jump
#print axioms NelsonKosterlitzXY.target8_two_stage_restoration_and_winding_limit
#print axioms NelsonKosterlitzXY.target9_villain_critical_matrix_and_low_temp_asymptotics
#print axioms NelsonKosterlitzXY.target10_torus_jump_low_temp_and_villain_assembly
#print axioms NelsonKosterlitzXY.nonempty_nk_xy_model_input
#print axioms NelsonKosterlitzXY.nonempty_torus_and_low_temp_input
