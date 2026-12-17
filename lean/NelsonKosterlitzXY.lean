-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NelsonKosterlitzXY.Core
public import NelsonKosterlitzXY.DirichletDuality
public import NelsonKosterlitzXY.HyperbolicLyapunov
public import NelsonKosterlitzXY.ShrinkingWindowCusp
public import NelsonKosterlitzXY.GappedDecayAndC1
public import NelsonKosterlitzXY.NKJumpAssembly
public import NelsonKosterlitzXY.ContourMGFBounds
public import NelsonKosterlitzXY.JacobiThetaTorus
public import NelsonKosterlitzXY.TorusRestoration
public import NelsonKosterlitzXY.VillainMatrixAndLowTemp
public import NelsonKosterlitzXY.TorusAndLowTempAssembly
public import NelsonKosterlitzXY.ConsistencyWitnesses

/-!
# `NelsonKosterlitzXY` Root Module

Exports all 10 headline targets for
*The Nelson--Kosterlitz (1977) Universal Jump Equals $2/\pi$ in Two-Dimensional XY and Villain Models*
together with the explicit non-vacuity witnesses for `NKXYModelInput` and `TorusAndLowTempInput`.
-/
