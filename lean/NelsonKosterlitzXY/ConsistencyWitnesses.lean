-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NelsonKosterlitzXY.Core
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Non-Vacuity Witnesses for `NKXYModelInput` and `TorusAndLowTempInput`

Constructs explicit mathematical models proving:
- `nonempty_nk_xy_model_input : Nonempty NKXYModelInput`
- `nonempty_torus_and_low_temp_input : Nonempty TorusAndLowTempInput`

These are purely synthetic analytical witnesses certifying internal consistency of the
structured intermediate interfaces in `NelsonKosterlitzXY/Core.lean` for Targets 5 and 10;
they carry no claim of constructing the microscopic XY or Villain Gibbs measures.
-/

@[expose] public section

namespace NelsonKosterlitzXY

open scoped BigOperators Topology
open Filter

/-! ### Part 1: Explicit Witness for `NKXYModelInput` -/

private noncomputable def wDK : ℝ := 2 - 2 / Real.pi

private lemma wDK_pos : 0 < wDK := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h2pi : 2 / Real.pi < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  simp only [wDK]
  linarith

private noncomputable def wcK : ℝ := (2 / Real.pi) / wDK

private lemma wcK_pos : 0 < wcK := div_pos (div_pos (by norm_num) Real.pi_pos) wDK_pos

private lemma wDK_mul_wcK : wDK * wcK = 2 / Real.pi :=
  mul_div_cancel₀ (2 / Real.pi) (ne_of_gt wDK_pos)

private noncomputable def wU (b : ℝ) : ℝ := -wcK * Real.sqrt (b - 2) - (b - 2)

private noncomputable def wKRaw (b : ℝ) : ℝ := b - wDK * Real.exp (wU b)

private noncomputable def wK (b : ℝ) : ℝ := if b < 2 then 0 else wKRaw b

private noncomputable def wKDeriv (b : ℝ) : ℝ :=
  1 + wDK * Real.exp (wU b) * (wcK / (2 * Real.sqrt (b - 2)) + 1)

private noncomputable def wKDeriv2 (b : ℝ) : ℝ :=
  wDK * Real.exp (wU b) *
    (-((wcK / (2 * Real.sqrt (b - 2)) + 1) ^ 2) -
      wcK / (4 * (b - 2) * Real.sqrt (b - 2)))

private noncomputable def wA (b : ℝ) : ℝ := 4 * Real.pi ^ 2 * wK b

private noncomputable def wAN (N : ℕ) (b : ℝ) : ℝ :=
  if N < 2 then 0
  else (1 - 1 / (N : ℝ)) * (if b < 2 then 8 * Real.pi * (b / 2) ^ N else wA b)

private lemma wU_nonpos {b : ℝ} (hb : 2 ≤ b) : wU b ≤ 0 := by
  have hcK : 0 < wcK := wcK_pos
  have hsq : 0 ≤ Real.sqrt (b - 2) := Real.sqrt_nonneg _
  simp only [wU]
  nlinarith

private lemma wKRaw_at_two : wKRaw 2 = 2 / Real.pi := by
  simp only [wKRaw, wU, sub_self, Real.sqrt_zero, mul_zero, Real.exp_zero, mul_one, wDK]
  ring

private lemma wKRaw_bounds {b : ℝ} (hb : 2 ≤ b) :
    2 / Real.pi ≤ wKRaw b ∧ wKRaw b < b := by
  have hexp_pos : 0 < Real.exp (wU b) := Real.exp_pos _
  have hexp_le1 : Real.exp (wU b) ≤ 1 := Real.exp_le_one_iff.mpr (wU_nonpos hb)
  have hDK := wDK_pos
  refine ⟨?_, ?_⟩
  · simp only [wKRaw, wDK] at *
    nlinarith
  · simp only [wKRaw]
    nlinarith

private lemma wK_bounds {b : ℝ} (hb : 2 ≤ b) :
    2 / Real.pi ≤ wK b ∧ wK b < b := by
  simp only [wK, not_lt.mpr hb, ↓reduceIte]
  exact wKRaw_bounds hb

private lemma wK_pos {b : ℝ} (hb : 2 ≤ b) : 0 < wK b :=
  lt_of_lt_of_le (div_pos (by norm_num) Real.pi_pos) (wK_bounds hb).1

private lemma hasDerivAt_sqrt_sub_two {b : ℝ} (hb : 2 < b) :
    HasDerivAt (fun x : ℝ => Real.sqrt (x - 2)) (1 / (2 * Real.sqrt (b - 2))) b := by
  have hsub : HasDerivAt (fun x : ℝ => x - 2) 1 b := (hasDerivAt_id b).sub_const 2
  have h1 : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (b - 2))) (b - 2) :=
    Real.hasDerivAt_sqrt (ne_of_gt (by linarith : 0 < b - 2))
  have hcomp : HasDerivAt (fun x : ℝ => Real.sqrt (x - 2))
      (1 / (2 * Real.sqrt (b - 2)) * 1) b := h1.comp b hsub
  simpa only [mul_one] using hcomp

private lemma hasDerivAt_wU {b : ℝ} (hb : 2 < b) :
    HasDerivAt wU (-(wcK / (2 * Real.sqrt (b - 2)) + 1)) b := by
  have hsub : HasDerivAt (fun x : ℝ => x - 2) 1 b := (hasDerivAt_id b).sub_const 2
  have hmul : HasDerivAt (fun x : ℝ => -wcK * Real.sqrt (x - 2))
      (-wcK * (1 / (2 * Real.sqrt (b - 2)))) b :=
    (hasDerivAt_sqrt_sub_two hb).const_mul (-wcK)
  have hcomb : HasDerivAt (fun x : ℝ => -wcK * Real.sqrt (x - 2) - (x - 2))
      (-wcK * (1 / (2 * Real.sqrt (b - 2))) - 1) b := hmul.sub hsub
  have hfn : wU = fun x : ℝ => -wcK * Real.sqrt (x - 2) - (x - 2) := rfl
  rw [hfn]
  convert hcomb using 1
  ring

private lemma hasDerivAt_wKRaw {b : ℝ} (hb : 2 < b) :
    HasDerivAt wKRaw (wKDeriv b) b := by
  have hexp : HasDerivAt (fun x : ℝ => Real.exp (wU x))
      (Real.exp (wU b) * (-(wcK / (2 * Real.sqrt (b - 2)) + 1))) b :=
    (hasDerivAt_wU hb).exp
  have hmul : HasDerivAt (fun x : ℝ => wDK * Real.exp (wU x))
      (wDK * (Real.exp (wU b) * (-(wcK / (2 * Real.sqrt (b - 2)) + 1)))) b :=
    hexp.const_mul wDK
  have hsub : HasDerivAt (fun x : ℝ => x - wDK * Real.exp (wU x))
      (1 - wDK * (Real.exp (wU b) * (-(wcK / (2 * Real.sqrt (b - 2)) + 1)))) b :=
    (hasDerivAt_id b).sub hmul
  have hfn : wKRaw = fun x : ℝ => x - wDK * Real.exp (wU x) := rfl
  rw [hfn]
  convert hsub using 1
  simp only [wKDeriv]
  ring

private lemma hasDerivAt_wK {b : ℝ} (hb : 2 < b) :
    HasDerivAt wK (wKDeriv b) b := by
  refine (hasDerivAt_wKRaw hb).congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hb] with x hx
  simp only [wK, not_lt.mpr (le_of_lt hx), ↓reduceIte]

private lemma hasDerivAt_wKDeriv {b : ℝ} (hb : 2 < b) :
    HasDerivAt wKDeriv (wKDeriv2 b) b := by
  have hb2 : 0 < b - 2 := by linarith
  have hsq_pos : 0 < Real.sqrt (b - 2) := Real.sqrt_pos.mpr hb2
  have h2sq_ne : 2 * Real.sqrt (b - 2) ≠ 0 := by positivity
  have h2sq : HasDerivAt (fun x : ℝ => 2 * Real.sqrt (x - 2)) (1 / Real.sqrt (b - 2)) b := by
    have h1 := (hasDerivAt_sqrt_sub_two hb).const_mul 2
    convert h1 using 1
    field_simp [ne_of_gt hsq_pos]
  have hinv : HasDerivAt (fun x : ℝ => (2 * Real.sqrt (x - 2))⁻¹)
      (-(1 / Real.sqrt (b - 2)) / (2 * Real.sqrt (b - 2)) ^ 2) b :=
    h2sq.inv h2sq_ne
  have hterm : HasDerivAt (fun x : ℝ => wcK / (2 * Real.sqrt (x - 2)) + 1)
      (-wcK / (4 * (b - 2) * Real.sqrt (b - 2))) b := by
    have h1 : HasDerivAt (fun x : ℝ => wcK * (2 * Real.sqrt (x - 2))⁻¹ + 1)
        (wcK * (-(1 / Real.sqrt (b - 2)) / (2 * Real.sqrt (b - 2)) ^ 2)) b :=
      (hinv.const_mul wcK).add_const 1
    have hfun : (fun x : ℝ => wcK / (2 * Real.sqrt (x - 2)) + 1) =
        (fun x : ℝ => wcK * (2 * Real.sqrt (x - 2))⁻¹ + 1) := by
      ext x; rw [div_eq_mul_inv]
    rw [hfun]
    convert h1 using 1
    have hsq2 : Real.sqrt (b - 2) ^ 2 = b - 2 := Real.sq_sqrt (le_of_lt hb2)
    field_simp [ne_of_gt hsq_pos, ne_of_gt hb2]
    rw [hsq2]
    ring
  have hexp : HasDerivAt (fun x : ℝ => wDK * Real.exp (wU x))
      (wDK * (Real.exp (wU b) * (-(wcK / (2 * Real.sqrt (b - 2)) + 1)))) b :=
    (hasDerivAt_wU hb).exp.const_mul wDK
  have hprod : HasDerivAt
      (fun x : ℝ => 1 + wDK * Real.exp (wU x) * (wcK / (2 * Real.sqrt (x - 2)) + 1))
      (wDK * (Real.exp (wU b) * (-(wcK / (2 * Real.sqrt (b - 2)) + 1))) *
          (wcK / (2 * Real.sqrt (b - 2)) + 1) +
        wDK * Real.exp (wU b) * (-wcK / (4 * (b - 2) * Real.sqrt (b - 2)))) b :=
    (hexp.mul hterm).const_add 1
  have hfn : wKDeriv =
      fun x : ℝ => 1 + wDK * Real.exp (wU x) * (wcK / (2 * Real.sqrt (x - 2)) + 1) := rfl
  rw [hfn]
  convert hprod using 1
  simp only [wKDeriv2]
  ring

private lemma wKDeriv_gt_one {b : ℝ} (hb : 2 < b) : 1 < wKDeriv b := by
  have hDK := wDK_pos
  have hcK := wcK_pos
  have hexp := Real.exp_pos (wU b)
  have hsq : 0 < Real.sqrt (b - 2) := Real.sqrt_pos.mpr (by linarith)
  simp only [wKDeriv]
  have hterm : 0 < wDK * Real.exp (wU b) * (wcK / (2 * Real.sqrt (b - 2)) + 1) := by positivity
  linarith

private lemma continuousOn_wK_Ici : ContinuousOn wK (Set.Ici 2) := by
  have hraw : Continuous wKRaw := by
    unfold wKRaw wU
    fun_prop
  refine hraw.continuousOn.congr fun x hx => ?_
  have hx2 : 2 ≤ x := hx
  simp only [wK, not_lt.mpr hx2, ↓reduceIte]

private lemma wK_mono : MonotoneOn wK (Set.Ioi 0) := by
  have hmono_Ici : MonotoneOn wK (Set.Ici 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 2) continuousOn_wK_Ici ?_ ?_
    · rw [interior_Ici]
      intro x hx
      exact (hasDerivAt_wK hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      rw [(hasDerivAt_wK hx).deriv]
      linarith [wKDeriv_gt_one hx]
  intro x _ y _ hxy
  by_cases hx2 : x < 2
  · simp only [wK, hx2, ↓reduceIte]
    by_cases hy2 : y < 2
    · simp only [hy2, ↓reduceIte, le_rfl]
    · simp only [hy2, ↓reduceIte]
      have h1 := (wKRaw_bounds (not_lt.mp hy2)).1
      have h2 : 0 < 2 / Real.pi := div_pos (by norm_num) Real.pi_pos
      linarith
  · have hx2' : 2 ≤ x := not_lt.mp hx2
    exact hmono_Ici hx2' (le_trans hx2' hxy) hxy

private lemma wK_strict_inv {b₁ b₂ : ℝ} (hb₁ : 2 ≤ b₁) (h12 : b₁ < b₂) :
    (wK b₁)⁻¹ - (wK b₂)⁻¹ ≥ b₁⁻¹ - b₂⁻¹ := by
  let f : ℝ → ℝ := fun b => b⁻¹ - (wK b)⁻¹
  have hf_cont : ContinuousOn f (Set.Ici 2) := by
    refine ContinuousOn.sub ?_ ?_
    · exact continuousOn_id.inv₀ (fun x hx => by
        have hx2 : 2 ≤ x := hx
        simp only [id_eq]
        linarith)
    · exact continuousOn_wK_Ici.inv₀ (fun x hx => ne_of_gt (wK_pos hx))
  have hf_mono : MonotoneOn f (Set.Ici 2) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 2) hf_cont ?_ ?_
    · rw [interior_Ici]
      intro x hx
      have hx2 : 2 < x := hx
      have hpos : 0 < wK x := wK_pos (le_of_lt hx2)
      have hd : HasDerivAt f (-1 / x ^ 2 - -(wKDeriv x) / (wK x) ^ 2) x :=
        ((hasDerivAt_id x).inv (by simp; linarith)).sub ((hasDerivAt_wK hx2).inv (ne_of_gt hpos))
      exact hd.differentiableAt.differentiableWithinAt
    · rw [interior_Ici]
      intro x hx
      have hx2 : 2 < x := hx
      have hK_bds := wK_bounds (le_of_lt hx2)
      have hpos : 0 < wK x := wK_pos (le_of_lt hx2)
      have hd : HasDerivAt f (-1 / x ^ 2 - -(wKDeriv x) / (wK x) ^ 2) x :=
        ((hasDerivAt_id x).inv (by simp; linarith)).sub ((hasDerivAt_wK hx2).inv (ne_of_gt hpos))
      rw [hd.deriv]
      have hKd : 1 < wKDeriv x := wKDeriv_gt_one hx
      have hK_lt_x : wK x < x := hK_bds.2
      have hsq_lt : (wK x) ^ 2 < x ^ 2 := by nlinarith
      have h1 : 1 / x ^ 2 < 1 / (wK x) ^ 2 :=
        div_lt_div_of_pos_left one_pos (pow_pos hpos 2) hsq_lt
      have h2 : 1 / (wK x) ^ 2 < wKDeriv x / (wK x) ^ 2 :=
        div_lt_div_of_pos_right hKd (pow_pos hpos 2)
      have heq : -1 / x ^ 2 - -(wKDeriv x) / (wK x) ^ 2 = wKDeriv x / (wK x) ^ 2 - 1 / x ^ 2 := by
        ring
      rw [heq]
      linarith
  have hle := hf_mono hb₁ (le_trans hb₁ (le_of_lt h12)) (le_of_lt h12)
  simp only [f] at hle
  linarith

private lemma tendsto_one_sub_exp_neg_div :
    Tendsto (fun u : ℝ => (1 - Real.exp (-u)) / u) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  have hd : HasDerivAt (fun t : ℝ => -Real.exp (-t)) 1 0 := by
    have h1 : HasDerivAt (fun t : ℝ => -t) (-1) 0 := (hasDerivAt_id 0).neg
    have h2 : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-0) * (-1)) 0 := h1.exp
    have h3 : HasDerivAt (fun t : ℝ => -Real.exp (-t)) (-(Real.exp (-0) * (-1))) 0 := h2.neg
    convert h3 using 1
    simp
  have hslope := hd.tendsto_slope_zero_right
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u _hu
  rw [smul_eq_mul, inv_mul_eq_div]
  simp only [zero_add, neg_zero, Real.exp_zero]
  ring

private lemma wA_cusp_limit :
    Tendsto (fun ε : ℝ => (wA (2 + ε) - 8 * Real.pi) / Real.sqrt ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (8 * Real.pi)) := by
  have hsqrt_tend : Tendsto (fun ε : ℝ => Real.sqrt ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
  have hu_tend : Tendsto (fun ε : ℝ => wcK * Real.sqrt ε + ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hid : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (hsqrt_tend.const_mul wcK).add hid
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : 0 < ε := hε
      have hsq : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε'
      have hcK := wcK_pos
      exact Set.mem_Ioi.mpr (by positivity)
  have hfrac_tend : Tendsto
      (fun ε : ℝ => (1 - Real.exp (-(wcK * Real.sqrt ε + ε))) / (wcK * Real.sqrt ε + ε))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    tendsto_one_sub_exp_neg_div.comp hu_tend
  have hcomb : Tendsto
      (fun ε : ℝ =>
        4 * Real.pi ^ 2 *
          (Real.sqrt ε +
            wDK * ((1 - Real.exp (-(wcK * Real.sqrt ε + ε))) / (wcK * Real.sqrt ε + ε)) *
              (wcK + Real.sqrt ε)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (4 * Real.pi ^ 2 * (0 + wDK * 1 * (wcK + 0)))) :=
    ((hsqrt_tend.add ((hfrac_tend.const_mul wDK).mul (tendsto_const_nhds.add hsqrt_tend)))).const_mul
      (4 * Real.pi ^ 2)
  have hlim_eq : 4 * Real.pi ^ 2 * (0 + wDK * 1 * (wcK + 0)) = 8 * Real.pi := by
    calc
      4 * Real.pi ^ 2 * (0 + wDK * 1 * (wcK + 0)) = 4 * Real.pi ^ 2 * (wDK * wcK) := by ring
      _ = 4 * Real.pi ^ 2 * (2 / Real.pi) := by rw [wDK_mul_wcK]
      _ = 8 * Real.pi := by field_simp [ne_of_gt Real.pi_pos]; ring
  rw [hlim_eq] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hε_pos : 0 < ε := hε
  have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  have hsq_sq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt (le_of_lt hε_pos)
  have h2ε : ¬ (2 + ε < 2) := by linarith
  have h8pi : 8 * Real.pi = 4 * Real.pi ^ 2 * (2 / Real.pi) := by
    field_simp [ne_of_gt Real.pi_pos]; ring
  simp only [wA, wK, h2ε, ↓reduceIte, wKRaw, wU, add_sub_cancel_left]
  rw [show -wcK * Real.sqrt ε - ε = -(wcK * Real.sqrt ε + ε) by ring]
  rw [h8pi]
  have hfac : wcK * Real.sqrt ε + ε = (wcK + Real.sqrt ε) * Real.sqrt ε := by
    rw [add_mul, ← sq, hsq_sq]
  rw [hfac]
  field_simp [ne_of_gt hsq_pos, ne_of_gt (by have := wcK_pos; positivity : 0 < wcK + Real.sqrt ε),
    ne_of_gt Real.pi_pos]
  rw [hsq_sq]
  simp only [wDK]
  field_simp [ne_of_gt Real.pi_pos]
  ring

private lemma wAN_cont {N : ℕ} (hN : 2 ≤ N) : ContinuousOn (wAN N) (Set.Ioi 0) := by
  have hN_not : ¬ N < 2 := not_lt.mpr hN
  have hleft_cont : Continuous (fun b : ℝ => (1 - 1 / (N : ℝ)) * (8 * Real.pi * (b / 2) ^ N)) := by
    fun_prop
  have hright_cont : Continuous (fun b : ℝ => (1 - 1 / (N : ℝ)) * (4 * Real.pi ^ 2 * wKRaw b)) := by
    unfold wKRaw wU
    fun_prop
  have hagree : (1 - 1 / (N : ℝ)) * (8 * Real.pi * (2 / 2 : ℝ) ^ N) =
      (1 - 1 / (N : ℝ)) * (4 * Real.pi ^ 2 * wKRaw 2) := by
    rw [wKRaw_at_two]
    have h1 : (2 / 2 : ℝ) ^ N = 1 := by norm_num
    rw [h1]
    field_simp [ne_of_gt Real.pi_pos]
    ring
  intro b _
  refine ContinuousAt.continuousWithinAt ?_
  by_cases hb : b < 2
  · refine hleft_cont.continuousAt.congr ?_
    filter_upwards [Iio_mem_nhds hb] with x hx
    have hx' : x < 2 := hx
    simp only [wAN, hN_not, ↓reduceIte, hx']
  · by_cases hb2 : 2 < b
    · refine hright_cont.continuousAt.congr ?_
      filter_upwards [Ioi_mem_nhds hb2] with x hx
      have hx' : 2 < x := hx
      simp only [wAN, hN_not, ↓reduceIte, not_lt.mpr (le_of_lt hx'), wA, wK]
    · have hbeq : b = 2 := by linarith
      subst hbeq
      have hsup : nhdsWithin (2 : ℝ) (Set.Iio 2) ⊔ nhdsWithin (2 : ℝ) (Set.Ici 2) = nhds (2 : ℝ) := by
        rw [← nhdsWithin_union, Set.Iio_union_Ici, nhdsWithin_univ]
      rw [ContinuousAt, ← hsup, tendsto_sup]
      have hval : wAN N 2 = (1 - 1 / (N : ℝ)) * (4 * Real.pi ^ 2 * wKRaw 2) := by
        simp only [wAN, hN_not, ↓reduceIte, lt_irrefl, wA, wK]
      rw [hval]
      refine ⟨?_, ?_⟩
      · rw [← hagree]
        refine (hleft_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx2 : x < 2 := hx
        simp only [wAN, hN_not, ↓reduceIte, hx2]
      · refine (hright_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hx2 : 2 ≤ x := hx
        simp only [wAN, hN_not, ↓reduceIte, not_lt.mpr hx2, wA, wK]

/-- Explicit non-vacuity witness for `NKXYModelInput` (Target 5). -/
theorem nonempty_nk_xy_model_input : Nonempty NKXYModelInput := by
  refine ⟨{
    b_c := 2
    hb_c := by norm_num
    L := Real.exp 1
    hL := by
      have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
      linarith
    P := 4 / 3
    hP := by norm_num
    a_N := wAN
    a := wA
    ha_N_nonneg := by
      intro N b hb
      by_cases hN : N < 2
      · simp [wAN, hN]
      · simp only [wAN, hN, ↓reduceIte]
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (not_lt.mp hN)
        have h1m : 0 ≤ 1 - 1 / (N : ℝ) := by
          have : 1 / (N : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          linarith
        split_ifs with hb2
        · have : 0 ≤ (b / 2) ^ N := pow_nonneg (by linarith) N
          have := Real.pi_pos
          positivity
        · have hKp := wK_pos (not_lt.mp hb2)
          have hAw : 0 ≤ wA b := by simp only [wA]; positivity
          exact mul_nonneg h1m hAw
    ha_N_cont := fun N hN => wAN_cont hN
    ha_lim := by
      intro b hb
      have h1m_tend : Tendsto (fun N : ℕ => 1 - 1 / (N : ℝ)) atTop (nhds 1) := by
        simpa [sub_zero] using
          tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      by_cases hb2 : b < 2
      · have hpow_tend : Tendsto (fun N : ℕ => (b / 2) ^ N) atTop (nhds 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
        have hprod : Tendsto (fun N : ℕ => (1 - 1 / (N : ℝ)) * (8 * Real.pi * (b / 2) ^ N))
            atTop (nhds 0) := by
          simpa using h1m_tend.mul (hpow_tend.const_mul (8 * Real.pi))
        have hAw0 : wA b = 0 := by simp [wA, wK, hb2]
        rw [hAw0]
        refine hprod.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with N hN
        simp [wAN, not_lt.mpr hN, hb2]
      · have hprod : Tendsto (fun N : ℕ => (1 - 1 / (N : ℝ)) * wA b) atTop (nhds (wA b)) := by
          simpa [one_mul] using h1m_tend.mul_const (wA b)
        refine hprod.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with N hN
        simp [wAN, not_lt.mpr hN, hb2]
    ha_mono := by
      intro x hx y hy hxy
      simp only [wA]
      exact mul_le_mul_of_nonneg_left (wK_mono hx hy hxy) (by positivity)
    ha_zero := by
      intro b _ hb2
      simp [wA, wK, hb2]
    ha_crit := by
      simp only [wA, wK, lt_irrefl, ↓reduceIte, wKRaw_at_two]
      field_simp [ne_of_gt Real.pi_pos]
      ring
    ha_upper := by
      intro N hN b hb
      have hN_not : ¬ N < 2 := not_lt.mpr hN
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h1m : 0 ≤ 1 - 1 / (N : ℝ) := by
        have : 1 / (N : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
        linarith
      simp only [wAN, hN_not, ↓reduceIte]
      rw [mul_comm (4 * Real.pi ^ 2 * b)]
      refine mul_le_mul_of_nonneg_left ?_ h1m
      split_ifs with hb2
      · have hpow_le : (b / 2) ^ N ≤ b / 2 := by
          have h0 : 0 ≤ b / 2 := by linarith
          have h1 : b / 2 ≤ 1 := by linarith
          calc
            (b / 2) ^ N ≤ (b / 2) ^ 1 := pow_le_pow_of_le_one h0 h1 (by omega)
            _ = b / 2 := pow_one _
        have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
        have hstep1 : 8 * Real.pi * (b / 2) ^ N ≤ 8 * Real.pi * (b / 2) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
        have hstep2 : 4 * Real.pi * b ≤ 4 * Real.pi ^ 2 * b := by
          have h4b : 0 ≤ 4 * b := by linarith
          have hpi2 : Real.pi ≤ Real.pi ^ 2 := by nlinarith [Real.pi_pos]
          nlinarith
        linarith
      · simp only [wA]
        have hKlt := (wK_bounds (not_lt.mp hb2)).2
        exact mul_le_mul_of_nonneg_left (le_of_lt hKlt) (by positivity)
    ha_deriv := by
      intro N hN b hb
      have hN_not : ¬ N < 2 := not_lt.mpr hN
      have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h1m_pos : 0 < 1 - 1 / (N : ℝ) := by
        have : 1 / (N : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
        linarith
      have hKb := wK_bounds (le_of_lt hb)
      have hK_pos : 0 < wK b := wK_pos (le_of_lt hb)
      have hKd : 1 < wKDeriv b := wKDeriv_gt_one hb
      refine ⟨(1 - 1 / (N : ℝ)) * (4 * Real.pi ^ 2 * wKDeriv b), ?_, ?_, ?_⟩
      · have hd0 : HasDerivAt (fun x => (1 - 1 / (N : ℝ)) * (4 * Real.pi ^ 2 * wK x))
            ((1 - 1 / (N : ℝ)) * (4 * Real.pi ^ 2 * wKDeriv b)) b :=
          ((hasDerivAt_wK hb).const_mul (4 * Real.pi ^ 2)).const_mul (1 - 1 / (N : ℝ))
        refine hd0.congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds hb] with x hx
        simp only [wAN, hN_not, ↓reduceIte, not_lt.mpr (le_of_lt hx), wA]
      · simp only [wAN, hN_not, ↓reduceIte, not_lt.mpr (le_of_lt hb), wA]
        positivity
      · simp only [wAN, hN_not, ↓reduceIte, not_lt.mpr (le_of_lt hb), wA]
        have hden_pos : 0 < 4 * Real.pi ^ 2 * b ^ 2 * (1 - 1 / (N : ℝ)) := by positivity
        rw [div_le_iff₀ hden_pos]
        have hsq_le : (wK b) ^ 2 ≤ b ^ 2 := by nlinarith [hKb.2]
        have h1 : (1 - 1 / (N : ℝ)) ^ 2 * (4 * Real.pi ^ 2) ^ 2 * (wK b) ^ 2 ≤
            (1 - 1 / (N : ℝ)) ^ 2 * (4 * Real.pi ^ 2) ^ 2 * b ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
        have h2 : (1 - 1 / (N : ℝ)) ^ 2 * (4 * Real.pi ^ 2) ^ 2 * b ^ 2 ≤
            (1 - 1 / (N : ℝ)) ^ 2 * (4 * Real.pi ^ 2) ^ 2 * b ^ 2 * wKDeriv b := by
          have : 0 ≤ (1 - 1 / (N : ℝ)) ^ 2 * (4 * Real.pi ^ 2) ^ 2 * b ^ 2 := by positivity
          nlinarith
        linarith
    ha_cut := by
      intro B hB
      let C_cut : ℝ := 2 * Real.pi * Real.sqrt B
      refine ⟨C_cut, by positivity, fun b hb hleB => ?_⟩
      let f : ℕ → ℝ := fun m => Real.sqrt (wAN (m + 2) b) + C_cut / Real.sqrt ((m + 2 : ℕ) : ℝ)
      have hf_nonneg : ∀ m, 0 ≤ f m := fun m => by
        have := Real.sqrt_nonneg (wAN (m + 2) b)
        have := Real.sqrt_nonneg ((m + 2 : ℕ) : ℝ)
        positivity
      have hbdd : BddBelow (Set.range f) := ⟨0, by rintro _ ⟨m, rfl⟩; exact hf_nonneg m⟩
      have hf_ge : ∀ m, Real.sqrt (wA b) ≤ f m := by
        intro m
        by_cases hb2 : b < 2
        · simp only [wA, wK, hb2, ↓reduceIte, mul_zero, Real.sqrt_zero]
          exact hf_nonneg m
        · have hb2' : 2 ≤ b := not_lt.mp hb2
          have hAw_le : wA b ≤ C_cut ^ 2 := by
            have hKb := (wK_bounds hb2').2
            have hsqB : Real.sqrt B ^ 2 = B := Real.sq_sqrt (le_of_lt hB)
            simp only [wA, C_cut]
            have h1 : 4 * Real.pi ^ 2 * wK b ≤ 4 * Real.pi ^ 2 * B :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            nlinarith [hsqB]
          have hsqA_le : Real.sqrt (wA b) ≤ C_cut := by
            have := Real.sqrt_le_sqrt hAw_le
            rwa [Real.sqrt_sq (by positivity : 0 ≤ C_cut)] at this
          have hn_ge2 : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_left 2 m)
          have hn_pos : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by linarith
          have h1mn_nonneg : 0 ≤ 1 - 1 / ((m + 2 : ℕ) : ℝ) := by
            have : 1 / ((m + 2 : ℕ) : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by linarith)
            linarith
          have hsq_1m : 1 - 1 / ((m + 2 : ℕ) : ℝ) ≤ Real.sqrt (1 - 1 / ((m + 2 : ℕ) : ℝ)) := by
            have hle1 : 1 - 1 / ((m + 2 : ℕ) : ℝ) ≤ 1 := by
              have : 0 ≤ 1 / ((m + 2 : ℕ) : ℝ) := by positivity
              linarith
            have hsq_le : (1 - 1 / ((m + 2 : ℕ) : ℝ)) ^ 2 ≤ 1 - 1 / ((m + 2 : ℕ) : ℝ) := by
              nlinarith
            have := Real.sqrt_le_sqrt hsq_le
            rwa [Real.sqrt_sq h1mn_nonneg] at this
          have hsq_n_le : Real.sqrt ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by
            have hsq : ((m + 2 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by nlinarith
            have := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (le_of_lt hn_pos)] at this
          have hinv_le : 1 / ((m + 2 : ℕ) : ℝ) ≤ 1 / Real.sqrt ((m + 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr hn_pos) hsq_n_le
          have hsum_ge1 : 1 ≤ Real.sqrt (1 - 1 / ((m + 2 : ℕ) : ℝ)) +
              1 / Real.sqrt ((m + 2 : ℕ) : ℝ) := by linarith
          have hAN_eq : wAN (m + 2) b = (1 - 1 / ((m + 2 : ℕ) : ℝ)) * wA b := by
            simp only [wAN, show ¬ m + 2 < 2 by omega, ↓reduceIte, hb2]
          simp only [f, hAN_eq, Real.sqrt_mul h1mn_nonneg]
          have hstep1 : Real.sqrt (wA b) ≤
              Real.sqrt (1 - 1 / ((m + 2 : ℕ) : ℝ)) * Real.sqrt (wA b) +
              Real.sqrt (wA b) / Real.sqrt ((m + 2 : ℕ) : ℝ) := by
            have hmul := mul_le_mul_of_nonneg_right hsum_ge1 (Real.sqrt_nonneg (wA b))
            have heq : (Real.sqrt (1 - 1 / ((m + 2 : ℕ) : ℝ)) +
                1 / Real.sqrt ((m + 2 : ℕ) : ℝ)) * Real.sqrt (wA b) =
                Real.sqrt (1 - 1 / ((m + 2 : ℕ) : ℝ)) * Real.sqrt (wA b) +
                Real.sqrt (wA b) / Real.sqrt ((m + 2 : ℕ) : ℝ) := by ring
            linarith
          have hstep2 : Real.sqrt (wA b) / Real.sqrt ((m + 2 : ℕ) : ℝ) ≤
              C_cut / Real.sqrt ((m + 2 : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right hsqA_le (Real.sqrt_nonneg _)
          linarith
      have hf_tend : Tendsto f atTop (nhds (Real.sqrt (wA b))) := by
        have hAN_tend : Tendsto (fun m : ℕ => wAN (m + 2) b) atTop (nhds (wA b)) := by
          have h1m_tend : Tendsto (fun N : ℕ => 1 - 1 / (N : ℝ)) atTop (nhds 1) := by
            simpa [sub_zero] using
              tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
          have hfull : Tendsto (fun N : ℕ => wAN N b) atTop (nhds (wA b)) := by
            by_cases hb2 : b < 2
            · have hpow_tend : Tendsto (fun N : ℕ => (b / 2) ^ N) atTop (nhds 0) :=
                tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
              have hprod : Tendsto (fun N : ℕ => (1 - 1 / (N : ℝ)) * (8 * Real.pi * (b / 2) ^ N))
                  atTop (nhds 0) := by
                simpa using h1m_tend.mul (hpow_tend.const_mul (8 * Real.pi))
              rw [show wA b = 0 by simp [wA, wK, hb2]]
              refine hprod.congr' ?_
              filter_upwards [eventually_ge_atTop 2] with N hN
              simp [wAN, not_lt.mpr hN, hb2]
            · have hprod : Tendsto (fun N : ℕ => (1 - 1 / (N : ℝ)) * wA b) atTop (nhds (wA b)) := by
                simpa [one_mul] using h1m_tend.mul_const (wA b)
              refine hprod.congr' ?_
              filter_upwards [eventually_ge_atTop 2] with N hN
              simp [wAN, not_lt.mpr hN, hb2]
          exact hfull.comp (tendsto_add_atTop_nat 2)
        have hsq_tend : Tendsto (fun m : ℕ => Real.sqrt (wAN (m + 2) b)) atTop (nhds (Real.sqrt (wA b))) :=
          (Real.continuous_sqrt.tendsto _).comp hAN_tend
        have htail_tend : Tendsto (fun m : ℕ => C_cut / Real.sqrt ((m + 2 : ℕ) : ℝ)) atTop (nhds 0) := by
          have hnat : Tendsto (fun m : ℕ => ((m + 2 : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
          have hsq_top : Tendsto (fun m : ℕ => Real.sqrt ((m + 2 : ℕ) : ℝ)) atTop atTop := by
            rw [tendsto_atTop_atTop]
            intro M
            obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hnat ((max M 0) ^ 2)
            refine ⟨N, fun m hm => ?_⟩
            have h1 := Real.sqrt_le_sqrt (hN m hm)
            rw [Real.sqrt_sq (le_max_right M 0)] at h1
            exact le_trans (le_max_left M 0) h1
          exact tendsto_const_nhds.div_atTop hsq_top
        have hsum := hsq_tend.add htail_tend
        rw [add_zero] at hsum
        exact hsum
      refine le_antisymm (le_ciInf hf_ge) ?_
      exact ge_of_tendsto hf_tend (Filter.Eventually.of_forall fun m => ciInf_le hbdd m)
    ha_cont := continuousOn_wK_Ici.const_mul (4 * Real.pi ^ 2)
    ha_cusp_readout := by
      have hcoef : Real.sqrt (3 * (4 / 3 : ℝ)) / (2 * Real.log (Real.exp 1)) = 1 := by
        rw [Real.log_exp, show (3 : ℝ) * (4 / 3) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        norm_num
      simp_rw [hcoef, one_mul]
      have h8pi_tend : Tendsto (fun ε : ℝ => 8 * Real.pi / (1 - Real.sqrt ε))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (8 * Real.pi)) := by
        have hsq_tend : Tendsto (fun ε : ℝ => Real.sqrt ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
          simpa [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
        have hden : Tendsto (fun ε : ℝ => 1 - Real.sqrt ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
          simpa [sub_zero] using tendsto_const_nhds.sub hsq_tend
        have hq := (tendsto_const_nhds (x := 8 * Real.pi)).div hden one_ne_zero
        rw [div_one] at hq
        exact hq
      have hdiff : Tendsto
          (fun ε : ℝ => (wA (2 + ε) - 8 * Real.pi) / Real.sqrt ε - 8 * Real.pi / (1 - Real.sqrt ε))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        simpa [sub_self] using wA_cusp_limit.sub h8pi_tend
      refine hdiff.congr' ?_
      have hmem : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (0 : ℝ) (Set.Ioi 0) :=
        Ioo_mem_nhdsGT zero_lt_one
      filter_upwards [hmem] with ε hε
      have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε.1
      have hsq_lt1 : Real.sqrt ε < 1 := by
        have := Real.sqrt_lt_sqrt (le_of_lt hε.1) hε.2
        simpa using this
      field_simp [ne_of_gt hsq_pos, ne_of_gt (by linarith : 0 < 1 - Real.sqrt ε)]
      ring
    ha_c1_approx := by
      intro b₁ b₂ hb₁ _hb₁₂
      let δ₀ : ℝ := (b₁ - 2) / 2
      have hδ₀_pos : 0 < δ₀ := by simp only [δ₀]; linarith
      let C₂ : ℝ :=
        4 * Real.pi ^ 2 * wDK *
          ((wcK / (2 * Real.sqrt δ₀) + 1) ^ 2 + wcK / (4 * δ₀ * Real.sqrt δ₀))
      have hC₂_nonneg : 0 ≤ C₂ := by
        have := wDK_pos; have := wcK_pos; positivity
      refine ⟨2, 1, min 1 (b₁ - 2), C₂, 0, 1, le_rfl, le_rfl,
        lt_min zero_lt_one (by linarith), hC₂_nonneg, le_rfl, zero_lt_one, ?_⟩
      intro k b hb1 _hb2
      let s : ℝ := (2 : ℝ) ^ k * 1
      have hs_ge1 : 1 ≤ s := by
        simp only [s, mul_one]
        exact one_le_pow₀ (by norm_num)
      have hrad : (1 / 2) * min 1 (b₁ - 2) * s ^ (-2 : ℤ) ≤ δ₀ := by
        have hs2 : 1 ≤ s ^ 2 := by nlinarith
        have hs_inv : s ^ (-2 : ℤ) ≤ 1 := by
          rw [zpow_neg, zpow_ofNat]
          exact inv_le_one_of_one_le₀ hs2
        have hmin : min 1 (b₁ - 2) ≤ b₁ - 2 := min_le_right _ _
        have hmin0 : 0 ≤ min 1 (b₁ - 2) := le_min zero_le_one (by linarith)
        calc
          (1 / 2) * min 1 (b₁ - 2) * s ^ (-2 : ℤ)
            ≤ (1 / 2) * min 1 (b₁ - 2) * 1 :=
              mul_le_mul_of_nonneg_left hs_inv (by positivity)
          _ ≤ (1 / 2) * (b₁ - 2) := by linarith
          _ = δ₀ := by simp only [δ₀]; ring
      refine ⟨wA, fun x => 4 * Real.pi ^ 2 * wKDeriv x, ?_, ?_, ?_⟩
      · intro b' hb'
        have hb'_gt2 : 2 < b' := by
          have hsub := (abs_sub_le_iff.mp hb').2
          simp only [s, δ₀] at hrad ⊢
          linarith
        exact (hasDerivAt_wK hb'_gt2).const_mul (4 * Real.pi ^ 2)
      · intro b' hb'
        have hb'_ge : 2 + δ₀ ≤ b' := by
          have hsub := (abs_sub_le_iff.mp hb').2
          simp only [s, δ₀] at hrad ⊢
          linarith
        have hb'_gt2 : 2 < b' := by linarith
        refine ⟨4 * Real.pi ^ 2 * wKDeriv2 b',
          (hasDerivAt_wKDeriv hb'_gt2).const_mul (4 * Real.pi ^ 2), ?_⟩
        have hexp_le1 : Real.exp (wU b') ≤ 1 := Real.exp_le_one_iff.mpr (wU_nonpos (le_of_lt hb'_gt2))
        have hexp_pos : 0 < Real.exp (wU b') := Real.exp_pos _
        have hsq_ge : Real.sqrt δ₀ ≤ Real.sqrt (b' - 2) := Real.sqrt_le_sqrt (by linarith)
        have hsq0_pos : 0 < Real.sqrt δ₀ := Real.sqrt_pos.mpr hδ₀_pos
        have hsq_pos : 0 < Real.sqrt (b' - 2) := lt_of_lt_of_le hsq0_pos hsq_ge
        have hDK := wDK_pos
        have hcK := wcK_pos
        have hterm1 : wcK / (2 * Real.sqrt (b' - 2)) + 1 ≤ wcK / (2 * Real.sqrt δ₀) + 1 := by
          have := div_le_div_of_nonneg_left (le_of_lt hcK) (by positivity)
            (mul_le_mul_of_nonneg_left hsq_ge zero_le_two)
          linarith
        have hterm2 : wcK / (4 * (b' - 2) * Real.sqrt (b' - 2)) ≤
            wcK / (4 * δ₀ * Real.sqrt δ₀) := by
          apply div_le_div_of_nonneg_left (le_of_lt hcK) (by positivity)
          have h1 : 4 * δ₀ ≤ 4 * (b' - 2) := by linarith
          exact mul_le_mul h1 hsq_ge (le_of_lt hsq0_pos) (by linarith)
        have hinner_pos : 0 ≤ (wcK / (2 * Real.sqrt (b' - 2)) + 1) ^ 2 +
            wcK / (4 * (b' - 2) * Real.sqrt (b' - 2)) := by positivity
        have habs : |4 * Real.pi ^ 2 * wKDeriv2 b'| =
            4 * Real.pi ^ 2 * wDK * Real.exp (wU b') *
              ((wcK / (2 * Real.sqrt (b' - 2)) + 1) ^ 2 +
                wcK / (4 * (b' - 2) * Real.sqrt (b' - 2))) := by
          have heq : 4 * Real.pi ^ 2 * wKDeriv2 b' =
              -(4 * Real.pi ^ 2 * wDK * Real.exp (wU b') *
                ((wcK / (2 * Real.sqrt (b' - 2)) + 1) ^ 2 +
                  wcK / (4 * (b' - 2) * Real.sqrt (b' - 2)))) := by
            simp only [wKDeriv2]; ring
          rw [heq, abs_neg, abs_of_nonneg (by positivity)]
        rw [habs]
        have hle_C2 : 4 * Real.pi ^ 2 * wDK * Real.exp (wU b') *
              ((wcK / (2 * Real.sqrt (b' - 2)) + 1) ^ 2 +
                wcK / (4 * (b' - 2) * Real.sqrt (b' - 2))) ≤ C₂ := by
          have hsq_mono : (wcK / (2 * Real.sqrt (b' - 2)) + 1) ^ 2 ≤
              (wcK / (2 * Real.sqrt δ₀) + 1) ^ 2 := by
            have h0 : 0 ≤ wcK / (2 * Real.sqrt (b' - 2)) + 1 := by positivity
            nlinarith
          have hsum_le : (wcK / (2 * Real.sqrt (b' - 2)) + 1) ^ 2 +
              wcK / (4 * (b' - 2) * Real.sqrt (b' - 2)) ≤
              (wcK / (2 * Real.sqrt δ₀) + 1) ^ 2 + wcK / (4 * δ₀ * Real.sqrt δ₀) := by linarith
          calc
            4 * Real.pi ^ 2 * wDK * Real.exp (wU b') *
                ((wcK / (2 * Real.sqrt (b' - 2)) + 1) ^ 2 +
                  wcK / (4 * (b' - 2) * Real.sqrt (b' - 2)))
              ≤ 4 * Real.pi ^ 2 * wDK * 1 *
                ((wcK / (2 * Real.sqrt δ₀) + 1) ^ 2 + wcK / (4 * δ₀ * Real.sqrt δ₀)) := by
                  have hpre : 4 * Real.pi ^ 2 * wDK * Real.exp (wU b') ≤
                      4 * Real.pi ^ 2 * wDK * 1 :=
                    mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
                  exact mul_le_mul hpre hsum_le hinner_pos (by positivity)
            _ = C₂ := by simp only [C₂]; ring
        have hs4 : 1 ≤ s ^ 4 := one_le_pow₀ hs_ge1
        calc
          4 * Real.pi ^ 2 * wDK * Real.exp (wU b') *
              ((wcK / (2 * Real.sqrt (b' - 2)) + 1) ^ 2 +
                wcK / (4 * (b' - 2) * Real.sqrt (b' - 2)))
            ≤ C₂ := hle_C2
          _ ≤ C₂ * s ^ 4 := by nlinarith
      · intro b' _
        simp
    b₀ := 3
    hb₀ := by norm_num
    K_XY := wK
    hK_XY_pos := fun b hb => wK_pos (by linarith)
    hK_XY_asymp := by
      refine ⟨wDK, le_of_lt wDK_pos, fun b hb => ?_⟩
      have hb2 : 2 ≤ b := by linarith
      simp only [wK, not_lt.mpr hb2, ↓reduceIte, wKRaw]
      rw [show b - wDK * Real.exp (wU b) - b = -(wDK * Real.exp (wU b)) by ring, abs_neg]
      have hexp_pos : 0 < Real.exp (wU b) := Real.exp_pos _
      have hexp_le1 : Real.exp (wU b) ≤ 1 := Real.exp_le_one_iff.mpr (wU_nonpos hb2)
      rw [abs_of_pos (mul_pos wDK_pos hexp_pos)]
      nlinarith [wDK_pos]
    h_one_point_cmp := by
      intro b hb
      have hKpos : 0 < wK b := wK_pos (by linarith)
      refine ⟨fun n : ℕ => Real.exp (-(n : ℝ) / (2 * wK b)), fun n : ℕ => (n : ℝ), 1, 1,
        zero_lt_one, zero_lt_one, fun n => Real.exp_pos _, tendsto_natCast_atTop_atTop, ?_, ?_⟩
      · have hconst : (fun n : ℕ =>
            (1 : ℝ)⁻¹ * Real.exp (-(n : ℝ) / (2 * wK b)) * Real.exp ((n : ℝ) / (2 * wK b))) =
            fun _ => (1 : ℝ) := by
          ext n
          rw [inv_one, one_mul, ← Real.exp_add]
          simp [neg_div]
        rw [hconst]
        exact tendsto_const_nhds
      · have hAw_div : wA b / (4 * Real.pi ^ 2) = wK b := by
          simp only [wA]
          field_simp [ne_of_gt Real.pi_pos]
        simp_rw [hAw_div]
        have hconst : (fun n : ℕ =>
            (1 : ℝ) * Real.exp (-(n : ℝ) / (2 * wK b)) * Real.exp ((n : ℝ) / (2 * wK b))) =
            fun _ => (1 : ℝ) := by
          ext n
          rw [one_mul, ← Real.exp_add]
          simp [neg_div]
        rw [hconst]
        exact tendsto_const_nhds
    b_c_Vil := 2
    hb_c_Vil := by norm_num
    P_DG := 1 / (3 * Real.pi ^ 2)
    hP_DG := by positivity
    a_DG := fun κ => wA (κ / (4 * Real.pi ^ 2))
    ha_DG_zero := by
      intro κ _ hκ
      have hdiv : κ / (4 * Real.pi ^ 2) < 2 := by
        rw [div_lt_iff₀ (by positivity)]
        linarith
      simp [wA, wK, hdiv]
    ha_DG_crit := by
      have hdiv : 4 * Real.pi ^ 2 * 2 / (4 * Real.pi ^ 2) = 2 := by
        field_simp [ne_of_gt Real.pi_pos]
      rw [hdiv]
      simp only [wA, wK, lt_irrefl, ↓reduceIte, wKRaw_at_two]
      field_simp [ne_of_gt Real.pi_pos]
      ring
    ha_DG_strict_inv := by
      intro κ₁ κ₂ hκ₁ h12
      have h4pi : 0 < 4 * Real.pi ^ 2 := by positivity
      let b₁ := κ₁ / (4 * Real.pi ^ 2)
      let b₂ := κ₂ / (4 * Real.pi ^ 2)
      have hb₁ : 2 ≤ b₁ := by
        simp only [b₁, le_div_iff₀ h4pi]; linarith
      have hb12 : b₁ < b₂ := div_lt_div_of_pos_right h12 h4pi
      have hK1 : 0 < wK b₁ := wK_pos hb₁
      have hK2 : 0 < wK b₂ := wK_pos (by linarith)
      refine ⟨mul_pos h4pi hK1, mul_pos h4pi hK2, ?_⟩
      have hinv := wK_strict_inv hb₁ hb12
      have hκ1_pos : 0 < κ₁ := by linarith
      have hκ2_pos : 0 < κ₂ := by linarith
      simp only [wA, ge_iff_le]
      have heq1 : (4 * Real.pi ^ 2 * wK (κ₁ / (4 * Real.pi ^ 2)))⁻¹ -
          (4 * Real.pi ^ 2 * wK (κ₂ / (4 * Real.pi ^ 2)))⁻¹ =
          (4 * Real.pi ^ 2)⁻¹ * ((wK b₁)⁻¹ - (wK b₂)⁻¹) := by
        simp only [b₁, b₂]
        field_simp [ne_of_gt h4pi, ne_of_gt hK1, ne_of_gt hK2]
      have heq2 : κ₁⁻¹ - κ₂⁻¹ = (4 * Real.pi ^ 2)⁻¹ * (b₁⁻¹ - b₂⁻¹) := by
        simp only [b₁, b₂]
        field_simp [ne_of_gt h4pi, ne_of_gt hκ1_pos, ne_of_gt hκ2_pos]
      rw [heq1, heq2]
      exact mul_le_mul_of_nonneg_left hinv (inv_nonneg.mpr (le_of_lt h4pi))
    ha_DG_c1 := by
      refine ⟨fun κ => wKDeriv (κ / (4 * Real.pi ^ 2)), ?_, ?_⟩
      · intro κ hκ
        have hκ' : 4 * Real.pi ^ 2 * 2 < κ := hκ
        have hb : 2 < κ / (4 * Real.pi ^ 2) := by
          rw [lt_div_iff₀ (by positivity)]; linarith
        refine ContinuousAt.continuousWithinAt ?_
        have hdiv_cont : ContinuousAt (fun x : ℝ => x / (4 * Real.pi ^ 2)) κ :=
          continuousAt_id.div_const (4 * Real.pi ^ 2)
        exact ContinuousAt.comp (f := fun x : ℝ => x / (4 * Real.pi ^ 2)) (g := wKDeriv)
          (hasDerivAt_wKDeriv hb).continuousAt hdiv_cont
      · intro κ hκ
        have h4pi : 0 < 4 * Real.pi ^ 2 := by positivity
        have hb : 2 < κ / (4 * Real.pi ^ 2) := by
          rw [lt_div_iff₀ h4pi]; linarith
        have hd_div : HasDerivAt (fun x : ℝ => x / (4 * Real.pi ^ 2)) (1 / (4 * Real.pi ^ 2)) κ :=
          (hasDerivAt_id κ).div_const (4 * Real.pi ^ 2)
        have hd_comp : HasDerivAt (fun x : ℝ => 4 * Real.pi ^ 2 * wK (x / (4 * Real.pi ^ 2)))
            (4 * Real.pi ^ 2 * (wKDeriv (κ / (4 * Real.pi ^ 2)) * (1 / (4 * Real.pi ^ 2)))) κ :=
          ((hasDerivAt_wK hb).comp κ hd_div).const_mul (4 * Real.pi ^ 2)
        have hfn : (fun x : ℝ => wA (x / (4 * Real.pi ^ 2))) =
            fun x : ℝ => 4 * Real.pi ^ 2 * wK (x / (4 * Real.pi ^ 2)) := rfl
        rw [hfn]
        convert hd_comp using 1
        field_simp [ne_of_gt h4pi]
    ha_DG_large := by
      have h4pi : 0 < 4 * Real.pi ^ 2 := by positivity
      refine ⟨4 * Real.pi ^ 2 * wDK * Real.exp 2, 1 / (4 * Real.pi ^ 2), 4 * Real.pi ^ 2 * 2 + 1,
        by have := wDK_pos; positivity, by positivity, by linarith, ?_⟩
      intro κ hκ
      have hb2 : 2 ≤ κ / (4 * Real.pi ^ 2) := by
        rw [le_div_iff₀ h4pi]; linarith
      simp only [wA, wK, not_lt.mpr hb2, ↓reduceIte, wKRaw]
      have hsimp : 4 * Real.pi ^ 2 * (κ / (4 * Real.pi ^ 2) - wDK * Real.exp (wU (κ / (4 * Real.pi ^ 2)))) - κ =
          -(4 * Real.pi ^ 2 * wDK * Real.exp (wU (κ / (4 * Real.pi ^ 2)))) := by
        field_simp [ne_of_gt h4pi]
        ring
      rw [hsimp, abs_neg, abs_of_pos (by have := wDK_pos; positivity)]
      have hU_le : wU (κ / (4 * Real.pi ^ 2)) ≤ 2 - (1 / (4 * Real.pi ^ 2)) * κ := by
        have hcK := wcK_pos
        have hsq := Real.sqrt_nonneg (κ / (4 * Real.pi ^ 2) - 2)
        have h1 : κ / (4 * Real.pi ^ 2) = (1 / (4 * Real.pi ^ 2)) * κ := by ring
        simp only [wU]
        nlinarith [h1]
      calc
        4 * Real.pi ^ 2 * wDK * Real.exp (wU (κ / (4 * Real.pi ^ 2)))
          ≤ 4 * Real.pi ^ 2 * wDK * Real.exp (2 - (1 / (4 * Real.pi ^ 2)) * κ) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hU_le) (by have := wDK_pos; positivity)
        _ = 4 * Real.pi ^ 2 * wDK * Real.exp 2 * Real.exp (-(1 / (4 * Real.pi ^ 2)) * κ) := by
            rw [sub_eq_add_neg, Real.exp_add, ← neg_mul]; ring
    ha_DG_cusp := by
      have h4pi : 0 < 4 * Real.pi ^ 2 := by positivity
      have hdiv_tend : Tendsto (fun ε : ℝ => ε / (4 * Real.pi ^ 2))
          (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hid : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
          simpa using hid.div_const (4 * Real.pi ^ 2)
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          exact Set.mem_Ioi.mpr (div_pos hε h4pi)
      have hcomp := (wA_cusp_limit.comp hdiv_tend).const_mul (1 / (2 * Real.pi))
      have hrhs : 4 * Real.pi * Real.sqrt (3 * (1 / (3 * Real.pi ^ 2))) / Real.log (Real.exp 1) =
          1 / (2 * Real.pi) * (8 * Real.pi) := by
        rw [Real.log_exp, div_one]
        have h3 : 3 * (1 / (3 * Real.pi ^ 2)) = (1 / Real.pi) ^ 2 := by
          field_simp [ne_of_gt Real.pi_pos]
        rw [h3, Real.sqrt_sq (by positivity)]
        field_simp [ne_of_gt Real.pi_pos]
        ring
      rw [hrhs]
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε_pos : 0 < ε := hε
      have hsq : Real.sqrt (ε / (4 * Real.pi ^ 2)) = Real.sqrt ε / (2 * Real.pi) := by
        rw [Real.sqrt_div (le_of_lt hε_pos)]
        have h4eq : 4 * Real.pi ^ 2 = (2 * Real.pi) ^ 2 := by ring
        rw [h4eq, Real.sqrt_sq (by positivity)]
      have harg : (4 * Real.pi ^ 2 * 2 + ε) / (4 * Real.pi ^ 2) = 2 + ε / (4 * Real.pi ^ 2) := by
        field_simp [ne_of_gt h4pi]
      simp only [Function.comp_apply, harg, hsq]
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt (Real.sqrt_pos.mpr hε_pos)]
  }⟩

/-! ### Part 2: Explicit Witness for `TorusAndLowTempInput` -/

private lemma sq_div_two_le_cosh_sub_one (t : ℝ) : t ^ 2 / 2 ≤ Real.cosh t - 1 := by
  suffices hnonneg : ∀ x : ℝ, 0 ≤ x → x ^ 2 / 2 ≤ Real.cosh x - 1 by
    rcases le_or_gt 0 t with ht | ht
    · exact hnonneg t ht
    · have := hnonneg (-t) (by linarith)
      simpa [Real.cosh_neg] using this
  intro x hx
  have hsinh_ge : ∀ y : ℝ, 0 ≤ y → y ≤ Real.sinh y := by
    intro y hy
    have hd_sinh : ∀ u : ℝ, HasDerivAt (fun v => Real.sinh v - v) (Real.cosh u - 1) u :=
      fun u => (Real.hasDerivAt_sinh u).sub (hasDerivAt_id u)
    have hmono : MonotoneOn (fun u => Real.sinh u - u) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun u _ => (hd_sinh u).differentiableAt.differentiableWithinAt)
        (fun u _ => ?_)
      rw [(hd_sinh u).deriv]
      linarith [Real.one_le_cosh u]
    have := hmono (le_refl 0) hy hy
    simp only [Real.sinh_zero, sub_self] at this
    linarith
  have hd_f : ∀ u : ℝ, HasDerivAt (fun v => Real.cosh v - 1 - v ^ 2 / 2) (Real.sinh u - u) u := by
    intro u
    have h1 := (Real.hasDerivAt_cosh u).sub_const 1
    have h2 : HasDerivAt (fun v : ℝ => v ^ 2 / 2) u u := by
      have := ((hasDerivAt_pow 2 u).div_const 2)
      convert this using 1; ring
    exact h1.sub h2
  have hmono2 : MonotoneOn (fun u => Real.cosh u - 1 - u ^ 2 / 2) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
      (fun u _ => (hd_f u).differentiableAt.differentiableWithinAt)
      (fun u hu => ?_)
    have hu0 : 0 ≤ u := by
      rw [interior_Ici] at hu
      exact le_of_lt hu
    rw [(hd_f u).deriv]
    linarith [hsinh_ge u hu0]
  have := hmono2 (le_refl 0) hx hx
  simp only [Real.cosh_zero, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div] at this
  linarith

private noncomputable def g1D (s : ℝ) (k : ℤ) : ℝ :=
  Real.exp (-(k : ℝ) ^ 2 / (2 * s))

private lemma summable_exp_neg_mul_sq_int {c : ℝ} (hc : 0 < c) :
    Summable (fun k : ℤ => Real.exp (-c * (k : ℝ) ^ 2)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ 2)) := by
    refine Summable.of_nonneg_of_le (fun n => le_of_lt (Real.exp_pos _)) (fun n => ?_)
      (summable_geometric_of_lt_one (le_of_lt (Real.exp_pos (-c))) (by
        rw [show (1 : ℝ) = Real.exp 0 by simp]
        exact Real.exp_lt_exp.mpr (by linarith)))
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      cases n with
      | zero => simp
      | succ m =>
          have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
          nlinarith
    nlinarith
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨by simpa using hnat, ?_⟩
  simpa using hnat

private lemma summable_g1D {s : ℝ} (hs : 0 < s) : Summable (g1D s) := by
  have h := summable_exp_neg_mul_sq_int (c := (2 * s)⁻¹) (by positivity)
  refine h.congr fun k => ?_
  simp only [g1D]
  congr 1
  field_simp [ne_of_gt hs]

private lemma tsum_g1D_pos {s : ℝ} (hs : 0 < s) : 0 < ∑' k : ℤ, g1D s k := by
  have h0 : g1D s 0 ≤ ∑' k : ℤ, g1D s k :=
    (summable_g1D hs).le_tsum 0 (fun k _ => le_of_lt (Real.exp_pos _))
  have hg0 : g1D s 0 = 1 := by simp [g1D]
  linarith

private lemma shifted_gaussian_summable_and_le {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Summable (fun k : ℤ => Real.exp (-((k : ℝ) + x) ^ 2 / (2 * s))) ∧
    ∑' k : ℤ, Real.exp (-((k : ℝ) + x) ^ 2 / (2 * s)) ≤ ∑' k : ℤ, g1D s k := by
  have hr_lt1 : Real.exp (-(1 / (4 * s))) < 1 := by
    have hpos : 0 < 1 / (4 * s) := by positivity
    exact Real.exp_lt_one_iff.mpr (by linarith)
  have hsumm : Summable (fun k : ℤ => Real.exp (-((k : ℝ) + x) ^ 2 / (2 * s))) := by
    have hnat_pos : Summable (fun n : ℕ => Real.exp (-((n : ℝ) + x) ^ 2 / (2 * s))) := by
      have hgeom : Summable (fun n : ℕ => Real.exp (x ^ 2 / (2 * s)) * (Real.exp (-(1 / (4 * s)))) ^ n) :=
        (summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _)) hr_lt1).mul_left _
      refine Summable.of_nonneg_of_le (fun n => le_of_lt (Real.exp_pos _)) (fun n => ?_) hgeom
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hquad : ((n : ℝ) ^ 2) / 2 - x ^ 2 ≤ ((n : ℝ) + x) ^ 2 := by
        nlinarith [sq_nonneg ((n : ℝ) + 2 * x)]
      have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        cases n with
        | zero => simp
        | succ m =>
            have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
            nlinarith
      have h2s : 0 < 2 * s := by positivity
      have h1 : x ^ 2 / (2 * s) + (n : ℝ) * -(1 / (4 * s)) = (x ^ 2 - (n : ℝ) / 2) / (2 * s) := by
        field_simp [ne_of_gt hs]; ring
      rw [h1]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h2s)
    have hnat_neg : Summable (fun n : ℕ => Real.exp (-((-(n : ℤ) : ℝ) + x) ^ 2 / (2 * s))) := by
      have hgeom : Summable (fun n : ℕ => Real.exp (x ^ 2 / (2 * s)) * (Real.exp (-(1 / (4 * s)))) ^ n) :=
        (summable_geometric_of_lt_one (le_of_lt (Real.exp_pos _)) hr_lt1).mul_left _
      refine Summable.of_nonneg_of_le (fun n => le_of_lt (Real.exp_pos _)) (fun n => ?_) hgeom
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hquad : ((n : ℝ) ^ 2) / 2 - x ^ 2 ≤ (-(n : ℝ) + x) ^ 2 := by
        nlinarith [sq_nonneg (-(n : ℝ) + 2 * x)]
      have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        cases n with
        | zero => simp
        | succ m =>
            have h1 : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
            nlinarith
      have h2s : 0 < 2 * s := by positivity
      have h1 : x ^ 2 / (2 * s) + (n : ℝ) * -(1 / (4 * s)) = (x ^ 2 - (n : ℝ) / 2) / (2 * s) := by
        field_simp [ne_of_gt hs]; ring
      rw [h1]
      simp only [Int.cast_natCast]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h2s)
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using hnat_pos, by simpa using hnat_neg⟩
  refine ⟨hsumm, ?_⟩
  let a : ℝ := 2 * Real.pi * s
  have ha_pos : 0 < a := by positivity
  have ha_re : 0 < (a : ℂ).re := by simpa using ha_pos
  have hpois := Complex.tsum_exp_neg_quadratic ha_re (-Complex.I * (x : ℂ))
  have hrhs_term : ∀ n : ℤ,
      Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * ((n : ℂ) + Complex.I * (-Complex.I * (x : ℂ))) ^ 2) =
        ((Real.exp (-((n : ℝ) + x) ^ 2 / (2 * s)) : ℝ) : ℂ) := by
    intro n
    symm
    rw [Complex.ofReal_exp]
    congr 1
    have hI : Complex.I * (-Complex.I * (x : ℂ)) = (x : ℂ) := by
      calc
        Complex.I * (-Complex.I * (x : ℂ)) = -(Complex.I * Complex.I) * (x : ℂ) := by ring
        _ = -(-1) * (x : ℂ) := by rw [Complex.I_mul_I]
        _ = (x : ℂ) := by ring
    rw [hI]
    simp only [a, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_div,
      Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_add, Complex.ofReal_intCast]
    field_simp [ne_of_gt Real.pi_pos, ne_of_gt hs]
  have hrhs_eq :
      (1 : ℂ) / (a : ℂ) ^ (1 / 2 : ℂ) *
        ∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) / (a : ℂ) * ((n : ℂ) + Complex.I * (-Complex.I * (x : ℂ))) ^ 2) =
      (((1 / a ^ (1 / 2 : ℝ)) * ∑' n : ℤ, Real.exp (-((n : ℝ) + x) ^ 2 / (2 * s)) : ℝ) : ℂ) := by
    simp_rw [hrhs_term]
    rw [← Complex.ofReal_tsum]
    have hcpow : ((a : ℂ) ^ (1 / 2 : ℂ)) = ((a ^ (1 / 2 : ℝ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow (le_of_lt ha_pos)]
      norm_num
    rw [hcpow]
    push_cast
    rfl
  rw [hrhs_eq] at hpois
  have hnorm_rhs :
      ‖(((1 / a ^ (1 / 2 : ℝ)) * ∑' n : ℤ, Real.exp (-((n : ℝ) + x) ^ 2 / (2 * s)) : ℝ) : ℂ)‖ =
      (1 / a ^ (1 / 2 : ℝ)) * ∑' n : ℤ, Real.exp (-((n : ℝ) + x) ^ 2 / (2 * s)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
    exact mul_nonneg (by positivity) (tsum_nonneg fun n => le_of_lt (Real.exp_pos _))
  have hlhs_norm : ∀ n : ℤ,
      ‖Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (n : ℂ) ^ 2 + 2 * (Real.pi : ℂ) * (-Complex.I * (x : ℂ)) * (n : ℂ))‖ =
      Real.exp (-(Real.pi * a) * (n : ℝ) ^ 2) := by
    intro n
    rw [Complex.norm_exp]
    congr 1
    have h1 : -(Real.pi : ℂ) * (a : ℂ) * (n : ℂ) ^ 2 = ((-(Real.pi * a) * (n : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    have h2 : 2 * (Real.pi : ℂ) * (-Complex.I * (x : ℂ)) * (n : ℂ) =
        Complex.I * (((-2 * Real.pi * x * (n : ℝ) : ℝ) : ℂ)) := by
      push_cast; ring
    rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im, neg_zero,
      add_zero]
  have hs_lhs_norm : Summable (fun n : ℤ => Real.exp (-(Real.pi * a) * (n : ℝ) ^ 2)) :=
    summable_exp_neg_mul_sq_int (c := Real.pi * a) (by positivity)
  have hs_norm_c : Summable (fun n : ℤ =>
      ‖Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (n : ℂ) ^ 2 +
        2 * (Real.pi : ℂ) * (-Complex.I * (x : ℂ)) * (n : ℂ))‖) :=
    hs_lhs_norm.congr fun n => (hlhs_norm n).symm
  have hbound :
      (1 / a ^ (1 / 2 : ℝ)) * ∑' n : ℤ, Real.exp (-((n : ℝ) + x) ^ 2 / (2 * s)) ≤
      ∑' n : ℤ, Real.exp (-Real.pi * a * (n : ℝ) ^ 2) := by
    rw [← hnorm_rhs, ← hpois]
    calc
      ‖∑' n : ℤ, Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (n : ℂ) ^ 2 +
          2 * (Real.pi : ℂ) * (-Complex.I * (x : ℂ)) * (n : ℂ))‖
        ≤ ∑' n : ℤ, ‖Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (n : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * (-Complex.I * (x : ℂ)) * (n : ℂ))‖ :=
          norm_tsum_le_tsum_norm hs_norm_c
      _ = ∑' n : ℤ, Real.exp (-Real.pi * a * (n : ℝ) ^ 2) := by
          simp_rw [hlhs_norm, neg_mul]
  have hreal_pois := Real.tsum_exp_neg_mul_int_sq ha_pos
  have hreal_rhs : (∑' n : ℤ, Real.exp (-Real.pi / a * (n : ℝ) ^ 2)) = ∑' n : ℤ, g1D s n := by
    congr 1
    ext n
    simp only [g1D, a]
    congr 1
    field_simp [ne_of_gt Real.pi_pos, ne_of_gt hs]
  rw [hreal_pois, hreal_rhs] at hbound
  have hfac_pos : 0 < 1 / a ^ (1 / 2 : ℝ) := by positivity
  exact le_of_mul_le_mul_left hbound hfac_pos

private lemma discrete_gaussian_mgf_le {s : ℝ} (hs : 0 < s) (lam : ℝ) :
    Summable (fun k : ℤ => Real.exp (-lam * (k : ℝ)) * g1D s k) ∧
    ∑' k : ℤ, Real.exp (-lam * (k : ℝ)) * g1D s k ≤
      Real.exp (s * lam ^ 2 / 2) * ∑' k : ℤ, g1D s k := by
  have hident : ∀ k : ℤ,
      Real.exp (-lam * (k : ℝ)) * g1D s k =
        Real.exp (s * lam ^ 2 / 2) * Real.exp (-((k : ℝ) + s * lam) ^ 2 / (2 * s)) := by
    intro k
    simp only [g1D]
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    field_simp [ne_of_gt hs]
    ring
  obtain ⟨hsumm, hle⟩ := shifted_gaussian_summable_and_le hs (s * lam)
  simp_rw [hident]
  refine ⟨hsumm.mul_left _, ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos _))

private noncomputable def wTΥ (b : ℝ) : ℝ :=
  if b < 2 then 0 else (1 / Real.pi) * b

private lemma wTΥ_pos {b : ℝ} (hb : 2 ≤ b) : 0 < wTΥ b := by
  simp only [wTΥ, not_lt.mpr hb, ↓reduceIte]
  have := Real.pi_pos
  have hb0 : 0 < b := by linarith
  positivity

private noncomputable def wTr (b τ : ℝ) (L₁ L₂ : ℕ → ℕ) (n : ℕ) (m : ℤ × ℤ) : ℝ :=
  if 2 ≤ b ∧ 0 < τ ∧ 2 ≤ L₁ n ∧ 2 ≤ L₂ n then
    let τn : ℝ := (L₂ n : ℝ) / (L₁ n : ℝ)
    Real.exp (-(τn * (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 / τn) / (2 * wTΥ b))
  else
    if m = (0, 0) then 1 else 0

private noncomputable def wTp (b τ : ℝ) (L₁ L₂ : ℕ → ℕ) (n : ℕ) (m : ℤ × ℤ) : ℝ :=
  if 2 ≤ b ∧ 0 < τ ∧ 2 ≤ L₁ n ∧ 2 ≤ L₂ n then
    let τn : ℝ := (L₂ n : ℝ) / (L₁ n : ℝ)
    let s1 : ℝ := wTΥ b / τn
    let s2 : ℝ := wTΥ b * τn
    (g1D s1 m.1 / ∑' k : ℤ, g1D s1 k) * (g1D s2 m.2 / ∑' k : ℤ, g1D s2 k)
  else
    if m = (0, 0) then 1 else 0

private lemma wTr_factor {b τ : ℝ} {L₁ L₂ : ℕ → ℕ} {n : ℕ}
    (hcond : 2 ≤ b ∧ 0 < τ ∧ 2 ≤ L₁ n ∧ 2 ≤ L₂ n) (m : ℤ × ℤ) :
    let τn : ℝ := (L₂ n : ℝ) / (L₁ n : ℝ)
    wTr b τ L₁ L₂ n m = g1D (wTΥ b / τn) m.1 * g1D (wTΥ b * τn) m.2 := by
  intro τn
  have hL1 : (0 : ℝ) < (L₁ n : ℝ) := by exact_mod_cast (by have := hcond.2.2.1; omega : 0 < L₁ n)
  have hL2 : (0 : ℝ) < (L₂ n : ℝ) := by exact_mod_cast (by have := hcond.2.2.2; omega : 0 < L₂ n)
  have hτn : 0 < τn := div_pos hL2 hL1
  have hΥ : 0 < wTΥ b := wTΥ_pos hcond.1
  simp only [wTr, hcond, and_self, ↓reduceIte, g1D, ← Real.exp_add]
  congr 1
  change -((L₂ n : ℝ) / (L₁ n : ℝ) * (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 / ((L₂ n : ℝ) / (L₁ n : ℝ))) /
      (2 * wTΥ b) =
    -(m.1 : ℝ) ^ 2 / (2 * (wTΥ b / ((L₂ n : ℝ) / (L₁ n : ℝ)))) +
      -(m.2 : ℝ) ^ 2 / (2 * (wTΥ b * ((L₂ n : ℝ) / (L₁ n : ℝ))))
  field_simp [ne_of_gt hL1, ne_of_gt hL2, ne_of_gt hΥ]
  ring

private lemma summable_prod_mul_nonneg {f g : ℤ → ℝ}
    (hf0 : ∀ k, 0 ≤ f k) (hg0 : ∀ k, 0 ≤ g k) (hf : Summable f) (hg : Summable g) :
    Summable (fun m : ℤ × ℤ => f m.1 * g m.2) ∧
    ∑' m : ℤ × ℤ, f m.1 * g m.2 = (∑' k : ℤ, f k) * (∑' k : ℤ, g k) := by
  have hfn : Summable (fun k => ‖f k‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hf0 _)] using hf
  have hgn : Summable (fun k => ‖g k‖) := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (hg0 _)] using hg
  refine ⟨summable_mul_of_summable_norm hfn hgn,
    (tsum_mul_tsum_of_summable_norm hfn hgn).symm⟩

/-- Explicit non-vacuity witness for `TorusAndLowTempInput` (Target 10). -/
theorem nonempty_torus_and_low_temp_input : Nonempty TorusAndLowTempInput := by
  refine ⟨{
    b_c := 2
    hb_c := by norm_num
    Υ := wTΥ
    hΥ_zero := by intro b _ hb; simp [wTΥ, hb]
    hΥ_crit := by simp [wTΥ]; ring
    hΥ_gt := by
      intro b hb
      simp only [wTΥ, not_lt.mpr (le_of_lt hb), ↓reduceIte]
      have := Real.pi_pos
      have h1 : 2 / Real.pi = (1 / Real.pi) * 2 := by ring
      rw [h1]
      exact mul_lt_mul_of_pos_left hb (by positivity)
    p_tor := wTp
    r_tor := wTr
    Υ_tw_seq := fun b τ L₁ L₂ n =>
      ((L₁ n : ℝ) / (L₂ n : ℝ)) * ∑' m : ℤ × ℤ, (m.2 : ℝ) ^ 2 * wTp b τ L₁ L₂ n m
    hp_nonneg := by
      intro b τ L₁ L₂ n m
      by_cases hcond : 2 ≤ b ∧ 0 < τ ∧ 2 ≤ L₁ n ∧ 2 ≤ L₂ n
      · simp only [wTp, hcond, and_self, ↓reduceIte]
        have hL1 : (0 : ℝ) < (L₁ n : ℝ) := by exact_mod_cast (by have := hcond.2.2.1; omega : 0 < L₁ n)
        have hL2 : (0 : ℝ) < (L₂ n : ℝ) := by exact_mod_cast (by have := hcond.2.2.2; omega : 0 < L₂ n)
        have hτn : 0 < (L₂ n : ℝ) / (L₁ n : ℝ) := div_pos hL2 hL1
        have hΥ : 0 < wTΥ b := wTΥ_pos hcond.1
        have hZ1 := tsum_g1D_pos (div_pos hΥ hτn)
        have hZ2 := tsum_g1D_pos (mul_pos hΥ hτn)
        have hg1 : 0 ≤ g1D (wTΥ b / ((L₂ n : ℝ) / (L₁ n : ℝ))) m.1 := le_of_lt (Real.exp_pos _)
        have hg2 : 0 ≤ g1D (wTΥ b * ((L₂ n : ℝ) / (L₁ n : ℝ))) m.2 := le_of_lt (Real.exp_pos _)
        positivity
      · simp only [wTp, hcond, ↓reduceIte]
        split_ifs <;> norm_num
    hp_sum_one := by
      intro b τ L₁ L₂ _hb hτ hL n
      by_cases hb2 : 2 ≤ b
      · have hcond : 2 ≤ b ∧ 0 < τ ∧ 2 ≤ L₁ n ∧ 2 ≤ L₂ n := ⟨hb2, hτ, (hL n).1, (hL n).2⟩
        have hL1 : (0 : ℝ) < (L₁ n : ℝ) := by exact_mod_cast (by have := (hL n).1; omega : 0 < L₁ n)
        have hL2 : (0 : ℝ) < (L₂ n : ℝ) := by exact_mod_cast (by have := (hL n).2; omega : 0 < L₂ n)
        have hτn : 0 < (L₂ n : ℝ) / (L₁ n : ℝ) := div_pos hL2 hL1
        have hΥ : 0 < wTΥ b := wTΥ_pos hb2
        let s1 := wTΥ b / ((L₂ n : ℝ) / (L₁ n : ℝ))
        let s2 := wTΥ b * ((L₂ n : ℝ) / (L₁ n : ℝ))
        have hs1 : 0 < s1 := div_pos hΥ hτn
        have hs2 : 0 < s2 := mul_pos hΥ hτn
        have hZ1 := tsum_g1D_pos hs1
        have hZ2 := tsum_g1D_pos hs2
        let f1 : ℤ → ℝ := fun k => g1D s1 k / ∑' j : ℤ, g1D s1 j
        let f2 : ℤ → ℝ := fun k => g1D s2 k / ∑' j : ℤ, g1D s2 j
        have hf1 : Summable f1 := (summable_g1D hs1).div_const _
        have hf2 : Summable f2 := (summable_g1D hs2).div_const _
        obtain ⟨hsumm, htsum⟩ := summable_prod_mul_nonneg (f := f1) (g := f2)
          (fun k => div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ1))
          (fun k => div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ2)) hf1 hf2
        have hfun : wTp b τ L₁ L₂ n = fun m : ℤ × ℤ => f1 m.1 * f2 m.2 := by
          ext m; simp only [wTp, hcond, and_self, ↓reduceIte, s1, s2, f1, f2]
        rw [hfun]
        refine ⟨hsumm, ?_⟩
        rw [htsum]
        simp only [f1, f2, tsum_div_const]
        rw [div_self (ne_of_gt hZ1), div_self (ne_of_gt hZ2), mul_one]
      · have hcond : ¬ (2 ≤ b ∧ 0 < τ ∧ 2 ≤ L₁ n ∧ 2 ≤ L₂ n) := fun h => hb2 h.1
        have hfun : wTp b τ L₁ L₂ n = fun m : ℤ × ℤ => if m = (0, 0) then (1 : ℝ) else 0 := by
          ext m; simp only [wTp, hcond, ↓reduceIte]
        rw [hfun]
        exact ⟨(hasSum_ite_eq ((0 : ℤ), (0 : ℤ)) (1 : ℝ)).summable, by simp⟩
    hp_ratio := by
      intro b τ L₁ L₂ n m
      by_cases hcond : 2 ≤ b ∧ 0 < τ ∧ 2 ≤ L₁ n ∧ 2 ≤ L₂ n
      · have hfac := wTr_factor hcond m
        simp only [wTp, hcond, and_self, ↓reduceIte]
        rw [hfac]
        have hg01 : g1D (wTΥ b / ((L₂ n : ℝ) / (L₁ n : ℝ))) 0 = 1 := by simp [g1D]
        have hg02 : g1D (wTΥ b * ((L₂ n : ℝ) / (L₁ n : ℝ))) 0 = 1 := by simp [g1D]
        simp only [hg01, hg02]
        ring
      · simp only [wTp, wTr, hcond, ↓reduceIte]
        split_ifs <;> simp
    hr_bounds := by
      intro b τ L₁ L₂ n m
      by_cases hcond : 2 ≤ b ∧ 0 < τ ∧ 2 ≤ L₁ n ∧ 2 ≤ L₂ n
      · have hL1 : (0 : ℝ) < (L₁ n : ℝ) := by exact_mod_cast (by have := hcond.2.2.1; omega : 0 < L₁ n)
        have hL2 : (0 : ℝ) < (L₂ n : ℝ) := by exact_mod_cast (by have := hcond.2.2.2; omega : 0 < L₂ n)
        have hτn : 0 < (L₂ n : ℝ) / (L₁ n : ℝ) := div_pos hL2 hL1
        have hΥ : 0 < wTΥ b := wTΥ_pos hcond.1
        simp only [wTr, hcond, and_self, ↓reduceIte]
        refine ⟨le_of_lt (Real.exp_pos _), Real.exp_le_one_iff.mpr ?_, by simp⟩
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
      · simp only [wTr, hcond, ↓reduceIte]
        split_ifs <;> norm_num
    hΥ_tw_eq := fun _ _ _ _ _ => rfl
    hmgf_m2 := by
      intro b τ L₁ L₂ hb hτ hL n lam
      have hL1 : (0 : ℝ) < (L₁ n : ℝ) := by exact_mod_cast (by have := (hL n).1; omega : 0 < L₁ n)
      have hL2 : (0 : ℝ) < (L₂ n : ℝ) := by exact_mod_cast (by have := (hL n).2; omega : 0 < L₂ n)
      have hcosh_nonneg : 0 ≤ b * (L₁ n : ℝ) * (L₂ n : ℝ) * (Real.cosh (lam / (L₁ n : ℝ)) - 1) := by
        have := Real.one_le_cosh (lam / (L₁ n : ℝ))
        have hprod : 0 ≤ b * (L₁ n : ℝ) * (L₂ n : ℝ) := by positivity
        nlinarith
      by_cases hb2 : 2 ≤ b
      · have hcond : 2 ≤ b ∧ 0 < τ ∧ 2 ≤ L₁ n ∧ 2 ≤ L₂ n := ⟨hb2, hτ, (hL n).1, (hL n).2⟩
        let τn : ℝ := (L₂ n : ℝ) / (L₁ n : ℝ)
        have hτn : 0 < τn := div_pos hL2 hL1
        have hΥ : 0 < wTΥ b := wTΥ_pos hb2
        let s1 := wTΥ b / τn
        let s2 := wTΥ b * τn
        have hs1 : 0 < s1 := div_pos hΥ hτn
        have hs2 : 0 < s2 := mul_pos hΥ hτn
        have hZ1 := tsum_g1D_pos hs1
        have hZ2 := tsum_g1D_pos hs2
        obtain ⟨hmgf_summ, hmgf_le⟩ := discrete_gaussian_mgf_le hs2 lam
        let f1 : ℤ → ℝ := fun k => g1D s1 k / ∑' j : ℤ, g1D s1 j
        let f2 : ℤ → ℝ := fun k => (Real.exp (-lam * (k : ℝ)) * g1D s2 k) / ∑' j : ℤ, g1D s2 j
        have hf1 : Summable f1 := (summable_g1D hs1).div_const _
        have hf2 : Summable f2 := hmgf_summ.div_const _
        obtain ⟨hsumm, htsum⟩ := summable_prod_mul_nonneg (f := f1) (g := f2)
          (fun k => div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ1))
          (fun k => div_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
            (le_of_lt hZ2))
          hf1 hf2
        have hfun : (fun m : ℤ × ℤ => Real.exp (-lam * (m.2 : ℝ)) * wTp b τ L₁ L₂ n m) =
            fun m : ℤ × ℤ => f1 m.1 * f2 m.2 := by
          ext m
          simp only [wTp, hcond, and_self, ↓reduceIte, s1, s2, τn, f1, f2]
          ring
        rw [hfun]
        refine ⟨hsumm, ?_⟩
        rw [htsum]
        simp only [f1, f2, tsum_div_const]
        rw [div_self (ne_of_gt hZ1), one_mul]
        have hdiv : (∑' k : ℤ, Real.exp (-lam * (k : ℝ)) * g1D s2 k) / (∑' j : ℤ, g1D s2 j) ≤
            Real.exp (s2 * lam ^ 2 / 2) := by
          rw [div_le_iff₀ hZ2]
          exact hmgf_le
        refine le_trans hdiv (Real.exp_le_exp.mpr ?_)
        have hΥ_le_b : wTΥ b ≤ b := by
          simp only [wTΥ, not_lt.mpr hb2, ↓reduceIte]
          have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
          have : 1 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr hpi
          nlinarith
        have hsq_le := sq_div_two_le_cosh_sub_one (lam / (L₁ n : ℝ))
        have hs2_eq : s2 * lam ^ 2 / 2 = wTΥ b * (L₁ n : ℝ) * (L₂ n : ℝ) * ((lam / (L₁ n : ℝ)) ^ 2 / 2) := by
          simp only [s2, τn]
          field_simp [ne_of_gt hL1]
        rw [hs2_eq]
        calc
          wTΥ b * (L₁ n : ℝ) * (L₂ n : ℝ) * ((lam / (L₁ n : ℝ)) ^ 2 / 2)
            ≤ b * (L₁ n : ℝ) * (L₂ n : ℝ) * ((lam / (L₁ n : ℝ)) ^ 2 / 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΥ_le_b (le_of_lt hL1))
                (le_of_lt hL2)
          _ ≤ b * (L₁ n : ℝ) * (L₂ n : ℝ) * (Real.cosh (lam / (L₁ n : ℝ)) - 1) :=
              mul_le_mul_of_nonneg_left hsq_le (by positivity)
      · have hcond : ¬ (2 ≤ b ∧ 0 < τ ∧ 2 ≤ L₁ n ∧ 2 ≤ L₂ n) := fun h => hb2 h.1
        have hfun : (fun m : ℤ × ℤ => Real.exp (-lam * (m.2 : ℝ)) * wTp b τ L₁ L₂ n m) =
            fun m : ℤ × ℤ => if m = (0, 0) then (1 : ℝ) else 0 := by
          ext m
          simp only [wTp, hcond, ↓reduceIte]
          split_ifs with hm
          · simp [hm]
          · simp
        rw [hfun]
        refine ⟨(hasSum_ite_eq (0, 0) (1 : ℝ)).summable, ?_⟩
        rw [tsum_ite_eq]
        exact Real.one_le_exp hcosh_nonneg
    hmgf_m1 := by
      intro b τ L₁ L₂ hb hτ hL n lam
      have hL1 : (0 : ℝ) < (L₁ n : ℝ) := by exact_mod_cast (by have := (hL n).1; omega : 0 < L₁ n)
      have hL2 : (0 : ℝ) < (L₂ n : ℝ) := by exact_mod_cast (by have := (hL n).2; omega : 0 < L₂ n)
      have hcosh_nonneg : 0 ≤ b * (L₁ n : ℝ) * (L₂ n : ℝ) * (Real.cosh (lam / (L₂ n : ℝ)) - 1) := by
        have := Real.one_le_cosh (lam / (L₂ n : ℝ))
        have hprod : 0 ≤ b * (L₁ n : ℝ) * (L₂ n : ℝ) := by positivity
        nlinarith
      by_cases hb2 : 2 ≤ b
      · have hcond : 2 ≤ b ∧ 0 < τ ∧ 2 ≤ L₁ n ∧ 2 ≤ L₂ n := ⟨hb2, hτ, (hL n).1, (hL n).2⟩
        let τn : ℝ := (L₂ n : ℝ) / (L₁ n : ℝ)
        have hτn : 0 < τn := div_pos hL2 hL1
        have hΥ : 0 < wTΥ b := wTΥ_pos hb2
        let s1 := wTΥ b / τn
        let s2 := wTΥ b * τn
        have hs1 : 0 < s1 := div_pos hΥ hτn
        have hs2 : 0 < s2 := mul_pos hΥ hτn
        have hZ1 := tsum_g1D_pos hs1
        have hZ2 := tsum_g1D_pos hs2
        obtain ⟨hmgf_summ, hmgf_le⟩ := discrete_gaussian_mgf_le hs1 lam
        let f1 : ℤ → ℝ := fun k => (Real.exp (-lam * (k : ℝ)) * g1D s1 k) / ∑' j : ℤ, g1D s1 j
        let f2 : ℤ → ℝ := fun k => g1D s2 k / ∑' j : ℤ, g1D s2 j
        have hf1 : Summable f1 := hmgf_summ.div_const _
        have hf2 : Summable f2 := (summable_g1D hs2).div_const _
        obtain ⟨hsumm, htsum⟩ := summable_prod_mul_nonneg (f := f1) (g := f2)
          (fun k => div_nonneg (mul_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt (Real.exp_pos _)))
            (le_of_lt hZ1))
          (fun k => div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hZ2))
          hf1 hf2
        have hfun : (fun m : ℤ × ℤ => Real.exp (-lam * (m.1 : ℝ)) * wTp b τ L₁ L₂ n m) =
            fun m : ℤ × ℤ => f1 m.1 * f2 m.2 := by
          ext m
          simp only [wTp, hcond, and_self, ↓reduceIte, s1, s2, τn, f1, f2]
          ring
        rw [hfun]
        refine ⟨hsumm, ?_⟩
        rw [htsum]
        simp only [f1, f2, tsum_div_const]
        rw [div_self (ne_of_gt hZ2), mul_one]
        have hdiv : (∑' k : ℤ, Real.exp (-lam * (k : ℝ)) * g1D s1 k) / (∑' j : ℤ, g1D s1 j) ≤
            Real.exp (s1 * lam ^ 2 / 2) := by
          rw [div_le_iff₀ hZ1]
          exact hmgf_le
        refine le_trans hdiv (Real.exp_le_exp.mpr ?_)
        have hΥ_le_b : wTΥ b ≤ b := by
          simp only [wTΥ, not_lt.mpr hb2, ↓reduceIte]
          have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
          have : 1 / Real.pi ≤ 1 := (div_le_one Real.pi_pos).mpr hpi
          nlinarith
        have hsq_le := sq_div_two_le_cosh_sub_one (lam / (L₂ n : ℝ))
        have hs1_eq : s1 * lam ^ 2 / 2 = wTΥ b * (L₁ n : ℝ) * (L₂ n : ℝ) * ((lam / (L₂ n : ℝ)) ^ 2 / 2) := by
          simp only [s1, τn]
          field_simp [ne_of_gt hL2]
        rw [hs1_eq]
        calc
          wTΥ b * (L₁ n : ℝ) * (L₂ n : ℝ) * ((lam / (L₂ n : ℝ)) ^ 2 / 2)
            ≤ b * (L₁ n : ℝ) * (L₂ n : ℝ) * ((lam / (L₂ n : ℝ)) ^ 2 / 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hΥ_le_b (le_of_lt hL1))
                (le_of_lt hL2)
          _ ≤ b * (L₁ n : ℝ) * (L₂ n : ℝ) * (Real.cosh (lam / (L₂ n : ℝ)) - 1) :=
              mul_le_mul_of_nonneg_left hsq_le (by positivity)
      · have hcond : ¬ (2 ≤ b ∧ 0 < τ ∧ 2 ≤ L₁ n ∧ 2 ≤ L₂ n) := fun h => hb2 h.1
        have hfun : (fun m : ℤ × ℤ => Real.exp (-lam * (m.1 : ℝ)) * wTp b τ L₁ L₂ n m) =
            fun m : ℤ × ℤ => if m = (0, 0) then (1 : ℝ) else 0 := by
          ext m
          simp only [wTp, hcond, ↓reduceIte]
          split_ifs with hm
          · simp [hm]
          · simp
        rw [hfun]
        refine ⟨(hasSum_ite_eq (0, 0) (1 : ℝ)).summable, ?_⟩
        rw [tsum_ite_eq]
        exact Real.one_le_exp hcosh_nonneg
    hr_lim := by
      intro b τ L₁ L₂ _hb hτ hL _hL1 hratio m
      by_cases hb2 : b < 2
      · simp only [hb2, ↓reduceIte]
        have hconst : (fun n => wTr b τ L₁ L₂ n m) = fun _ => if m = (0, 0) then (1 : ℝ) else 0 := by
          ext n
          have hcond : ¬ (2 ≤ b ∧ 0 < τ ∧ 2 ≤ L₁ n ∧ 2 ≤ L₂ n) := fun h => by linarith [h.1]
          simp [wTr, hcond]
        rw [hconst]
        exact tendsto_const_nhds
      · simp only [hb2, ↓reduceIte]
        have hb2' : 2 ≤ b := not_lt.mp hb2
        have hfun : (fun n => wTr b τ L₁ L₂ n m) = fun n =>
            Real.exp (-(((L₂ n : ℝ) / (L₁ n : ℝ)) * (m.1 : ℝ) ^ 2 +
              (m.2 : ℝ) ^ 2 / ((L₂ n : ℝ) / (L₁ n : ℝ))) / (2 * wTΥ b)) := by
          ext n
          have hcond : 2 ≤ b ∧ 0 < τ ∧ 2 ≤ L₁ n ∧ 2 ≤ L₂ n := ⟨hb2', hτ, (hL n).1, (hL n).2⟩
          simp [wTr, hcond]
        rw [hfun]
        have ht1 : Tendsto (fun n => (L₂ n : ℝ) / (L₁ n : ℝ) * (m.1 : ℝ) ^ 2) atTop
            (nhds (τ * (m.1 : ℝ) ^ 2)) := hratio.mul_const ((m.1 : ℝ) ^ 2)
        have ht2 : Tendsto (fun n => (m.2 : ℝ) ^ 2 / ((L₂ n : ℝ) / (L₁ n : ℝ))) atTop
            (nhds ((m.2 : ℝ) ^ 2 / τ)) :=
          (tendsto_const_nhds (x := (m.2 : ℝ) ^ 2)).div hratio (ne_of_gt hτ)
        exact Real.continuous_exp.continuousAt.tendsto.comp ((ht1.add ht2).neg.div_const (2 * wTΥ b))
    M := fun b n => if n = 0 then 1 else (n : ℝ) ^ (-(spinExponent (wTΥ b) / 2))
    C_corr := fun b r => (if r = 0 then 1 else (r : ℝ) ^ (-(spinExponent (wTΥ b) / 2))) ^ 2
    G_diag := fun n => (1 / (2 * Real.pi)) * Real.log (n : ℝ)
    c₀ := 0
    c_shape := fun _ => 1
    hM_pos := by
      intro b _ n hn
      have hn0 : n ≠ 0 := by omega
      simp only [hn0, ↓reduceIte]
      exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < n)) _
    hc_shape_pos := fun _ _ => zero_lt_one
    hG_diag := by
      have hzero : (fun n : ℕ => (1 / (2 * Real.pi)) * Real.log (n : ℝ) -
          (1 / (2 * Real.pi)) * Real.log (n : ℝ)) = fun _ => (0 : ℝ) := by
        ext n; ring
      rw [hzero]
      exact tendsto_const_nhds
    hM_geom := by
      intro b _
      refine ⟨1, 2, 0, 0, le_rfl, le_rfl, le_rfl, le_rfl, zero_lt_one, fun j => ?_⟩
      have hne1 : (2 : ℕ) ^ (j + 1) ≠ 0 := by positivity
      have hne0 : (2 : ℕ) ^ j ≠ 0 := by positivity
      simp only [one_mul, hne1, hne0, ↓reduceIte, Nat.cast_pow, Nat.cast_ofNat, zero_mul]
      have h2pos : (0 : ℝ) < (2 : ℝ) := by norm_num
      have hr1 : Real.log (((2 : ℝ) ^ (j + 1)) ^ (-(spinExponent (wTΥ b) / 2))) =
          -(spinExponent (wTΥ b) / 2) * ((j + 1 : ℕ) : ℝ) * Real.log 2 := by
        rw [Real.log_rpow (pow_pos h2pos _), Real.log_pow]
        ring
      have hr0 : Real.log (((2 : ℝ) ^ j) ^ (-(spinExponent (wTΥ b) / 2))) =
          -(spinExponent (wTΥ b) / 2) * (j : ℝ) * Real.log 2 := by
        rw [Real.log_rpow (pow_pos h2pos _), Real.log_pow]
        ring
      rw [hr1, hr0]
      push_cast
      have hzero : -(spinExponent (wTΥ b) / 2) * ((j : ℝ) + 1) * Real.log 2 -
          -(spinExponent (wTΥ b) / 2) * (j : ℝ) * Real.log 2 +
          spinExponent (wTΥ b) / 2 * Real.log 2 = 0 := by ring
      rw [hzero, abs_zero]
    hM_ratio := by
      intro b _ u v d hd huv _hu hratio
      have hcont : ContinuousAt (fun x : ℝ => x ^ (-(spinExponent (wTΥ b) / 2))) d :=
        Real.continuousAt_rpow_const d _ (Or.inl (ne_of_gt hd))
      have htend := (hcont.tendsto.comp hratio)
      refine htend.congr' ?_
      refine Filter.Eventually.of_forall fun k => ?_
      have hu0 : u k ≠ 0 := by have := (huv k).1; omega
      have hv0 : v k ≠ 0 := by have := (huv k).2; omega
      simp only [Function.comp_apply, hu0, hv0, ↓reduceIte]
      exact Real.div_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _) _
    hC_shape := by
      intro b _
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with r hr
      have hr0 : r ≠ 0 := by omega
      have hpos : (0 : ℝ) < (r : ℝ) ^ (-(spinExponent (wTΥ b) / 2)) :=
        Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < r)) _
      simp only [hr0, ↓reduceIte]
      exact (div_self (ne_of_gt (pow_pos hpos 2))).symm
  }⟩

end NelsonKosterlitzXY
