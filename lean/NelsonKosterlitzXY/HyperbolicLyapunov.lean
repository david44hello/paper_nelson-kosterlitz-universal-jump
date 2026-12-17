-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NelsonKosterlitzXY.Core
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Target 2 — Hyperbolic RG Flow and Small-Weighted Lyapunov Tail Contraction

Proves `target2_hyperbolic_ode_and_lyapunov_tail`:
1. Exact hyperbolic RG ODE `(X(w), Y(w)) = (k₀ coth(k₀ w), k₀ csch(k₀ w))`, first integral
   `X² - Y² = k₀²`, small-`w` limits `(k₀²/3, -k₀²/6)`, and large-`w` limits `(k₀, 0)` (Prop. 3.2(2));
2. Discrete small-weighted Lyapunov tail contraction `M_j = |y_j| + λ₀ q_j` locking
   `|x_j - k₀ δ| ≤ ζ₀ k₀ δ`, `q_j ≤ δ^(3/2)`, `M_j ≤ (1 - (3/4) k₀ δ)^(j - j_*) M_{j_*}`, and
   `|y_j| + q_j ≤ δ^12` at logarithmic time (Prop. 3.2(3), Eqs. 3.6--3.9).
-/

@[expose] public section

namespace NelsonKosterlitzXY

open scoped BigOperators Topology
open Filter

/-! ### 1. Exact Hyperbolic RG ODE and Asymptotics -/

private lemma hyp_ode_and_invariant (k₀ w : ℝ) (hk₀ : 0 < k₀) (hw : 0 < w) :
    HasDerivAt (hypX k₀) (-(hypY k₀ w) ^ 2) w ∧
    HasDerivAt (hypY k₀) (-(hypX k₀ w) * hypY k₀ w) w ∧
    (hypX k₀ w) ^ 2 - (hypY k₀ w) ^ 2 = k₀ ^ 2 := by
  have hkw : 0 < k₀ * w := mul_pos hk₀ hw
  have hsh_pos : 0 < Real.sinh (k₀ * w) := Real.sinh_pos_iff.mpr hkw
  have hsh_ne : Real.sinh (k₀ * w) ≠ 0 := hsh_pos.ne'
  have hid : Real.cosh (k₀ * w) ^ 2 - Real.sinh (k₀ * w) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq _
  have hlin : HasDerivAt (fun t : ℝ => k₀ * t) k₀ w := by
    simpa using (hasDerivAt_id w).const_mul k₀
  have hcosh : HasDerivAt (fun t : ℝ => Real.cosh (k₀ * t)) (Real.sinh (k₀ * w) * k₀) w := by
    simpa [Function.comp_def] using (Real.hasDerivAt_cosh (k₀ * w)).comp w hlin
  have hsinh : HasDerivAt (fun t : ℝ => Real.sinh (k₀ * t)) (Real.cosh (k₀ * w) * k₀) w := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sinh (k₀ * w)).comp w hlin
  refine ⟨?_, ?_, ?_⟩
  · have hq := (hcosh.div hsinh hsh_ne).const_mul k₀
    have hval :
        k₀ * ((Real.sinh (k₀ * w) * k₀ * Real.sinh (k₀ * w) -
          Real.cosh (k₀ * w) * (Real.cosh (k₀ * w) * k₀)) / Real.sinh (k₀ * w) ^ 2) =
        -(hypY k₀ w) ^ 2 := by
      unfold hypY
      field_simp [hsh_ne]
      nlinarith [hid]
    rw [hval] at hq
    exact hq
  · have hq := (hasDerivAt_const w k₀).div hsinh hsh_ne
    have hval :
        (0 * Real.sinh (k₀ * w) - k₀ * (Real.cosh (k₀ * w) * k₀)) / Real.sinh (k₀ * w) ^ 2 =
        -(hypX k₀ w) * hypY k₀ w := by
      unfold hypX hypY
      field_simp [hsh_ne]
      ring
    rw [hval] at hq
    exact hq
  · unfold hypX hypY
    field_simp [hsh_ne]
    nlinarith [hid]

private lemma sinh_cosh_taylor_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    1 + t ^ 2 / 2 + t ^ 4 / 24 ≤ Real.cosh t ∧
    Real.cosh t ≤ 1 + t ^ 2 / 2 + t ^ 4 / 12 ∧
    t + t ^ 3 / 6 ≤ Real.sinh t ∧
    Real.sinh t ≤ t + t ^ 3 / 6 + t ^ 5 / 60 := by
  have hstep : ∀ {f f' : ℝ → ℝ}, (∀ x, HasDerivAt f (f' x) x) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f' x) → f 0 = 0 →
      ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x := by
    intro f f' hf hf' hf0 x hx
    have hmono : MonotoneOn f (Set.Icc 0 1) :=
      monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (continuous_iff_continuousAt.mpr (fun y => (hf y).continuousAt)).continuousOn
        (fun y _ => (hf y).differentiableAt.differentiableWithinAt)
        (fun y hy => by rw [(hf y).deriv]; exact hf' y (interior_subset hy))
    have := hmono (Set.left_mem_Icc.mpr zero_le_one) hx hx.1
    linarith
  have hcosh_ge1 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Real.cosh x - 1 := by
    intro x _; linarith [Real.one_le_cosh x]
  have hsinh_ge_t : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Real.sinh x - x :=
    hstep (f' := fun x => Real.cosh x - 1)
      (fun x => (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x))
      hcosh_ge1 (by simp)
  have hcosh_ge2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Real.cosh x - (1 + x ^ 2 / 2) :=
    hstep (f' := fun x => Real.sinh x - x)
      (fun x => by
        have h1 := Real.hasDerivAt_cosh x
        have h2 : HasDerivAt (fun y : ℝ => 1 + y ^ 2 / 2) x x := by
          have := ((hasDerivAt_pow 2 x).div_const 2).const_add 1
          convert this using 1; ring
        exact h1.sub h2)
      hsinh_ge_t (by simp)
  have hsinh_ge3 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Real.sinh x - (x + x ^ 3 / 6) :=
    hstep (f' := fun x => Real.cosh x - (1 + x ^ 2 / 2))
      (fun x => by
        have h1 := Real.hasDerivAt_sinh x
        have h2 : HasDerivAt (fun y : ℝ => y + y ^ 3 / 6) (1 + x ^ 2 / 2) x := by
          have := (hasDerivAt_id x).fun_add ((hasDerivAt_pow 3 x).div_const 6)
          convert this using 1; norm_num; ring
        exact h1.sub h2)
      hcosh_ge2 (by simp)
  have hcosh_ge4 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Real.cosh x - (1 + x ^ 2 / 2 + x ^ 4 / 24) :=
    hstep (f' := fun x => Real.sinh x - (x + x ^ 3 / 6))
      (fun x => by
        have h1 := Real.hasDerivAt_cosh x
        have h2 : HasDerivAt (fun y : ℝ => 1 + y ^ 2 / 2 + y ^ 4 / 24) (x + x ^ 3 / 6) x := by
          have := (((hasDerivAt_pow 2 x).div_const 2).const_add 1).fun_add ((hasDerivAt_pow 4 x).div_const 24)
          convert this using 1; norm_num; ring
        exact h1.sub h2)
      hsinh_ge3 (by simp)
  -- Upper chain starting from `cosh x ≤ 2` on `[0, 1]` (since `exp 1 < 3`, `exp (-x) ≤ 1`).
  have hcosh_le2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 2 - Real.cosh x := by
    intro x hx
    rw [Real.cosh_eq]
    have h1 : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx.2
    have h2 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have h3 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hx.1])
    linarith
  have hsinh_le2x : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 2 * x - Real.sinh x :=
    hstep (f' := fun x => 2 - Real.cosh x)
      (fun x => by
        have h1 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
          simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
        exact h1.sub (Real.hasDerivAt_sinh x))
      hcosh_le2 (by simp)
  have hcosh_le_x2 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (1 + x ^ 2) - Real.cosh x :=
    hstep (f' := fun x => 2 * x - Real.sinh x)
      (fun x => by
        have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2) (2 * x) x := by
          have := (hasDerivAt_pow 2 x).const_add (1 : ℝ)
          convert this using 1; norm_num
        exact h1.sub (Real.hasDerivAt_cosh x))
      hsinh_le2x (by simp)
  have hsinh_le3 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (x + x ^ 3 / 3) - Real.sinh x :=
    hstep (f' := fun x => (1 + x ^ 2) - Real.cosh x)
      (fun x => by
        have h1 : HasDerivAt (fun y : ℝ => y + y ^ 3 / 3) (1 + x ^ 2) x := by
          have := (hasDerivAt_id x).fun_add ((hasDerivAt_pow 3 x).div_const 3)
          convert this using 1; norm_num; ring
        exact h1.sub (Real.hasDerivAt_sinh x))
      hcosh_le_x2 (by simp)
  have hcosh_le4 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (1 + x ^ 2 / 2 + x ^ 4 / 12) - Real.cosh x :=
    hstep (f' := fun x => (x + x ^ 3 / 3) - Real.sinh x)
      (fun x => by
        have h1 : HasDerivAt (fun y : ℝ => 1 + y ^ 2 / 2 + y ^ 4 / 12) (x + x ^ 3 / 3) x := by
          have := (((hasDerivAt_pow 2 x).div_const 2).const_add 1).fun_add ((hasDerivAt_pow 4 x).div_const 12)
          convert this using 1; norm_num; ring
        exact h1.sub (Real.hasDerivAt_cosh x))
      hsinh_le3 (by simp)
  have hsinh_le5 : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (x + x ^ 3 / 6 + x ^ 5 / 60) - Real.sinh x :=
    hstep (f' := fun x => (1 + x ^ 2 / 2 + x ^ 4 / 12) - Real.cosh x)
      (fun x => by
        have h1 : HasDerivAt (fun y : ℝ => y + y ^ 3 / 6 + y ^ 5 / 60) (1 + x ^ 2 / 2 + x ^ 4 / 12) x := by
          have := ((hasDerivAt_id x).fun_add ((hasDerivAt_pow 3 x).div_const 6)).fun_add
            ((hasDerivAt_pow 5 x).div_const 60)
          convert this using 1; norm_num; ring
        exact h1.sub (Real.hasDerivAt_sinh x))
      hcosh_le4 (by simp)
  exact ⟨by linarith [hcosh_ge4 t ⟨ht0, ht1⟩], by linarith [hcosh_le4 t ⟨ht0, ht1⟩],
    by linarith [hsinh_ge3 t ⟨ht0, ht1⟩], by linarith [hsinh_le5 t ⟨ht0, ht1⟩]⟩

private lemma hyp_small_and_large_limits (k₀ : ℝ) (hk₀ : 0 < k₀) :
    Tendsto (fun w : ℝ => (hypX k₀ w - w⁻¹) / w) (nhdsWithin 0 (Set.Ioi 0)) (nhds (k₀ ^ 2 / 3)) ∧
    Tendsto (fun w : ℝ => (hypY k₀ w - w⁻¹) / w) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(k₀ ^ 2 / 6))) ∧
    Tendsto (hypX k₀) atTop (nhds k₀) ∧
    Tendsto (hypY k₀) atTop (nhds 0) := by
  have hsmall_nhds : ∀ᶠ w in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < w ∧ k₀ * w ≤ 1 := by
    have hlt : ∀ᶠ w in nhds (0 : ℝ), w < k₀⁻¹ := Iio_mem_nhds (inv_pos.mpr hk₀)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt] with w hw hwk
    refine ⟨hw, ?_⟩
    have := mul_le_mul_of_nonneg_left hwk.le hk₀.le
    rwa [mul_inv_cancel₀ hk₀.ne'] at this
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `(hypX k₀ w - w⁻¹) / w → k₀² / 3`
    have hzero : Tendsto (fun w : ℝ => (hypX k₀ w - w⁻¹) / w - k₀ ^ 2 / 3)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hdom : Tendsto (fun w : ℝ => k₀ ^ 4 * w ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hcont : Continuous (fun w : ℝ => k₀ ^ 4 * w ^ 2) := by fun_prop
        simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [hsmall_nhds] with w ⟨hw, hkw1⟩
      set t : ℝ := k₀ * w
      have ht_pos : 0 < t := mul_pos hk₀ hw
      have hsh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht_pos
      have htb := sinh_cosh_taylor_bounds ht_pos.le hkw1
      have hrew : (hypX k₀ w - w⁻¹) / w - k₀ ^ 2 / 3 =
          k₀ ^ 2 * ((t * Real.cosh t - Real.sinh t) / (t ^ 2 * Real.sinh t) - 1 / 3) := by
        unfold hypX
        simp only [t]
        field_simp [hw.ne', hk₀.ne', hsh_pos.ne']
      rw [hrew, Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hk₀)]
      have hnum_eq : (t * Real.cosh t - Real.sinh t) / (t ^ 2 * Real.sinh t) - 1 / 3 =
          (3 * t * Real.cosh t - (3 + t ^ 2) * Real.sinh t) / (3 * t ^ 2 * Real.sinh t) := by
        field_simp [ht_pos.ne', hsh_pos.ne']
        ring
      rw [hnum_eq, abs_div, abs_of_pos (by positivity : 0 < 3 * t ^ 2 * Real.sinh t)]
      have hden_ge : 3 * t ^ 3 ≤ 3 * t ^ 2 * Real.sinh t := by
        have : t ≤ Real.sinh t := by nlinarith [htb.2.2.1]
        nlinarith
      have hnum_lo : -(t ^ 5) ≤ 3 * t * Real.cosh t - (3 + t ^ 2) * Real.sinh t := by
        have h1 : 3 * t * (1 + t ^ 2 / 2 + t ^ 4 / 24) ≤ 3 * t * Real.cosh t :=
          mul_le_mul_of_nonneg_left htb.1 (by positivity)
        have h2 : (3 + t ^ 2) * Real.sinh t ≤ (3 + t ^ 2) * (t + t ^ 3 / 6 + t ^ 5 / 60) :=
          mul_le_mul_of_nonneg_left htb.2.2.2 (by positivity)
        have ht7 : t ^ 7 ≤ t ^ 5 := by
          have : t ^ 2 ≤ 1 := by nlinarith
          nlinarith [pow_nonneg ht_pos.le 5]
        nlinarith
      have hnum_hi : 3 * t * Real.cosh t - (3 + t ^ 2) * Real.sinh t ≤ t ^ 5 := by
        have h1 : 3 * t * Real.cosh t ≤ 3 * t * (1 + t ^ 2 / 2 + t ^ 4 / 12) :=
          mul_le_mul_of_nonneg_left htb.2.1 (by positivity)
        have h2 : (3 + t ^ 2) * (t + t ^ 3 / 6) ≤ (3 + t ^ 2) * Real.sinh t :=
          mul_le_mul_of_nonneg_left htb.2.2.1 (by positivity)
        nlinarith
      have hnum_abs : |3 * t * Real.cosh t - (3 + t ^ 2) * Real.sinh t| ≤ t ^ 5 :=
        abs_le.mpr ⟨hnum_lo, hnum_hi⟩
      have hfrac : |3 * t * Real.cosh t - (3 + t ^ 2) * Real.sinh t| / (3 * t ^ 2 * Real.sinh t) ≤ t ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        calc
          |3 * t * Real.cosh t - (3 + t ^ 2) * Real.sinh t| ≤ t ^ 5 := hnum_abs
          _ ≤ 3 * t ^ 5 := by nlinarith [pow_nonneg ht_pos.le 5]
          _ = t ^ 2 * (3 * t ^ 3) := by ring
          _ ≤ t ^ 2 * (3 * t ^ 2 * Real.sinh t) := by gcongr
      calc
        k₀ ^ 2 * (|3 * t * Real.cosh t - (3 + t ^ 2) * Real.sinh t| / (3 * t ^ 2 * Real.sinh t))
            ≤ k₀ ^ 2 * t ^ 2 := by gcongr
        _ = k₀ ^ 4 * w ^ 2 := by simp only [t]; ring
    have hadd := hzero.add (tendsto_const_nhds (x := k₀ ^ 2 / 3))
    rw [zero_add] at hadd
    exact hadd.congr (fun w => by ring)
  · -- `(hypY k₀ w - w⁻¹) / w → -(k₀² / 6)`
    have hzero : Tendsto (fun w : ℝ => (hypY k₀ w - w⁻¹) / w - (-(k₀ ^ 2 / 6)))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      have hdom : Tendsto (fun w : ℝ => k₀ ^ 4 * w ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        have hcont : Continuous (fun w : ℝ => k₀ ^ 4 * w ^ 2) := by fun_prop
        simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [hsmall_nhds] with w ⟨hw, hkw1⟩
      set t : ℝ := k₀ * w
      have ht_pos : 0 < t := mul_pos hk₀ hw
      have hsh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr ht_pos
      have htb := sinh_cosh_taylor_bounds ht_pos.le hkw1
      have hrew : (hypY k₀ w - w⁻¹) / w - (-(k₀ ^ 2 / 6)) =
          k₀ ^ 2 * ((6 * t + (t ^ 2 - 6) * Real.sinh t) / (6 * t ^ 2 * Real.sinh t)) := by
        unfold hypY
        simp only [t]
        field_simp [hw.ne', hk₀.ne', hsh_pos.ne']
        ring
      rw [hrew, Real.norm_eq_abs, abs_mul, abs_of_pos (sq_pos_of_pos hk₀), abs_div,
        abs_of_pos (by positivity : 0 < 6 * t ^ 2 * Real.sinh t)]
      have hden_ge : 6 * t ^ 3 ≤ 6 * t ^ 2 * Real.sinh t := by
        have : t ≤ Real.sinh t := by nlinarith [htb.2.2.1]
        nlinarith
      have hnum_lo : -(t ^ 5) ≤ 6 * t + (t ^ 2 - 6) * Real.sinh t := by
        have h1 : 6 * Real.sinh t ≤ 6 * (t + t ^ 3 / 6 + t ^ 5 / 60) := by linarith [htb.2.2.2]
        have h2 : t ^ 2 * (t + t ^ 3 / 6) ≤ t ^ 2 * Real.sinh t :=
          mul_le_mul_of_nonneg_left htb.2.2.1 (by positivity)
        nlinarith
      have hnum_hi : 6 * t + (t ^ 2 - 6) * Real.sinh t ≤ t ^ 5 := by
        have h1 : 6 * (t + t ^ 3 / 6) ≤ 6 * Real.sinh t := by linarith [htb.2.2.1]
        have h2 : t ^ 2 * Real.sinh t ≤ t ^ 2 * (t + t ^ 3 / 6 + t ^ 5 / 60) :=
          mul_le_mul_of_nonneg_left htb.2.2.2 (by positivity)
        have ht7 : t ^ 7 ≤ t ^ 5 := by
          have : t ^ 2 ≤ 1 := by nlinarith
          nlinarith [pow_nonneg ht_pos.le 5]
        nlinarith
      have hnum_abs : |6 * t + (t ^ 2 - 6) * Real.sinh t| ≤ t ^ 5 :=
        abs_le.mpr ⟨hnum_lo, hnum_hi⟩
      have hfrac : |6 * t + (t ^ 2 - 6) * Real.sinh t| / (6 * t ^ 2 * Real.sinh t) ≤ t ^ 2 := by
        rw [div_le_iff₀ (by positivity)]
        calc
          |6 * t + (t ^ 2 - 6) * Real.sinh t| ≤ t ^ 5 := hnum_abs
          _ ≤ 6 * t ^ 5 := by nlinarith [pow_nonneg ht_pos.le 5]
          _ = t ^ 2 * (6 * t ^ 3) := by ring
          _ ≤ t ^ 2 * (6 * t ^ 2 * Real.sinh t) := by gcongr
      calc
        k₀ ^ 2 * (|6 * t + (t ^ 2 - 6) * Real.sinh t| / (6 * t ^ 2 * Real.sinh t))
            ≤ k₀ ^ 2 * t ^ 2 := by gcongr
        _ = k₀ ^ 4 * w ^ 2 := by simp only [t]; ring
    have hadd := hzero.add (tendsto_const_nhds (x := -(k₀ ^ 2 / 6)))
    rw [zero_add] at hadd
    exact hadd.congr (fun w => by ring)
  · -- `hypX k₀ w → k₀` as `w → ∞`
    have hkw_top : Tendsto (fun w : ℝ => k₀ * w) atTop atTop :=
      Tendsto.const_mul_atTop hk₀ tendsto_id
    have hexp_zero : Tendsto (fun w : ℝ => Real.exp (-(2 * (k₀ * w)))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (Tendsto.const_mul_atTop zero_lt_two hkw_top))
    have hratio : Tendsto (fun w : ℝ => k₀ * ((1 + Real.exp (-(2 * (k₀ * w)))) /
        (1 - Real.exp (-(2 * (k₀ * w)))))) atTop (nhds k₀) := by
      have hnum : Tendsto (fun w : ℝ => 1 + Real.exp (-(2 * (k₀ * w)))) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hexp_zero
      have hden : Tendsto (fun w : ℝ => 1 - Real.exp (-(2 * (k₀ * w)))) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hexp_zero
      have hdiv := hnum.div hden one_ne_zero
      rw [div_one] at hdiv
      simpa using (tendsto_const_nhds (x := k₀)).mul hdiv
    refine hratio.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with w hw
    have hkw : 0 < k₀ * w := mul_pos hk₀ hw
    have hsh_ne : Real.sinh (k₀ * w) ≠ 0 := (Real.sinh_pos_iff.mpr hkw).ne'
    have hexp_ne : Real.exp (k₀ * w) ≠ 0 := Real.exp_ne_zero _
    have h1sub_ne : 1 - Real.exp (-(2 * (k₀ * w))) ≠ 0 := by
      have : Real.exp (-(2 * (k₀ * w))) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
    unfold hypX
    rw [Real.cosh_eq, Real.sinh_eq]
    congr 1
    have hexp_neg : Real.exp (-(2 * (k₀ * w))) = Real.exp (-(k₀ * w)) / Real.exp (k₀ * w) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [hexp_neg]
    field_simp [hexp_ne]
  · -- `hypY k₀ w → 0` as `w → ∞`
    have hkw_top : Tendsto (fun w : ℝ => k₀ * w) atTop atTop :=
      Tendsto.const_mul_atTop hk₀ tendsto_id
    have hsh_top : Tendsto (fun w : ℝ => Real.sinh (k₀ * w)) atTop atTop := by
      have hexp_top : Tendsto (fun w : ℝ => Real.exp (k₀ * w)) atTop atTop :=
        Real.tendsto_exp_atTop.comp hkw_top
      have hexp_neg : Tendsto (fun w : ℝ => Real.exp (-(k₀ * w))) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hkw_top)
      have hdiff : Tendsto (fun w : ℝ => Real.exp (k₀ * w) - Real.exp (-(k₀ * w))) atTop atTop :=
        hexp_top.atTop_add (hexp_neg.neg)
      have hhalf : Tendsto (fun w : ℝ => (Real.exp (k₀ * w) - Real.exp (-(k₀ * w))) / 2) atTop atTop := by
        simpa [div_eq_mul_inv] using Tendsto.atTop_mul_const (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹) hdiff
      exact hhalf.congr (fun w => (Real.sinh_eq (k₀ * w)).symm)
    have hinv : Tendsto (fun w : ℝ => k₀ * (Real.sinh (k₀ * w))⁻¹) atTop (nhds 0) := by
      simpa [mul_zero] using (tendsto_const_nhds (x := k₀)).mul (tendsto_inv_atTop_zero.comp hsh_top)
    exact hinv.congr (fun w => by simp [hypY, div_eq_mul_inv])

/-! ### 2. Small-Weighted Lyapunov Tail Contraction and `x`-Drift Lock -/

private lemma lyapunov_tail_contraction (k₀ ϑ₁ C C₁' ζ₀ : ℝ)
    (hk₀ : 0 < k₀) (hϑ₁_nn : 0 ≤ ϑ₁) (hϑ₁_lt : ϑ₁ < 1)
    (hC : 0 < C) (hC₁' : 0 < C₁') (hζ₀_pos : 0 < ζ₀) (hζ₀_lt : ζ₀ < 1 / 16) :
    let lam₀ : ℝ := min 1 (k₀ / (80 * C₁'))
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ (δ : ℝ) (j_star j_end : ℕ) (x y q : ℕ → ℝ),
        0 < δ → δ ≤ δ₀ → j_star ≤ j_end →
        |x j_star - k₀ * δ| ≤ (ζ₀ / 2) * k₀ * δ →
        |y j_star| ≤ γ₀ * ζ₀ * k₀ * δ →
        0 ≤ q j_star → q j_star ≤ δ ^ (3 / 2 : ℝ) / 2 →
        (∀ j, j_star ≤ j → j < j_end →
          (7 / 8 : ℝ) * k₀ * δ ≤ x j → x j ≤ 2 * k₀ * δ →
          |y j| ≤ (1 / 20 : ℝ) * k₀ * δ → 0 ≤ q j → q j ≤ δ ^ (3 / 2 : ℝ) →
          |x (j + 1) - x j| ≤ C * (y j ^ 2 + δ * q j + q j ^ 2) ∧
          |y (j + 1)| ≤ (1 - (9 / 10 : ℝ) * x j) * |y j| + C * δ * q j ∧
          0 ≤ q (j + 1) ∧
          q (j + 1) ≤ ϑ₁ * q j + C₁' * (δ + |y j|) * |y j|) →
        ∀ j, j_star ≤ j → j ≤ j_end →
          let M : ℕ → ℝ := fun i => |y i| + lam₀ * q i
          |x j - k₀ * δ| ≤ ζ₀ * k₀ * δ ∧
          0 ≤ q j ∧ q j ≤ δ ^ (3 / 2 : ℝ) ∧
          M j ≤ (1 - (3 / 4 : ℝ) * k₀ * δ) ^ (j - j_star) * M j_star ∧
          ((13 : ℝ) * Real.log (δ⁻¹) ≤ (3 / 4 : ℝ) * k₀ * δ * ((j - j_star : ℕ) : ℝ) →
            |y j| + q j ≤ δ ^ 12) := by
  intro lam₀
  have hlam₀_pos : 0 < lam₀ := lt_min zero_lt_one (by positivity)
  have hlam₀_le1 : lam₀ ≤ 1 := min_le_left _ _
  have hlam₀_le : lam₀ ≤ k₀ / (80 * C₁') := min_le_right _ _
  -- Drift constant `D_x := (4 C / (3 k₀)) * (2 / lam₀² + 1 / lam₀) > 0`.
  let D_x : ℝ := (4 * C / (3 * k₀)) * (2 / lam₀ ^ 2 + 1 / lam₀)
  have hDx_pos : 0 < D_x := by positivity
  -- Pick `γ₀ > 0` small enough for both `|y| ≤ min(1, k₀/20) δ` and `x`-drift ≤ `(ζ₀/2) k₀ δ`.
  let γ₀ : ℝ := min (1 / (4 * ζ₀ * k₀)) (min (1 / (40 * ζ₀)) (1 / (4 * D_x)))
  have hγ₀_pos : 0 < γ₀ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  -- Pick `δ₀ > 0` small enough for all 5 finite thresholds simultaneously.
  let δ_a : ℝ := min 1 (2 / (3 * k₀))
  let δ_b : ℝ := (1 - ϑ₁) / (C / lam₀ + (3 / 4) * k₀)
  let δ_c : ℝ := ((1 - ϑ₁) / (2 * C₁')) ^ 2
  let δ_d : ℝ := (2 * γ₀ * ζ₀ * k₀) ^ 2
  let δ_e : ℝ := Real.sqrt lam₀
  let δ₀ : ℝ := min δ_a (min δ_b (min δ_c (min δ_d (min δ_e (1 / 2)))))
  have hδ₀_pos : 0 < δ₀ := by
    have ha : 0 < δ_a := lt_min zero_lt_one (by positivity)
    have hb : 0 < δ_b := div_pos (by linarith) (by positivity)
    have hc : 0 < δ_c := sq_pos_of_pos (div_pos (by linarith) (by positivity))
    have hd : 0 < δ_d := sq_pos_of_pos (by positivity)
    have he : 0 < δ_e := Real.sqrt_pos.mpr hlam₀_pos
    exact lt_min ha (lt_min hb (lt_min hc (lt_min hd (lt_min he (by norm_num)))))
  refine ⟨γ₀, hγ₀_pos, δ₀, hδ₀_pos, fun δ j_star j_end x y q hδ hδ_le hjj hx0 hy0 hq0_nn hq0_le hstep => ?_⟩
  let M : ℕ → ℝ := fun i => |y i| + lam₀ * q i
  have hδ_le_a : δ ≤ δ_a := le_trans hδ_le (min_le_left _ _)
  have hδ_le_b : δ ≤ δ_b := le_trans hδ_le (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_le_c : δ ≤ δ_c := le_trans hδ_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hδ_le_d : δ ≤ δ_d := le_trans hδ_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))))
  have hδ_le_e : δ ≤ δ_e := le_trans hδ_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))))
  have hδ_le_half : δ ≤ 1 / 2 := le_trans hδ_le (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))))
  have hδ_le1 : δ ≤ 1 := le_trans hδ_le_a (min_le_left _ _)
  have hr_nn : 0 ≤ 1 - (3 / 4 : ℝ) * k₀ * δ := by
    have h1 : δ ≤ 2 / (3 * k₀) := le_trans hδ_le_a (min_le_right _ _)
    have h2 : (3 / 4 : ℝ) * k₀ * δ ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (3 / 4 : ℝ) * k₀ by positivity)
      have hcancel : (3 / 4 : ℝ) * k₀ * (2 / (3 * k₀)) = 1 / 2 := by field_simp [hk₀.ne']; ring
      linarith
    linarith
  have hr_lt1 : 1 - (3 / 4 : ℝ) * k₀ * δ < 1 := by linarith [mul_pos hk₀ hδ]
  have hpow32 : δ ^ (3 / 2 : ℝ) = δ * Real.sqrt δ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hδ.le (by norm_num)]
    norm_num
  -- Bound `M j_star` cleanly by `2 * γ₀ * ζ₀ * k₀ * δ` and also by `min (1/2, k₀/20) * δ`.
  have hsqrt_d : Real.sqrt δ ≤ 2 * γ₀ * ζ₀ * k₀ := by
    have hsq := Real.sqrt_le_sqrt hδ_le_d
    rwa [Real.sqrt_sq (by positivity)] at hsq
  have hM0_le_2 : M j_star ≤ 2 * γ₀ * ζ₀ * k₀ * δ := by
    have hq_term : lam₀ * q j_star ≤ γ₀ * ζ₀ * k₀ * δ := by
      calc
        lam₀ * q j_star ≤ 1 * (δ ^ (3 / 2 : ℝ) / 2) :=
          mul_le_mul hlam₀_le1 hq0_le hq0_nn zero_le_one
        _ = (Real.sqrt δ / 2) * δ := by rw [hpow32]; ring
        _ ≤ (γ₀ * ζ₀ * k₀) * δ :=
          mul_le_mul_of_nonneg_right (by linarith [hsqrt_d]) hδ.le
    simp only [M]
    linarith
  have hM0_le_δ : M j_star ≤ δ := by
    have hγ1 : γ₀ ≤ 1 / (4 * ζ₀ * k₀) := min_le_left _ _
    have hcoeff : 2 * γ₀ * ζ₀ * k₀ ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_left hγ1 (show 0 ≤ 2 * ζ₀ * k₀ by positivity)
      have hc : 2 * ζ₀ * k₀ * (1 / (4 * ζ₀ * k₀)) = 1 / 2 := by
        field_simp [hζ₀_pos.ne', hk₀.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff hδ.le
    linarith [hM0_le_2]
  have hM0_le_k0 : M j_star ≤ (1 / 20 : ℝ) * k₀ * δ := by
    have hγ2 : γ₀ ≤ 1 / (40 * ζ₀) := le_trans (min_le_right _ _) (min_le_left _ _)
    have hcoeff : 2 * γ₀ * ζ₀ ≤ 1 / 20 := by
      have := mul_le_mul_of_nonneg_left hγ2 (show 0 ≤ 2 * ζ₀ by positivity)
      have hc : 2 * ζ₀ * (1 / (40 * ζ₀)) = 1 / 20 := by field_simp [hζ₀_pos.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hk₀.le hδ.le)
    linarith [hM0_le_2]
  have hM0_nn : 0 ≤ M j_star := add_nonneg (abs_nonneg _) (mul_nonneg hlam₀_pos.le hq0_nn)
  -- Strong inductive proof over `d := j - j_star` (`j = j_star + d ≤ j_end`).
  have hind : ∀ d : ℕ, j_star + d ≤ j_end →
      |x (j_star + d) - k₀ * δ| ≤ ζ₀ * k₀ * δ ∧
      0 ≤ q (j_star + d) ∧ q (j_star + d) ≤ δ ^ (3 / 2 : ℝ) ∧
      M (j_star + d) ≤ (1 - (3 / 4 : ℝ) * k₀ * δ) ^ d * M j_star ∧
      |x (j_star + d) - x j_star| ≤
        C * ((2 / lam₀ ^ 2) * ∑ i ∈ Finset.range d, M (j_star + i) ^ 2 +
          (δ / lam₀) * ∑ i ∈ Finset.range d, M (j_star + i)) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d_cur ih =>
      cases d_cur with
      | zero =>
        intro _
        refine ⟨?_, by simpa using hq0_nn, ?_, by simp, by simp⟩
        · simp only [Nat.add_zero]
          have hnn : 0 ≤ ζ₀ * k₀ * δ := by positivity
          linarith [hx0]
        · simp only [Nat.add_zero]
          have hnn : 0 ≤ δ ^ (3 / 2 : ℝ) := Real.rpow_nonneg hδ.le _
          linarith [hq0_le]
      | succ d =>
        intro hd
        have hprev := ih d (Nat.lt_succ_self d) (by omega)
        set j : ℕ := j_star + d
        have hj_ge : j_star ≤ j := by omega
        have hj_lt : j < j_end := by omega
        have hxj_lo : (7 / 8 : ℝ) * k₀ * δ ≤ x j := by
          have h1 := (abs_le.mp hprev.1).1
          have h2 : ζ₀ * (k₀ * δ) ≤ (1 / 16 : ℝ) * (k₀ * δ) :=
            mul_le_mul_of_nonneg_right hζ₀_lt.le (mul_nonneg hk₀.le hδ.le)
          linarith
        have hxj_hi : x j ≤ 2 * k₀ * δ := by
          have h1 := (abs_le.mp hprev.1).2
          have h2 : ζ₀ * (k₀ * δ) ≤ (1 / 16 : ℝ) * (k₀ * δ) :=
            mul_le_mul_of_nonneg_right hζ₀_lt.le (mul_nonneg hk₀.le hδ.le)
          linarith
        have hMj_le_M0 : M j ≤ M j_star := by
          have hpow_le : (1 - (3 / 4 : ℝ) * k₀ * δ) ^ d ≤ 1 := pow_le_one₀ hr_nn hr_lt1.le
          exact hprev.2.2.2.1.trans (by
            simpa using mul_le_mul_of_nonneg_right hpow_le hM0_nn)
        have hyj_le_k0 : |y j| ≤ (1 / 20 : ℝ) * k₀ * δ := by
          have : |y j| ≤ M j := le_add_of_nonneg_right (mul_nonneg hlam₀_pos.le hprev.2.1)
          exact this.trans (hMj_le_M0.trans hM0_le_k0)
        have hyj_le_δ : |y j| ≤ δ := by
          have : |y j| ≤ M j := le_add_of_nonneg_right (mul_nonneg hlam₀_pos.le hprev.2.1)
          exact this.trans (hMj_le_M0.trans hM0_le_δ)
        have hst := hstep j hj_ge hj_lt hxj_lo hxj_hi hyj_le_k0 hprev.2.1 hprev.2.2.1
        have hq_next_nn : 0 ≤ q (j + 1) := hst.2.2.1
        -- `q (j + 1) ≤ δ^(3/2)`
        have hq_next_le : q (j + 1) ≤ δ ^ (3 / 2 : ℝ) := by
          have hsqrt_c : Real.sqrt δ ≤ (1 - ϑ₁) / (2 * C₁') := by
            have hsq := Real.sqrt_le_sqrt hδ_le_c
            rwa [Real.sqrt_sq (div_nonneg (by linarith) (by positivity))] at hsq
          have h2C : 2 * C₁' * Real.sqrt δ ≤ 1 - ϑ₁ := by
            have := mul_le_mul_of_nonneg_left hsqrt_c (show 0 ≤ 2 * C₁' by positivity)
            rwa [mul_div_cancel₀ _ (by positivity)] at this
          calc
            q (j + 1) ≤ ϑ₁ * q j + C₁' * (δ + |y j|) * |y j| := hst.2.2.2
            _ ≤ ϑ₁ * δ ^ (3 / 2 : ℝ) + C₁' * (δ + δ) * δ := by
                  have h1 : ϑ₁ * q j ≤ ϑ₁ * δ ^ (3 / 2 : ℝ) :=
                    mul_le_mul_of_nonneg_left hprev.2.2.1 hϑ₁_nn
                  have h2 : C₁' * (δ + |y j|) * |y j| ≤ C₁' * (δ + δ) * δ := by
                    have hsum : δ + |y j| ≤ δ + δ := by linarith
                    have hmul1 : (δ + |y j|) * |y j| ≤ (δ + δ) * δ :=
                      mul_le_mul hsum hyj_le_δ (abs_nonneg _) (by positivity)
                    simpa [mul_assoc] using mul_le_mul_of_nonneg_left hmul1 hC₁'.le
                  linarith
            _ = (ϑ₁ + 2 * C₁' * Real.sqrt δ) * δ ^ (3 / 2 : ℝ) := by
                  rw [hpow32]; ring_nf; rw [Real.sq_sqrt hδ.le]; ring
            _ ≤ 1 * δ ^ (3 / 2 : ℝ) :=
                  mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hδ.le _)
            _ = δ ^ (3 / 2 : ℝ) := one_mul _
        -- `M (j + 1) ≤ (1 - (3/4) k₀ δ) * M j`
        have hM_step : M (j + 1) ≤ (1 - (3 / 4 : ℝ) * k₀ * δ) * M j := by
          have hcoeff_y : 1 - (9 / 10 : ℝ) * x j + lam₀ * C₁' * (δ + |y j|) ≤ 1 - (3 / 4 : ℝ) * k₀ * δ := by
            have hlc : lam₀ * C₁' ≤ k₀ / 80 := by
              have := mul_le_mul_of_nonneg_right hlam₀_le hC₁'.le
              have hc : k₀ / (80 * C₁') * C₁' = k₀ / 80 := by field_simp [hC₁'.ne']
              linarith
            have hterm : lam₀ * C₁' * (δ + |y j|) ≤ (k₀ / 80) * (2 * δ) :=
              mul_le_mul hlc (by linarith) (by positivity) (by positivity)
            linarith
          have hcoeff_q : ϑ₁ + C * δ / lam₀ ≤ 1 - (3 / 4 : ℝ) * k₀ * δ := by
            have := mul_le_mul_of_nonneg_right hδ_le_b (show 0 ≤ C / lam₀ + (3 / 4) * k₀ by positivity)
            have hc : δ_b * (C / lam₀ + (3 / 4) * k₀) = 1 - ϑ₁ := by
              simp only [δ_b]; exact div_mul_cancel₀ _ (by positivity)
            rw [hc] at this
            have hrew : δ * (C / lam₀ + (3 / 4) * k₀) = C * δ / lam₀ + (3 / 4) * k₀ * δ := by ring
            linarith
          have h1 : |y (j + 1)| + lam₀ * q (j + 1) ≤
              (1 - (9 / 10 : ℝ) * x j + lam₀ * C₁' * (δ + |y j|)) * |y j| +
              (ϑ₁ + C * δ / lam₀) * (lam₀ * q j) := by
            have hq_mul := mul_le_mul_of_nonneg_left hst.2.2.2 hlam₀_pos.le
            have hq_eq : (ϑ₁ + C * δ / lam₀) * (lam₀ * q j) = C * δ * q j + lam₀ * (ϑ₁ * q j) := by
              field_simp [hlam₀_pos.ne']; ring
            linarith [hst.2.1]
          have h2 : (1 - (9 / 10 : ℝ) * x j + lam₀ * C₁' * (δ + |y j|)) * |y j| ≤
              (1 - (3 / 4 : ℝ) * k₀ * δ) * |y j| :=
            mul_le_mul_of_nonneg_right hcoeff_y (abs_nonneg _)
          have h3 : (ϑ₁ + C * δ / lam₀) * (lam₀ * q j) ≤
              (1 - (3 / 4 : ℝ) * k₀ * δ) * (lam₀ * q j) :=
            mul_le_mul_of_nonneg_right hcoeff_q (mul_nonneg hlam₀_pos.le hprev.2.1)
          simp only [M]
          linarith
        have hM_next : M (j_star + (d + 1)) ≤ (1 - (3 / 4 : ℝ) * k₀ * δ) ^ (d + 1) * M j_star := by
          have heq : j_star + (d + 1) = j + 1 := by omega
          rw [heq, pow_succ']
          calc
            M (j + 1) ≤ (1 - (3 / 4 : ℝ) * k₀ * δ) * M j := hM_step
            _ ≤ (1 - (3 / 4 : ℝ) * k₀ * δ) * ((1 - (3 / 4 : ℝ) * k₀ * δ) ^ d * M j_star) :=
                  mul_le_mul_of_nonneg_left hprev.2.2.2.1 hr_nn
            _ = (1 - (3 / 4 : ℝ) * k₀ * δ) * (1 - (3 / 4 : ℝ) * k₀ * δ) ^ d * M j_star := by ring
        -- Cumulative `x`-drift bound
        have hstep_x : |x (j + 1) - x j| ≤ C * ((2 / lam₀ ^ 2) * M j ^ 2 + (δ / lam₀) * M j) := by
          have hyM : |y j| ≤ M j := le_add_of_nonneg_right (mul_nonneg hlam₀_pos.le hprev.2.1)
          have hqM : q j ≤ M j / lam₀ := by
            rw [le_div_iff₀ hlam₀_pos]
            have : lam₀ * q j ≤ |y j| + lam₀ * q j := le_add_of_nonneg_left (abs_nonneg _)
            linarith
          have hy2 : y j ^ 2 ≤ M j ^ 2 := by
            rw [← sq_abs (y j)]
            exact sq_le_sq' (by linarith [abs_nonneg (y j)]) hyM
          have hMj_nn : 0 ≤ M j := add_nonneg (abs_nonneg _) (mul_nonneg hlam₀_pos.le hprev.2.1)
          have hq2 : q j ^ 2 ≤ M j ^ 2 / lam₀ ^ 2 := by
            rw [← div_pow]
            exact pow_le_pow_left₀ hprev.2.1 hqM 2
          have hlam_inv : 1 ≤ 1 / lam₀ ^ 2 := by
            rw [le_div_iff₀ (sq_pos_of_pos hlam₀_pos)]
            have : lam₀ ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ hlam₀_pos.le hlam₀_le1 2
            linarith
          have hsum_ineq : y j ^ 2 + δ * q j + q j ^ 2 ≤ (2 / lam₀ ^ 2) * M j ^ 2 + (δ / lam₀) * M j := by
            have h1 : y j ^ 2 + q j ^ 2 ≤ (2 / lam₀ ^ 2) * M j ^ 2 := by
              have hMj2 : 0 ≤ M j ^ 2 := sq_nonneg _
              have h2lam : 2 / lam₀ ^ 2 = 1 / lam₀ ^ 2 + 1 / lam₀ ^ 2 := by ring
              have hmul : (1 + 1 / lam₀ ^ 2) * M j ^ 2 ≤ (2 / lam₀ ^ 2) * M j ^ 2 :=
                mul_le_mul_of_nonneg_right (by linarith [hlam_inv, h2lam]) hMj2
              have : M j ^ 2 + M j ^ 2 / lam₀ ^ 2 = (1 + 1 / lam₀ ^ 2) * M j ^ 2 := by ring
              linarith
            have h2 : δ * q j ≤ (δ / lam₀) * M j := by
              have hmul := mul_le_mul_of_nonneg_left hqM hδ.le
              have heq : δ * (M j / lam₀) = (δ / lam₀) * M j := by ring
              linarith
            linarith
          exact hst.1.trans (mul_le_mul_of_nonneg_left hsum_ineq hC.le)
        have hdrift_next :
            |x (j_star + (d + 1)) - x j_star| ≤
              C * ((2 / lam₀ ^ 2) * ∑ i ∈ Finset.range (d + 1), M (j_star + i) ^ 2 +
                (δ / lam₀) * ∑ i ∈ Finset.range (d + 1), M (j_star + i)) := by
          have heq : j_star + (d + 1) = j + 1 := by omega
          rw [heq, Finset.sum_range_succ, Finset.sum_range_succ]
          have htri : |x (j + 1) - x j_star| ≤ |x (j + 1) - x j| + |x j - x j_star| := by
            have : x (j + 1) - x j_star = (x (j + 1) - x j) + (x j - x j_star) := by ring
            rw [this]
            exact abs_add_le _ _
          linarith [hprev.2.2.2.2]
        -- Geometric sum bound gives `|x (j + 1) - x j_star| ≤ (ζ₀ / 2) * k₀ * δ`.
        have hM_bound_all : ∀ i ∈ Finset.range (d + 1),
            M (j_star + i) ≤ (1 - (3 / 4 : ℝ) * k₀ * δ) ^ i * M j_star := by
          intro i hi
          rw [Finset.mem_range] at hi
          exact (ih i hi (by omega)).2.2.2.1
        have hgeom1 : ∑ i ∈ Finset.range (d + 1), M (j_star + i) ≤
            (4 / (3 * k₀ * δ)) * M j_star := by
          set r : ℝ := 1 - (3 / 4 : ℝ) * k₀ * δ
          have h1mr : 1 - r = (3 / 4 : ℝ) * k₀ * δ := by simp [r]
          have hsum_r : ∑ i ∈ Finset.range (d + 1), r ^ i ≤ (1 - r)⁻¹ := by
            rw [geom_sum_eq (ne_of_lt hr_lt1)]
            have hr_pow : 0 ≤ r ^ (d + 1) := pow_nonneg hr_nn _
            have h1mr_pos : 0 < 1 - r := by linarith
            rw [show (r ^ (d + 1) - 1) / (r - 1) = (1 - r ^ (d + 1)) / (1 - r) by
              field_simp [h1mr_pos.ne', (sub_ne_zero.mpr hr_lt1.ne)]; ring]
            rw [div_le_iff₀ h1mr_pos, inv_mul_cancel₀ h1mr_pos.ne']
            linarith
          calc
            ∑ i ∈ Finset.range (d + 1), M (j_star + i)
                ≤ ∑ i ∈ Finset.range (d + 1), r ^ i * M j_star :=
                  Finset.sum_le_sum (fun i hi => hM_bound_all i hi)
            _ = (∑ i ∈ Finset.range (d + 1), r ^ i) * M j_star := (Finset.sum_mul _ _ _).symm
            _ ≤ (1 - r)⁻¹ * M j_star := mul_le_mul_of_nonneg_right hsum_r hM0_nn
            _ = (4 / (3 * k₀ * δ)) * M j_star := by rw [h1mr]; field_simp [hk₀.ne', hδ.ne']
        have hgeom2 : ∑ i ∈ Finset.range (d + 1), M (j_star + i) ^ 2 ≤
            (4 / (3 * k₀ * δ)) * M j_star ^ 2 := by
          have hterm : ∀ i ∈ Finset.range (d + 1), M (j_star + i) ^ 2 ≤ M (j_star + i) * M j_star := by
            intro i hi
            rw [Finset.mem_range] at hi
            have hMi_nn : 0 ≤ M (j_star + i) := by
              have hqi : 0 ≤ q (j_star + i) := (ih i hi (by omega)).2.1
              exact add_nonneg (abs_nonneg _) (mul_nonneg hlam₀_pos.le hqi)
            have hMi_le : M (j_star + i) ≤ M j_star := by
              have h1 := hM_bound_all i (Finset.mem_range.mpr hi)
              have hpow : (1 - (3 / 4 : ℝ) * k₀ * δ) ^ i ≤ 1 := pow_le_one₀ hr_nn hr_lt1.le
              exact h1.trans (by simpa using mul_le_mul_of_nonneg_right hpow hM0_nn)
            rw [sq]
            exact mul_le_mul_of_nonneg_left hMi_le hMi_nn
          calc
            ∑ i ∈ Finset.range (d + 1), M (j_star + i) ^ 2
                ≤ ∑ i ∈ Finset.range (d + 1), M (j_star + i) * M j_star := Finset.sum_le_sum hterm
            _ = (∑ i ∈ Finset.range (d + 1), M (j_star + i)) * M j_star := (Finset.sum_mul _ _ _).symm
            _ ≤ ((4 / (3 * k₀ * δ)) * M j_star) * M j_star := mul_le_mul_of_nonneg_right hgeom1 hM0_nn
            _ = (4 / (3 * k₀ * δ)) * M j_star ^ 2 := by ring
        have hdrift_half : |x (j_star + (d + 1)) - x j_star| ≤ (ζ₀ / 2) * k₀ * δ := by
          have hM_sq_div : M j_star ^ 2 / δ ≤ M j_star := by
            rw [div_le_iff₀ hδ, sq]
            exact mul_le_mul_of_nonneg_left hM0_le_δ hM0_nn
          have hcomb :
              C * ((2 / lam₀ ^ 2) * ((4 / (3 * k₀ * δ)) * M j_star ^ 2) +
                (δ / lam₀) * ((4 / (3 * k₀ * δ)) * M j_star)) ≤ D_x * M j_star := by
            have h1 : C * ((2 / lam₀ ^ 2) * ((4 / (3 * k₀ * δ)) * M j_star ^ 2) +
                (δ / lam₀) * ((4 / (3 * k₀ * δ)) * M j_star)) =
                (4 * C / (3 * k₀)) * ((2 / lam₀ ^ 2) * (M j_star ^ 2 / δ) + (1 / lam₀) * M j_star) := by
              field_simp [hk₀.ne', hδ.ne', hlam₀_pos.ne']
            rw [h1]
            have h2 : (2 / lam₀ ^ 2) * (M j_star ^ 2 / δ) + (1 / lam₀) * M j_star ≤
                (2 / lam₀ ^ 2 + 1 / lam₀) * M j_star := by
              have hmul := mul_le_mul_of_nonneg_left hM_sq_div (show 0 ≤ 2 / lam₀ ^ 2 by positivity)
              linarith
            have hDx_eq : D_x * M j_star =
                (4 * C / (3 * k₀)) * ((2 / lam₀ ^ 2 + 1 / lam₀) * M j_star) := by
              simp only [D_x]; ring
            rw [hDx_eq]
            exact mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * C / (3 * k₀) by positivity)
          have hγ3 : γ₀ ≤ 1 / (4 * D_x) := le_trans (min_le_right _ _) (min_le_right _ _)
          have hDx_M0 : D_x * M j_star ≤ (ζ₀ / 2) * k₀ * δ := by
            calc
              D_x * M j_star ≤ D_x * (2 * γ₀ * ζ₀ * k₀ * δ) :=
                mul_le_mul_of_nonneg_left hM0_le_2 hDx_pos.le
              _ ≤ D_x * (2 * (1 / (4 * D_x)) * ζ₀ * k₀ * δ) := by
                have hmul1 : γ₀ * (2 * ζ₀ * k₀ * δ) ≤ (1 / (4 * D_x)) * (2 * ζ₀ * k₀ * δ) :=
                  mul_le_mul_of_nonneg_right hγ3 (by positivity)
                have hmul2 := mul_le_mul_of_nonneg_left hmul1 hDx_pos.le
                linarith
              _ = (ζ₀ / 2) * k₀ * δ := by field_simp [hDx_pos.ne']; ring
          calc
            |x (j_star + (d + 1)) - x j_star|
                ≤ C * ((2 / lam₀ ^ 2) * ∑ i ∈ Finset.range (d + 1), M (j_star + i) ^ 2 +
                    (δ / lam₀) * ∑ i ∈ Finset.range (d + 1), M (j_star + i)) := hdrift_next
            _ ≤ C * ((2 / lam₀ ^ 2) * ((4 / (3 * k₀ * δ)) * M j_star ^ 2) +
                    (δ / lam₀) * ((4 / (3 * k₀ * δ)) * M j_star)) := by
                  have h1 := mul_le_mul_of_nonneg_left hgeom2 (show 0 ≤ 2 / lam₀ ^ 2 by positivity)
                  have h2 := mul_le_mul_of_nonneg_left hgeom1 (show 0 ≤ δ / lam₀ by positivity)
                  exact mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC.le
            _ ≤ D_x * M j_star := hcomb
            _ ≤ (ζ₀ / 2) * k₀ * δ := hDx_M0
        have hx_next : |x (j_star + (d + 1)) - k₀ * δ| ≤ ζ₀ * k₀ * δ := by
          have htri : |x (j_star + (d + 1)) - k₀ * δ| ≤
              |x (j_star + (d + 1)) - x j_star| + |x j_star - k₀ * δ| := by
            have : x (j_star + (d + 1)) - k₀ * δ = (x (j_star + (d + 1)) - x j_star) + (x j_star - k₀ * δ) := by
              ring
            rw [this]
            exact abs_add_le _ _
          linarith
        exact ⟨hx_next, by simpa [j, Nat.add_assoc] using hq_next_nn,
          by simpa [j, Nat.add_assoc] using hq_next_le, hM_next, hdrift_next⟩
  -- Deduce the final theorem for every `j ∈ [j_star, j_end]`.
  intro j hj_lo hj_hi
  have hd : j_star + (j - j_star) = j := Nat.add_sub_of_le hj_lo
  have hres := hind (j - j_star) (by omega)
  rw [hd] at hres
  refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, fun hlog => ?_⟩
  have hexp_step : 1 - (3 / 4 : ℝ) * k₀ * δ ≤ Real.exp (-((3 / 4 : ℝ) * k₀ * δ)) := by
    linarith [Real.add_one_le_exp (-((3 / 4 : ℝ) * k₀ * δ))]
  have hpow_exp : (1 - (3 / 4 : ℝ) * k₀ * δ) ^ (j - j_star) ≤ δ ^ 13 := by
    calc
      (1 - (3 / 4 : ℝ) * k₀ * δ) ^ (j - j_star)
          ≤ Real.exp (-((3 / 4 : ℝ) * k₀ * δ)) ^ (j - j_star) :=
            pow_le_pow_left₀ hr_nn hexp_step _
      _ = Real.exp (-((3 / 4 : ℝ) * k₀ * δ * ((j - j_star : ℕ) : ℝ))) := by
            rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-((13 : ℝ) * Real.log (δ⁻¹))) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (13 * Real.log δ) := by rw [Real.log_inv]; congr 1; ring
      _ = δ ^ 13 := by
            rw [show (13 : ℝ) * Real.log δ = ((13 : ℕ) : ℝ) * Real.log δ by norm_num,
              Real.exp_nat_mul, Real.exp_log hδ]
  have hM_le_δ14 : M j ≤ δ ^ 14 := by
    calc
      M j ≤ (1 - (3 / 4 : ℝ) * k₀ * δ) ^ (j - j_star) * M j_star := hres.2.2.2.1
      _ ≤ δ ^ 13 * δ := mul_le_mul hpow_exp hM0_le_δ hM0_nn (pow_nonneg hδ.le 13)
      _ = δ ^ 14 := by ring
  have hδsq_le : δ ^ 2 ≤ lam₀ := by
    calc
      δ ^ 2 ≤ δ_e ^ 2 := pow_le_pow_left₀ hδ.le hδ_le_e 2
      _ = lam₀ := Real.sq_sqrt hlam₀_pos.le
  have hyq_le : |y j| + q j ≤ M j / lam₀ := by
    rw [le_div_iff₀ hlam₀_pos]
    simp only [M]
    have : lam₀ * |y j| ≤ 1 * |y j| := mul_le_mul_of_nonneg_right hlam₀_le1 (abs_nonneg _)
    linarith
  calc
    |y j| + q j ≤ M j / lam₀ := hyq_le
    _ ≤ δ ^ 14 / lam₀ := div_le_div_of_nonneg_right hM_le_δ14 hlam₀_pos.le
    _ ≤ δ ^ 14 / δ ^ 2 := div_le_div_of_nonneg_left (pow_nonneg hδ.le 14) (sq_pos_of_pos hδ) hδsq_le
    _ = δ ^ 12 := by
          rw [show (14 : ℕ) = 12 + 2 from rfl, pow_add, mul_div_cancel_right₀ _ (pow_ne_zero 2 hδ.ne')]

/-! ### 3. Target 2 Headline Assembly -/

/-- **Target 2 (Section 3 Proposition 3.2(2)--(3), Eqs. 3.5--3.9 — Unconditional):**
Assembles the exact hyperbolic RG ODE, invariant, small-`w` and large-`w` asymptotics, and the
small-weighted Lyapunov tail contraction with `x`-drift lock. -/
public theorem target2_hyperbolic_ode_and_lyapunov_tail :
    (∀ k₀ : ℝ, 0 < k₀ →
      (∀ w : ℝ, 0 < w →
        HasDerivAt (hypX k₀) (-(hypY k₀ w) ^ 2) w ∧
        HasDerivAt (hypY k₀) (-(hypX k₀ w) * hypY k₀ w) w ∧
        (hypX k₀ w) ^ 2 - (hypY k₀ w) ^ 2 = k₀ ^ 2) ∧
      Filter.Tendsto (fun w : ℝ => (hypX k₀ w - w⁻¹) / w) (nhdsWithin 0 (Set.Ioi 0)) (nhds (k₀ ^ 2 / 3)) ∧
      Filter.Tendsto (fun w : ℝ => (hypY k₀ w - w⁻¹) / w) (nhdsWithin 0 (Set.Ioi 0)) (nhds (-(k₀ ^ 2 / 6))) ∧
      Filter.Tendsto (hypX k₀) Filter.atTop (nhds k₀) ∧
      Filter.Tendsto (hypY k₀) Filter.atTop (nhds 0)) ∧
    (∀ (k₀ ϑ₁ C C₁' ζ₀ : ℝ),
      0 < k₀ → 0 ≤ ϑ₁ → ϑ₁ < 1 → 0 < C → 0 < C₁' → 0 < ζ₀ → ζ₀ < 1 / 16 →
      let lam₀ : ℝ := min 1 (k₀ / (80 * C₁'))
      ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∀ (δ : ℝ) (j_star j_end : ℕ) (x y q : ℕ → ℝ),
          0 < δ → δ ≤ δ₀ → j_star ≤ j_end →
          |x j_star - k₀ * δ| ≤ (ζ₀ / 2) * k₀ * δ →
          |y j_star| ≤ γ₀ * ζ₀ * k₀ * δ →
          0 ≤ q j_star → q j_star ≤ δ ^ (3 / 2 : ℝ) / 2 →
          (∀ j, j_star ≤ j → j < j_end →
            (7 / 8 : ℝ) * k₀ * δ ≤ x j → x j ≤ 2 * k₀ * δ →
            |y j| ≤ (1 / 20 : ℝ) * k₀ * δ → 0 ≤ q j → q j ≤ δ ^ (3 / 2 : ℝ) →
            |x (j + 1) - x j| ≤ C * (y j ^ 2 + δ * q j + q j ^ 2) ∧
            |y (j + 1)| ≤ (1 - (9 / 10 : ℝ) * x j) * |y j| + C * δ * q j ∧
            0 ≤ q (j + 1) ∧
            q (j + 1) ≤ ϑ₁ * q j + C₁' * (δ + |y j|) * |y j|) →
          ∀ j, j_star ≤ j → j ≤ j_end →
            let M : ℕ → ℝ := fun i => |y i| + lam₀ * q i
            |x j - k₀ * δ| ≤ ζ₀ * k₀ * δ ∧
            0 ≤ q j ∧ q j ≤ δ ^ (3 / 2 : ℝ) ∧
            M j ≤ (1 - (3 / 4 : ℝ) * k₀ * δ) ^ (j - j_star) * M j_star ∧
            ((13 : ℝ) * Real.log (δ⁻¹) ≤ (3 / 4 : ℝ) * k₀ * δ * ((j - j_star : ℕ) : ℝ) →
              |y j| + q j ≤ δ ^ 12)) := by
  refine ⟨fun k₀ hk₀ => ⟨fun w hw => hyp_ode_and_invariant k₀ w hk₀ hw,
    hyp_small_and_large_limits k₀ hk₀⟩, ?_⟩
  exact lyapunov_tail_contraction

end NelsonKosterlitzXY
