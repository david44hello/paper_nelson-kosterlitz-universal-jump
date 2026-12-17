-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NelsonKosterlitzXY.Core
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Nat.Log
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Order.Compact

/-!
# Target 9: Villain Critical `2 × 2` Matrix Components for `P_DG ∈ (0, ∞)` and Low-Temperature Asymptotics

Unconditional proof of `target9_villain_critical_matrix_and_low_temp_asymptotics` covering
Section 6 Proposition 6.3 (Eq. 6.8, Eq. 6.15), Section 6.3, and Section 7 (Eqs. 7.4--7.6).
-/

@[expose] public section

namespace NelsonKosterlitzXY

open scoped BigOperators Topology
open Filter

/-! ### Part 1: Villain Critical Trajectory `1/j + O(log(2+j) / j²)` (Eq. 7.4) -/

private lemma inv_cube_le_diff_inv_sq {r : ℕ} (hr : 2 ≤ r) :
    (1 : ℝ) / (r : ℝ) ^ 3 ≤ 1 / ((r - 1 : ℕ) : ℝ) ^ 2 - 1 / (r : ℝ) ^ 2 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have hr1_pos : (0 : ℝ) < ((r - 1 : ℕ) : ℝ) := by
    have : 1 ≤ r - 1 := by omega
    positivity
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  rw [hcast] at hr1_pos ⊢
  have hsub_ge1 : (1 : ℝ) ≤ (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hsub : 1 / ((r : ℝ) - 1) ^ 2 - 1 / (r : ℝ) ^ 2 =
      ((r : ℝ) ^ 2 - ((r : ℝ) - 1) ^ 2) / (((r : ℝ) - 1) ^ 2 * (r : ℝ) ^ 2) := by
    field_simp [hr_pos.ne', hr1_pos.ne']
  rw [hsub, div_le_div_iff₀ (by positivity) (by positivity)]
  have hdiff :
      ((r : ℝ) ^ 2 - ((r : ℝ) - 1) ^ 2) * (r : ℝ) ^ 3 - 1 * (((r : ℝ) - 1) ^ 2 * (r : ℝ) ^ 2) =
        (r : ℝ) ^ 2 * ((r : ℝ) ^ 2 + (r : ℝ) - 1) := by ring
  have hr2 : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hpos : 0 ≤ (r : ℝ) ^ 2 * ((r : ℝ) ^ 2 + (r : ℝ) - 1) := by nlinarith
  linarith

private lemma telescope_inv_sq_range (j : ℕ) (hj : 2 ≤ j) (k : ℕ) :
    ∑ r ∈ Finset.range k,
        (1 / ((j + r - 1 : ℕ) : ℝ) ^ 2 - 1 / ((j + r : ℕ) : ℝ) ^ 2) =
      1 / ((j - 1 : ℕ) : ℝ) ^ 2 - 1 / ((j + k - 1 : ℕ) : ℝ) ^ 2 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h2 : j + (m + 1) - 1 = j + m := by omega
    rw [h2]
    ring

private lemma sum_inv_cube_le_four_div_sq {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    ∑ r ∈ Finset.range k, (1 : ℝ) / ((j + r : ℕ) : ℝ) ^ 3 ≤ 4 / (j : ℝ) ^ 2 := by
  by_cases hj2 : 2 ≤ j
  · have htel :
        ∑ r ∈ Finset.range k, (1 : ℝ) / ((j + r : ℕ) : ℝ) ^ 3 ≤
          ∑ r ∈ Finset.range k,
            (1 / ((j + r - 1 : ℕ) : ℝ) ^ 2 - 1 / ((j + r : ℕ) : ℝ) ^ 2) :=
      Finset.sum_le_sum (fun r _ => inv_cube_le_diff_inv_sq (by omega))
    rw [telescope_inv_sq_range j hj2 k] at htel
    have hnonneg : (0 : ℝ) ≤ 1 / ((j + k - 1 : ℕ) : ℝ) ^ 2 := by positivity
    have hjm1 : (j : ℝ) ≤ 2 * ((j - 1 : ℕ) : ℝ) := by
      have : j ≤ 2 * (j - 1) := by omega
      exact_mod_cast this
    have hjm1_pos : (0 : ℝ) < ((j - 1 : ℕ) : ℝ) := by
      have : 1 ≤ j - 1 := by omega
      positivity
    have hbound : 1 / ((j - 1 : ℕ) : ℝ) ^ 2 ≤ 4 / (j : ℝ) ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  · have hj1 : j = 1 := by omega
    subst hj1
    cases k with
    | zero => norm_num
    | succ m =>
      rw [Finset.sum_range_succ']
      have h0 : (1 : ℝ) / ((1 + 0 : ℕ) : ℝ) ^ 3 = 1 := by norm_num
      rw [h0]
      have hshift :
          ∑ x ∈ Finset.range m, (1 : ℝ) / ((1 + (x + 1) : ℕ) : ℝ) ^ 3 =
            ∑ x ∈ Finset.range m, (1 : ℝ) / ((2 + x : ℕ) : ℝ) ^ 3 := by
        refine Finset.sum_congr rfl (fun x _ => ?_)
        congr 2; exact_mod_cast (show 1 + (x + 1) = 2 + x by omega)
      rw [hshift]
      have htel :
          ∑ r ∈ Finset.range m, (1 : ℝ) / ((2 + r : ℕ) : ℝ) ^ 3 ≤
            1 / ((2 - 1 : ℕ) : ℝ) ^ 2 - 1 / ((2 + m - 1 : ℕ) : ℝ) ^ 2 := by
        rw [← telescope_inv_sq_range 2 le_rfl m]
        exact Finset.sum_le_sum (fun r _ => inv_cube_le_diff_inv_sq (by omega))
      have h1_val : (1 : ℝ) / ((2 - 1 : ℕ) : ℝ) ^ 2 = 1 := by norm_num
      have hnonneg : (0 : ℝ) ≤ 1 / ((2 + m - 1 : ℕ) : ℝ) ^ 2 := by positivity
      have hrhs : (4 : ℝ) / ((1 : ℕ) : ℝ) ^ 2 = 4 := by norm_num
      linarith

private lemma telescope_ico_diff (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ r ∈ Finset.Ico a b, (f (r + 1) - f r) = f b - f a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, ih]
    ring

private lemma harmonic_sum_le_two_log {j₀ j : ℕ} (hj₀ : 1 ≤ j₀) (hjj : j₀ ≤ j) :
    ∑ r ∈ Finset.Ico j₀ j, (1 : ℝ) / (r : ℝ) ≤ 2 * Real.log (j : ℝ) := by
  have hstep : ∀ r ∈ Finset.Ico j₀ j,
      (1 : ℝ) / (r : ℝ) ≤ 2 * (Real.log ((r + 1 : ℕ) : ℝ) - Real.log (r : ℝ)) := by
    intro r hr
    have hr1 : 1 ≤ r := le_trans hj₀ (Finset.mem_Ico.mp hr).1
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hr1_pos : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
    have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hr1_pos hr_pos)
    rw [Real.log_div hr1_pos.ne' hr_pos.ne', inv_div] at hlog
    have h1 : 1 - (r : ℝ) / ((r + 1 : ℕ) : ℝ) = 1 / ((r + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [hr1_pos.ne']; ring
    rw [h1] at hlog
    have h2 : (1 : ℝ) / (r : ℝ) ≤ 2 * (1 / ((r + 1 : ℕ) : ℝ)) := by
      have : ((r + 1 : ℕ) : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast (show r + 1 ≤ 2 * r by omega)
      rw [mul_one_div, div_le_div_iff₀ hr_pos hr1_pos]
      linarith
    linarith
  have hsum := Finset.sum_le_sum hstep
  have htel :
      ∑ r ∈ Finset.Ico j₀ j, (2 * (Real.log ((r + 1 : ℕ) : ℝ) - Real.log (r : ℝ))) =
        2 * (Real.log (j : ℝ) - Real.log (j₀ : ℝ)) := by
    rw [← Finset.mul_sum, telescope_ico_diff (fun r => Real.log (r : ℝ)) hjj]
  rw [htel] at hsum
  have hj0_ge1 : (1 : ℝ) ≤ (j₀ : ℝ) := by exact_mod_cast hj₀
  have hlog_nonneg : 0 ≤ Real.log (j₀ : ℝ) := Real.log_nonneg hj0_ge1
  linarith

private lemma villain_critical_trajectory_clause
    (x y : ℕ → ℝ) (C c₁ c₂ : ℝ) (j₀ : ℕ)
    (hC : 0 ≤ C) (hc₁ : 0 < c₁) (hc12 : c₁ ≤ c₂) (hj₀ : 1 ≤ j₀)
    (hd_lim : Tendsto (fun j => x j - y j) atTop (nhds 0))
    (hxy : ∀ j ≥ j₀, 0 < x j ∧ c₁ / (j : ℝ) ≤ y j ∧ y j ≤ c₂ / (j : ℝ))
    (hrec : ∀ j ≥ j₀, |x (j + 1) - (x j - y j ^ 2)| ≤ C / (j : ℝ) ^ 3 ∧
      |y (j + 1) - (y j - x j * y j)| ≤ C / (j : ℝ) ^ 3) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ j ≥ j₀,
      |x j - y j| ≤ C' / (j : ℝ) ^ 2 ∧
      |y j - 1 / (j : ℝ)| ≤ C' * Real.log ((j + 2 : ℕ) : ℝ) / (j : ℝ) ^ 2 := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ hc12
  -- Step 1: |x j - y j| ≤ 8 * C / j^2
  let d : ℕ → ℝ := fun j => x j - y j
  have hd_step : ∀ j ≥ j₀, |d j| ≤ |d (j + 1)| + 2 * C / (j : ℝ) ^ 3 := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
    have hy_pos : 0 < y j := lt_of_lt_of_le (div_pos hc₁ hj_pos) (hxy j hj).2.1
    have hident : (1 + y j) * d j =
        d (j + 1) - (x (j + 1) - (x j - y j ^ 2)) + (y (j + 1) - (y j - x j * y j)) := by
      simp only [d]; ring
    have h1 : |d j| ≤ (1 + y j) * |d j| := by nlinarith [abs_nonneg (d j)]
    have h2 : (1 + y j) * |d j| = |(1 + y j) * d j| := by
      rw [abs_mul, abs_of_pos (show 0 < 1 + y j by linarith)]
    rw [h2, hident] at h1
    have htri :
        |d (j + 1) - (x (j + 1) - (x j - y j ^ 2)) + (y (j + 1) - (y j - x j * y j))| ≤
          |d (j + 1)| + |x (j + 1) - (x j - y j ^ 2)| + |y (j + 1) - (y j - x j * y j)| := by
      calc
        _ ≤ |d (j + 1) - (x (j + 1) - (x j - y j ^ 2))| + |y (j + 1) - (y j - x j * y j)| :=
            abs_add_le _ _
        _ ≤ |d (j + 1)| + |x (j + 1) - (x j - y j ^ 2)| + |y (j + 1) - (y j - x j * y j)| := by
            linarith [abs_sub (d (j + 1)) (x (j + 1) - (x j - y j ^ 2))]
    have hr := hrec j hj
    have h2C : C / (j : ℝ) ^ 3 + C / (j : ℝ) ^ 3 = 2 * C / (j : ℝ) ^ 3 := by ring
    linarith
  have hd_bound : ∀ j ≥ j₀, |d j| ≤ 8 * C / (j : ℝ) ^ 2 := by
    intro j hj
    have hind : ∀ k : ℕ, |d j| ≤ |d (j + k)| +
        ∑ r ∈ Finset.range k, 2 * C / ((j + r : ℕ) : ℝ) ^ 3 := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ]
        have hst := hd_step (j + m) (by omega)
        have hidx : j + m + 1 = j + (m + 1) := by omega
        rw [hidx] at hst
        linarith
    have hle_k : ∀ k : ℕ, |d j| ≤ |d (j + k)| + 8 * C / (j : ℝ) ^ 2 := by
      intro k
      have h1 := hind k
      have hsum : ∑ r ∈ Finset.range k, 2 * C / ((j + r : ℕ) : ℝ) ^ 3 ≤ 8 * C / (j : ℝ) ^ 2 := by
        have hrew : ∑ r ∈ Finset.range k, 2 * C / ((j + r : ℕ) : ℝ) ^ 3 =
            (2 * C) * ∑ r ∈ Finset.range k, (1 : ℝ) / ((j + r : ℕ) : ℝ) ^ 3 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => by ring)
        rw [hrew]
        have h4 := sum_inv_cube_le_four_div_sq (le_trans hj₀ hj) k
        have hmul := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 2 * C by linarith)
        have h8 : 2 * C * (4 / (j : ℝ) ^ 2) = 8 * C / (j : ℝ) ^ 2 := by ring
        linarith
      linarith
    have hlim : Tendsto (fun k : ℕ => |d (j + k)| + 8 * C / (j : ℝ) ^ 2) atTop
        (nhds (0 + 8 * C / (j : ℝ) ^ 2)) := by
      have hshift : Tendsto (fun k : ℕ => |d (j + k)|) atTop (nhds 0) := by
        have h1 : Tendsto (fun n : ℕ => |d n|) atTop (nhds 0) := by
          simpa using hd_lim.abs
        have h2 := h1.comp (tendsto_add_atTop_nat j)
        exact h2.congr (fun k => by simp only [Function.comp_apply, Nat.add_comm])
      exact hshift.add tendsto_const_nhds
    rw [zero_add] at hlim
    exact ge_of_tendsto' hlim hle_k
  -- Step 2: |(y (j + 1))⁻¹ - (y j)⁻¹ - 1| ≤ C₂ / j
  let C₁ : ℝ := C + 8 * C * c₂
  have hC₁ : 0 ≤ C₁ := by positivity
  let C₂ : ℝ := 2 * (C₁ * (1 + c₂) + c₂ ^ 3) / c₁ ^ 2
  have hC₂ : 0 ≤ C₂ := by positivity
  have hinv_step : ∀ j ≥ j₀, |(y (j + 1))⁻¹ - (y j)⁻¹ - 1| ≤ C₂ / (j : ℝ) := by
    intro j hj
    have hj1 : 1 ≤ j := le_trans hj₀ hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj1
    have hyj := hxy j hj
    have hyj1 := hxy (j + 1) (by omega)
    have hyj_pos : 0 < y j := lt_of_lt_of_le (div_pos hc₁ hj_pos) hyj.2.1
    have hyj1_pos : 0 < y (j + 1) := lt_of_lt_of_le (div_pos hc₁ (by positivity)) hyj1.2.1
    let δ : ℝ := y j - y j ^ 2 - y (j + 1)
    have hδ_eq : δ = -(y (j + 1) - (y j - x j * y j)) + d j * y j := by
      simp only [δ, d]; ring
    have hδ_le : |δ| ≤ C₁ / (j : ℝ) ^ 3 := by
      have h1 : |δ| ≤ |y (j + 1) - (y j - x j * y j)| + |d j| * |y j| := by
        rw [hδ_eq]
        calc
          _ ≤ |-(y (j + 1) - (y j - x j * y j))| + |d j * y j| := abs_add_le _ _
          _ = |y (j + 1) - (y j - x j * y j)| + |d j| * |y j| := by rw [abs_neg, abs_mul]
      have hdy : |d j| * |y j| ≤ (8 * C / (j : ℝ) ^ 2) * (c₂ / (j : ℝ)) := by
        rw [abs_of_pos hyj_pos]
        exact mul_le_mul (hd_bound j hj) hyj.2.2 hyj_pos.le (by positivity)
      have hrec_y := (hrec j hj).2
      have hmul_eq : (8 * C / (j : ℝ) ^ 2) * (c₂ / (j : ℝ)) = 8 * C * c₂ / (j : ℝ) ^ 3 := by ring
      have hadd_eq : C / (j : ℝ) ^ 3 + 8 * C * c₂ / (j : ℝ) ^ 3 = C₁ / (j : ℝ) ^ 3 := by
        simp only [C₁]; ring
      linarith
    have hnum_eq : (y (j + 1))⁻¹ - (y j)⁻¹ - 1 = (δ * (1 + y j) + y j ^ 3) / (y j * y (j + 1)) := by
      simp only [δ]
      field_simp [hyj_pos.ne', hyj1_pos.ne']
      ring
    rw [hnum_eq, abs_div, abs_of_pos (mul_pos hyj_pos hyj1_pos)]
    have hyj_le_c2 : y j ≤ c₂ := by
      have : c₂ / (j : ℝ) ≤ c₂ := div_le_self (by linarith) hj_ge1
      linarith [hyj.2.2]
    have hnum_le : |δ * (1 + y j) + y j ^ 3| ≤ (C₁ * (1 + c₂) + c₂ ^ 3) / (j : ℝ) ^ 3 := by
      calc
        |δ * (1 + y j) + y j ^ 3|
            ≤ |δ * (1 + y j)| + |y j ^ 3| := abs_add_le _ _
        _ = |δ| * (1 + y j) + y j ^ 3 := by
              rw [abs_mul, abs_of_pos (by linarith : 0 < 1 + y j), abs_of_pos (pow_pos hyj_pos 3)]
        _ ≤ (C₁ / (j : ℝ) ^ 3) * (1 + c₂) + (c₂ / (j : ℝ)) ^ 3 := by
              have h1 : |δ| * (1 + y j) ≤ (C₁ / (j : ℝ) ^ 3) * (1 + c₂) :=
                mul_le_mul hδ_le (by linarith) (by linarith) (by positivity)
              have h2 : y j ^ 3 ≤ (c₂ / (j : ℝ)) ^ 3 :=
                pow_le_pow_left₀ hyj_pos.le hyj.2.2 3
              linarith
        _ = (C₁ * (1 + c₂) + c₂ ^ 3) / (j : ℝ) ^ 3 := by ring
    have hden_ge : c₁ ^ 2 / (2 * (j : ℝ) ^ 2) ≤ y j * y (j + 1) := by
      have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by
        exact_mod_cast (show j + 1 ≤ 2 * j by omega)
      have h1 : c₁ / (2 * (j : ℝ)) ≤ c₁ / ((j + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left hc₁.le (by positivity) hj1_le
      have h2 : c₁ / (2 * (j : ℝ)) ≤ y (j + 1) := h1.trans hyj1.2.1
      have h3 := mul_le_mul hyj.2.1 h2 (by positivity) hyj_pos.le
      refine (le_of_eq ?_).trans h3
      ring
    calc
      |δ * (1 + y j) + y j ^ 3| / (y j * y (j + 1))
          ≤ ((C₁ * (1 + c₂) + c₂ ^ 3) / (j : ℝ) ^ 3) / (c₁ ^ 2 / (2 * (j : ℝ) ^ 2)) :=
            div_le_div₀ (by positivity) hnum_le (by positivity) hden_ge
      _ = C₂ / (j : ℝ) := by
            simp only [C₂]; field_simp [hc₁.ne', hj_pos.ne']
  -- Step 3: Telescope (y j)⁻¹ - j and convert to |y j - 1/j|
  let C₃ : ℝ := |(y j₀)⁻¹ - (j₀ : ℝ)| + 2 * C₂
  have hC₃ : 0 ≤ C₃ := by positivity
  let C' : ℝ := max (8 * C) (c₂ * C₃)
  have hC' : 0 ≤ C' := le_trans (by positivity) (le_max_left _ _)
  refine ⟨C', hC', fun j hj => ⟨?_, ?_⟩⟩
  · exact (hd_bound j hj).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · have hj1 : 1 ≤ j := le_trans hj₀ hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hyj := hxy j hj
    have hyj_pos : 0 < y j := lt_of_lt_of_le (div_pos hc₁ hj_pos) hyj.2.1
    have htel_diff :
        (y j)⁻¹ - (j : ℝ) - ((y j₀)⁻¹ - (j₀ : ℝ)) =
          ∑ r ∈ Finset.Ico j₀ j, ((y (r + 1))⁻¹ - (y r)⁻¹ - 1) := by
      have h := telescope_ico_diff (fun r => (y r)⁻¹ - (r : ℝ)) hj
      rw [← h]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      push_cast; ring
    have hsum_abs :
        |(y j)⁻¹ - (j : ℝ) - ((y j₀)⁻¹ - (j₀ : ℝ))| ≤ 2 * C₂ * Real.log (j : ℝ) := by
      rw [htel_diff]
      calc
        |∑ r ∈ Finset.Ico j₀ j, ((y (r + 1))⁻¹ - (y r)⁻¹ - 1)|
            ≤ ∑ r ∈ Finset.Ico j₀ j, |(y (r + 1))⁻¹ - (y r)⁻¹ - 1| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.Ico j₀ j, C₂ / (r : ℝ) :=
              Finset.sum_le_sum (fun r hr => hinv_step r (Finset.mem_Ico.mp hr).1)
        _ = C₂ * ∑ r ∈ Finset.Ico j₀ j, (1 : ℝ) / (r : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun r _ => by ring)
        _ ≤ C₂ * (2 * Real.log (j : ℝ)) :=
              mul_le_mul_of_nonneg_left (harmonic_sum_le_two_log hj₀ hj) hC₂
        _ = 2 * C₂ * Real.log (j : ℝ) := by ring
    have hlog_ge1 : (1 : ℝ) ≤ Real.log ((j + 2 : ℕ) : ℝ) := by
      have hexp1 : Real.exp 1 ≤ ((j + 2 : ℕ) : ℝ) := by
        have h3 : (3 : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ j + 2 by omega)
        linarith [Real.exp_one_lt_d9]
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp1
    have hlog_mono : Real.log (j : ℝ) ≤ Real.log ((j + 2 : ℕ) : ℝ) :=
      Real.log_le_log hj_pos (by exact_mod_cast (show j ≤ j + 2 by omega))
    have hinv_diff : |(y j)⁻¹ - (j : ℝ)| ≤ C₃ * Real.log ((j + 2 : ℕ) : ℝ) := by
      have htri : |(y j)⁻¹ - (j : ℝ)| ≤ |(y j)⁻¹ - (j : ℝ) - ((y j₀)⁻¹ - (j₀ : ℝ))| + |(y j₀)⁻¹ - (j₀ : ℝ)| := by
        have := abs_add_le ((y j)⁻¹ - (j : ℝ) - ((y j₀)⁻¹ - (j₀ : ℝ))) ((y j₀)⁻¹ - (j₀ : ℝ))
        simpa using this
      have h1 : |(y j₀)⁻¹ - (j₀ : ℝ)| ≤ |(y j₀)⁻¹ - (j₀ : ℝ)| * Real.log ((j + 2 : ℕ) : ℝ) := by
        nlinarith [abs_nonneg ((y j₀)⁻¹ - (j₀ : ℝ))]
      have h2 : 2 * C₂ * Real.log (j : ℝ) ≤ 2 * C₂ * Real.log ((j + 2 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hlog_mono (by positivity)
      simp only [C₃]
      linarith
    have hy_diff_eq : y j - 1 / (j : ℝ) = -(y j / (j : ℝ)) * ((y j)⁻¹ - (j : ℝ)) := by
      field_simp [hyj_pos.ne', hj_pos.ne']
      ring
    rw [hy_diff_eq, abs_mul, abs_neg, abs_of_pos (div_pos hyj_pos hj_pos)]
    have hy_div_le : y j / (j : ℝ) ≤ c₂ / (j : ℝ) ^ 2 := by
      calc
        y j / (j : ℝ) ≤ (c₂ / (j : ℝ)) / (j : ℝ) := div_le_div_of_nonneg_right hyj.2.2 hj_pos.le
        _ = c₂ / (j : ℝ) ^ 2 := by ring
    calc
      y j / (j : ℝ) * |(y j)⁻¹ - (j : ℝ)|
          ≤ (c₂ / (j : ℝ) ^ 2) * (C₃ * Real.log ((j + 2 : ℕ) : ℝ)) :=
            mul_le_mul hy_div_le hinv_diff (abs_nonneg _) (by positivity)
      _ = (c₂ * C₃) * Real.log ((j + 2 : ℕ) : ℝ) / (j : ℝ) ^ 2 := by ring
      _ ≤ C' * Real.log ((j + 2 : ℕ) : ℝ) / (j : ℝ) ^ 2 := by
            have hlog_pos : 0 ≤ Real.log ((j + 2 : ℕ) : ℝ) := by linarith
            gcongr
            exact le_max_right _ _

/-! ### Part 2: `2 × 2` Matrix Components for `P_DG ∈ (0, ∞)` (Eqs. 7.5--7.6) -/

private lemma crit_matrix_eigen_clause :
    critStepMatrix critUnstableVec = critUnstableVec ∧
    critStepMatrix critStableVec = (-2 * critStableVec.1, -2 * critStableVec.2) ∧
    critProj critUnstableVec = 1 ∧ critProj critStableVec = 0 ∧
    ∀ (v : ℝ × ℝ) (t : ℝ),
      critProj (v.1 + t * (critStepMatrix v).1, v.2 + t * (critStepMatrix v).2) =
        (1 + t) * critProj v := by
  refine ⟨?_, ?_, ?_, ?_, fun v t => ?_⟩
  · ext <;> (simp [critStepMatrix, critUnstableVec]; ring)
  · ext
    · simp [critStepMatrix, critStableVec]
    · simp [critStepMatrix, critStableVec]; norm_num
  · simp [critProj, critUnstableVec]; ring
  · simp [critProj, critStableVec]
  · simp [critProj, critStepMatrix]; ring

private lemma nat_mul_pow_le_of_lt_one {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ k : ℕ, (k : ℝ) * ρ ^ k ≤ K := by
  by_cases h0 : ρ = 0
  · refine ⟨0, le_rfl, fun k => ?_⟩
    subst h0
    cases k with
    | zero => simp
    | succ m => simp
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ0 (Ne.symm h0)
    let δ : ℝ := ρ⁻¹ - 1
    have hδ_pos : 0 < δ := by
      simp only [δ]
      have : 1 < ρ⁻¹ := one_lt_inv₀ hρ_pos |>.mpr hρ1
      linarith
    refine ⟨δ⁻¹, inv_nonneg.mpr hδ_pos.le, fun k => ?_⟩
    have hbern : 1 + (k : ℝ) * δ ≤ (1 + δ) ^ k :=
      one_add_mul_le_pow (by linarith) k
    have h1d : 1 + δ = ρ⁻¹ := by simp only [δ]; ring
    rw [h1d, inv_pow] at hbern
    have hρk_pos : 0 < ρ ^ k := pow_pos hρ_pos k
    have hmul : (k : ℝ) * δ * ρ ^ k ≤ 1 := by
      have h1 : (k : ℝ) * δ ≤ (ρ ^ k)⁻¹ := by linarith
      have h2 := mul_le_mul_of_nonneg_right h1 hρk_pos.le
      rwa [inv_mul_cancel₀ hρk_pos.ne'] at h2
    have h3 : (k : ℝ) * ρ ^ k ≤ δ⁻¹ := by
      have h4 := mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hδ_pos.le)
      rw [one_mul] at h4
      have h5 : (k : ℝ) * δ * ρ ^ k * δ⁻¹ = (k : ℝ) * ρ ^ k := by
        field_simp [hδ_pos.ne']
      linarith
    exact h3

private lemma split_sum_remainder_clause
    (r V : ℕ → ℝ) (θ₂ α C : ℝ) (j₁ : ℕ)
    (hθ0 : 0 ≤ θ₂) (hθα : θ₂ < α) (hα1 : α < 1) (hC : 0 ≤ C) (hj₁ : 1 ≤ j₁)
    (hV : ∀ i ≥ j₁, 0 ≤ r i ∧ 0 < V i ∧ V i ≤ α⁻¹ * V (i + 1))
    (hV_top : Tendsto V atTop atTop)
    (hrec : ∀ i ≥ j₁, r (i + 1) ≤ θ₂ * r i + C * (i : ℝ)⁻¹ * V i) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ j ≥ 2 * j₁, r j ≤ C' * V j / (j : ℝ) := by
  have hα_pos : 0 < α := lt_of_le_of_lt hθ0 hθα
  have hθ1 : θ₂ < 1 := lt_trans hθα hα1
  -- V growth bound: V i ≤ α⁻¹^(j - i) * V j for j₁ ≤ i ≤ j
  have hV_chain : ∀ {i j : ℕ}, j₁ ≤ i → i ≤ j → V i ≤ (α⁻¹) ^ (j - i) * V j := by
    intro i j hi hij
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hstep : V m ≤ α⁻¹ * V (m + 1) := (hV m (le_trans hi hm)).2.2
      have hexp : m + 1 - i = (m - i) + 1 := by omega
      rw [hexp, pow_succ, mul_assoc]
      exact ih.trans (mul_le_mul_of_nonneg_left hstep (by positivity))
  -- Unroll recursion: r j ≤ θ₂^(j - j₁) * r j₁ + C * ∑_{i ∈ Ico j₁ j} θ₂^(j - 1 - i) * i⁻¹ * V i
  have hunroll : ∀ j ≥ j₁,
      r j ≤ θ₂ ^ (j - j₁) * r j₁ +
        C * ∑ i ∈ Finset.Ico j₁ j, θ₂ ^ (j - 1 - i) * (i : ℝ)⁻¹ * V i := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hstep := hrec m hm
      have hmul := mul_le_mul_of_nonneg_left ih hθ0
      have hpow1 : θ₂ * (θ₂ ^ (m - j₁) * r j₁) = θ₂ ^ (m + 1 - j₁) * r j₁ := by
        have : m + 1 - j₁ = (m - j₁) + 1 := by omega
        rw [this, pow_succ']; ring
      have hsum_shift :
          θ₂ * (C * ∑ i ∈ Finset.Ico j₁ m, θ₂ ^ (m - 1 - i) * (i : ℝ)⁻¹ * V i) +
            C * (m : ℝ)⁻¹ * V m =
          C * ∑ i ∈ Finset.Ico j₁ (m + 1), θ₂ ^ (m + 1 - 1 - i) * (i : ℝ)⁻¹ * V i := by
        rw [Finset.sum_Ico_succ_top hm, mul_add]
        simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
        have hlast : C * (m : ℝ)⁻¹ * V m = C * ((m : ℝ)⁻¹ * V m) := by ring
        rw [hlast]
        congr 1
        rw [mul_left_comm, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun i hi => ?_)
        have him : i < m := (Finset.mem_Ico.mp hi).2
        have hexp : m - i = (m - 1 - i) + 1 := by omega
        rw [hexp, pow_succ']; ring
      linarith
  -- Uniform positive lower bound V_min on V j for j ≥ 2 * j₁
  have hV_min_ex : ∃ V_min : ℝ, 0 < V_min ∧ ∀ j ≥ 2 * j₁, V_min ≤ V j := by
    have hev : ∀ᶠ j : ℕ in atTop, (1 : ℝ) ≤ V j := hV_top.eventually (eventually_ge_atTop 1)
    rw [eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    let S : Finset ℕ := (Finset.Ico (2 * j₁) N).image id
    by_cases hS : (Finset.Ico (2 * j₁) N).Nonempty
    · let m_val : ℝ := (Finset.Ico (2 * j₁) N).inf' hS V
      have hm_pos : 0 < m_val := by
        rw [Finset.lt_inf'_iff]
        intro i hi
        exact (hV i (by have := (Finset.mem_Ico.mp hi).1; omega)).2.1
      refine ⟨min 1 m_val, lt_min zero_lt_one hm_pos, fun j hj => ?_⟩
      by_cases hjN : N ≤ j
      · exact (min_le_left _ _).trans (hN j hjN)
      · exact (min_le_right _ _).trans
          (Finset.inf'_le V (Finset.mem_Ico.mpr ⟨hj, by omega⟩))
    · refine ⟨1, zero_lt_one, fun j hj => ?_⟩
      have hNj : N ≤ j := by
        by_contra hlt
        exact hS ⟨j, Finset.mem_Ico.mpr ⟨hj, by omega⟩⟩
      exact hN j hNj
  obtain ⟨V_min, hV_min_pos, hV_min⟩ := hV_min_ex
  -- Polynomial-times-exponential constants
  let q : ℝ := θ₂ / α
  have hq0 : 0 ≤ q := div_nonneg hθ0 hα_pos.le
  have hq1 : q < 1 := (div_lt_one hα_pos).mpr hθα
  obtain ⟨K_θ, hK_θ0, hK_θ⟩ := nat_mul_pow_le_of_lt_one hθ0 hθ1
  obtain ⟨K_q, hK_q0, hK_q⟩ := nat_mul_pow_le_of_lt_one hq0 hq1
  -- Assemble global constant C'
  let C' : ℝ := (2 * K_θ * r j₁) / V_min + C * α⁻¹ * ((2 * K_q) / (1 - q) + 3 / (1 - q))
  have hrj1_nonneg : 0 ≤ r j₁ := (hV j₁ le_rfl).1
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq1
  have hC'0 : 0 ≤ C' := by positivity
  refine ⟨C', hC'0, fun j hj => ?_⟩
  have hj2_nat : 2 ≤ j := by omega
  have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
  have hj1_le_j : j₁ ≤ j := by omega
  have hV_j_pos : 0 < V j := (hV j hj1_le_j).2.1
  -- Bound Term 1: θ₂^(j - j₁) * r j₁
  have hterm1 : θ₂ ^ (j - j₁) * r j₁ ≤ ((2 * K_θ * r j₁) / V_min) * V j / (j : ℝ) := by
    have hjm_ge : j ≤ 2 * (j - j₁) := by omega
    have hpow_le : (j : ℝ) * θ₂ ^ (j - j₁) ≤ 2 * K_θ := by
      have h1 : (j : ℝ) ≤ 2 * ((j - j₁ : ℕ) : ℝ) := by exact_mod_cast hjm_ge
      have h2 := hK_θ (j - j₁)
      nlinarith [pow_nonneg hθ0 (j - j₁)]
    have hdiv : θ₂ ^ (j - j₁) ≤ 2 * K_θ / (j : ℝ) := by
      rw [le_div_iff₀ hj_pos]; linarith
    have hVr : 1 ≤ V j / V_min := (one_le_div hV_min_pos).mpr (hV_min j hj)
    calc
      θ₂ ^ (j - j₁) * r j₁ ≤ (2 * K_θ / (j : ℝ)) * r j₁ :=
        mul_le_mul_of_nonneg_right hdiv hrj1_nonneg
      _ ≤ (2 * K_θ / (j : ℝ)) * r j₁ * (V j / V_min) :=
        le_mul_of_one_le_right (by positivity) hVr
      _ = ((2 * K_θ * r j₁) / V_min) * V j / (j : ℝ) := by ring
  -- Bound Term 2: split sum at m = j / 2
  let m : ℕ := j / 2
  have hjm1 : j₁ ≤ m := by omega
  have hmj : m ≤ j := by omega
  have hsplit :
      ∑ i ∈ Finset.Ico j₁ j, θ₂ ^ (j - 1 - i) * (i : ℝ)⁻¹ * V i =
        (∑ i ∈ Finset.Ico j₁ m, θ₂ ^ (j - 1 - i) * (i : ℝ)⁻¹ * V i) +
        (∑ i ∈ Finset.Ico m j, θ₂ ^ (j - 1 - i) * (i : ℝ)⁻¹ * V i) :=
    (Finset.sum_Ico_consecutive _ hjm1 hmj).symm
  -- Helper: geometric finite sum ∑_{i ∈ Ico a b} q^(j - 1 - i) ≤ q^(j - b) / (1 - q)
  have hgeom_ico : ∀ a b : ℕ, a ≤ b → b ≤ j →
      ∑ i ∈ Finset.Ico a b, q ^ (j - 1 - i) ≤ q ^ (j - b) / (1 - q) := by
    intro a b hab hbj
    have hsub : ∀ i ∈ Finset.Ico a b, q ^ (j - 1 - i) = q ^ (j - b) * q ^ (b - 1 - i) := by
      intro i hi
      have hib : i < b := (Finset.mem_Ico.mp hi).2
      rw [← pow_add]; congr 1; omega
    rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum]
    have hfin : ∑ i ∈ Finset.Ico a b, q ^ (b - 1 - i) ≤ (1 - q)⁻¹ := by
      have hsum_g : Summable (fun k : ℕ => q ^ k) := summable_geometric_of_lt_one hq0 hq1
      have hval := tsum_geometric_of_lt_one hq0 hq1
      rw [← hval]
      have hinj : Set.InjOn (fun i : ℕ => b - 1 - i) (Finset.Ico a b) := by
        intro x hx y hy hxy
        dsimp only at hxy
        have hx' := (Finset.mem_Ico.mp hx).2
        have hy' := (Finset.mem_Ico.mp hy).2
        omega
      have hrew : ∑ i ∈ Finset.Ico a b, q ^ (b - 1 - i) =
          ∑ k ∈ (Finset.Ico a b).image (fun i => b - 1 - i), q ^ k :=
        (Finset.sum_image (fun x hx y hy h => hinj hx hy h)).symm
      rw [hrew]
      exact hsum_g.sum_le_tsum _ (fun k _ => pow_nonneg hq0 k)
    have hmul := mul_le_mul_of_nonneg_left hfin (pow_nonneg hq0 (j - b))
    simpa only [div_eq_mul_inv] using hmul
  -- Common term bound: θ₂^(j - 1 - i) * V i ≤ α⁻¹ * q^(j - 1 - i) * V j
  have hterm_q : ∀ i ∈ Finset.Ico j₁ j,
      θ₂ ^ (j - 1 - i) * V i ≤ α⁻¹ * q ^ (j - 1 - i) * V j := by
    intro i hi
    have hij1 : j₁ ≤ i := (Finset.mem_Ico.mp hi).1
    have hij : i < j := (Finset.mem_Ico.mp hi).2
    have hVc := hV_chain hij1 hij.le
    have hmul := mul_le_mul_of_nonneg_left hVc (pow_nonneg hθ0 (j - 1 - i))
    refine hmul.trans_eq ?_
    have hexp : j - i = (j - 1 - i) + 1 := by omega
    rw [hexp, pow_succ]
    simp only [q, div_eq_mul_inv, mul_pow]
    ring
  -- Subsum A: Ico j₁ m
  have hsumA :
      ∑ i ∈ Finset.Ico j₁ m, θ₂ ^ (j - 1 - i) * (i : ℝ)⁻¹ * V i ≤
        α⁻¹ * ((2 * K_q) / (1 - q)) * V j / (j : ℝ) := by
    have h1 : ∑ i ∈ Finset.Ico j₁ m, θ₂ ^ (j - 1 - i) * (i : ℝ)⁻¹ * V i ≤
        ∑ i ∈ Finset.Ico j₁ m, (α⁻¹ * V j) * q ^ (j - 1 - i) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have hi1 : 1 ≤ i := le_trans hj₁ (Finset.mem_Ico.mp hi).1
      have hinv1 : (i : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hi1)
      have hi_mem : i ∈ Finset.Ico j₁ j := Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp hi).1, by
        have := (Finset.mem_Ico.mp hi).2; omega⟩
      have hq_le := hterm_q i hi_mem
      have h1' : θ₂ ^ (j - 1 - i) * (i : ℝ)⁻¹ * V i ≤ θ₂ ^ (j - 1 - i) * V i := by
        have hVpos : 0 < V i := (hV i (Finset.mem_Ico.mp hi).1).2.1
        have hθp : 0 ≤ θ₂ ^ (j - 1 - i) := pow_nonneg hθ0 _
        have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv1 hθp) hVpos.le
        simpa using hstep
      linarith
    rw [← Finset.mul_sum] at h1
    have hg := hgeom_ico j₁ m hjm1 hmj
    have hj_le_2jm : (j : ℝ) ≤ 2 * ((j - m : ℕ) : ℝ) := by
      have : j ≤ 2 * (j - m) := by omega
      exact_mod_cast this
    have hqjm : q ^ (j - m) ≤ 2 * K_q / (j : ℝ) := by
      rw [le_div_iff₀ hj_pos]
      have := hK_q (j - m)
      nlinarith [pow_nonneg hq0 (j - m)]
    have h2 : α⁻¹ * V j * (q ^ (j - m) / (1 - q)) ≤
        α⁻¹ * ((2 * K_q) / (1 - q)) * V j / (j : ℝ) := by
      have hstep := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hqjm h1mq_pos.le)
        (mul_nonneg (inv_nonneg.mpr hα_pos.le) hV_j_pos.le)
      refine hstep.trans_eq ?_; ring
    exact h1.trans ((mul_le_mul_of_nonneg_left hg (by positivity)).trans h2)
  -- Subsum B: Ico m j
  have hsumB :
      ∑ i ∈ Finset.Ico m j, θ₂ ^ (j - 1 - i) * (i : ℝ)⁻¹ * V i ≤
        α⁻¹ * (3 / (1 - q)) * V j / (j : ℝ) := by
    have hm1_nat : 1 ≤ m := by omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have h3m : (j : ℝ) ≤ 3 * (m : ℝ) := by
      have : j ≤ 3 * m := by omega
      exact_mod_cast this
    have h1 : ∑ i ∈ Finset.Ico m j, θ₂ ^ (j - 1 - i) * (i : ℝ)⁻¹ * V i ≤
        ∑ i ∈ Finset.Ico m j, (α⁻¹ * (3 / (j : ℝ)) * V j) * q ^ (j - 1 - i) := by
      refine Finset.sum_le_sum (fun i hi => ?_)
      have him : m ≤ i := (Finset.mem_Ico.mp hi).1
      have hi_mem : i ∈ Finset.Ico j₁ j := Finset.mem_Ico.mpr ⟨le_trans hjm1 him, (Finset.mem_Ico.mp hi).2⟩
      have hinv : (i : ℝ)⁻¹ ≤ 3 / (j : ℝ) := by
        have hmi : (m : ℝ) ≤ (i : ℝ) := by exact_mod_cast him
        have hji : (j : ℝ) ≤ 3 * (i : ℝ) := by linarith
        rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hj_pos]
        linarith
      have hq_le := hterm_q i hi_mem
      have hVi : 0 < V i := (hV i (le_trans hjm1 him)).2.1
      have hstep1 : θ₂ ^ (j - 1 - i) * (i : ℝ)⁻¹ * V i ≤ (3 / (j : ℝ)) * (θ₂ ^ (j - 1 - i) * V i) := by
        have hθV : 0 ≤ θ₂ ^ (j - 1 - i) * V i := mul_nonneg (pow_nonneg hθ0 _) hVi.le
        have := mul_le_mul_of_nonneg_right hinv hθV
        linarith
      have hstep2 : (3 / (j : ℝ)) * (θ₂ ^ (j - 1 - i) * V i) ≤
          (3 / (j : ℝ)) * (α⁻¹ * q ^ (j - 1 - i) * V j) :=
        mul_le_mul_of_nonneg_left hq_le (by positivity)
      linarith
    rw [← Finset.mul_sum] at h1
    have hg := hgeom_ico m j hmj le_rfl
    simp only [Nat.sub_self, pow_zero] at hg
    have h2 := mul_le_mul_of_nonneg_left hg (show 0 ≤ α⁻¹ * (3 / (j : ℝ)) * V j by positivity)
    refine (h1.trans h2).trans_eq ?_
    ring
  -- Combine all bounds
  have hu := hunroll j hj1_le_j
  rw [hsplit] at hu
  have htotal :
      θ₂ ^ (j - j₁) * r j₁ +
        C * ((∑ i ∈ Finset.Ico j₁ m, θ₂ ^ (j - 1 - i) * (i : ℝ)⁻¹ * V i) +
          (∑ i ∈ Finset.Ico m j, θ₂ ^ (j - 1 - i) * (i : ℝ)⁻¹ * V i)) ≤
        C' * V j / (j : ℝ) := by
    have hAB := mul_le_mul_of_nonneg_left (add_le_add hsumA hsumB) hC
    have heq :
        ((2 * K_θ * r j₁) / V_min) * V j / (j : ℝ) +
          C * (α⁻¹ * ((2 * K_q) / (1 - q)) * V j / (j : ℝ) +
            α⁻¹ * (3 / (1 - q)) * V j / (j : ℝ)) =
          C' * V j / (j : ℝ) := by
      simp only [C']; ring
    linarith
  exact hu.trans htotal

private lemma abs_log_one_add_le_two_mul {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u)| ≤ 2 * |u| := by
  have h1u : (1 / 2 : ℝ) ≤ 1 + u := by linarith [(abs_le.mp hu).1]
  have h1u_pos : 0 < 1 + u := by linarith
  rw [abs_le]
  constructor
  · have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
    rw [Real.log_inv] at hinv
    have hrew : (1 + u)⁻¹ - 1 = -u / (1 + u) := by field_simp [h1u_pos.ne']; ring
    rw [hrew] at hinv
    have hle : -u / (1 + u) ≤ 2 * |u| := by
      rw [div_le_iff₀ h1u_pos]
      have hneg : -u ≤ |u| := neg_le_abs u
      nlinarith [abs_nonneg u]
    linarith
  · have hup := Real.log_le_sub_one_of_pos h1u_pos
    have hle : u ≤ |u| := le_abs_self u
    linarith [abs_nonneg u]

private lemma log_add_two_le_four_sqrt (j : ℕ) (hj : 1 ≤ j) :
    Real.log ((j + 2 : ℕ) : ℝ) ≤ 4 * (j : ℝ) ^ (1 / 2 : ℝ) := by
  have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
  have hj2_pos : (0 : ℝ) < ((j + 2 : ℕ) : ℝ) := by positivity
  have hsqrt_pos : 0 < ((j + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hj2_pos _
  have hlog := Real.log_le_sub_one_of_pos hsqrt_pos
  rw [Real.log_rpow hj2_pos] at hlog
  have hj2_le : ((j + 2 : ℕ) : ℝ) ≤ 4 * (j : ℝ) := by
    exact_mod_cast (show j + 2 ≤ 4 * j by omega)
  have hrpow_le : ((j + 2 : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (4 * (j : ℝ)) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow hj2_pos.le hj2_le (by norm_num)
  have h4 : (4 * (j : ℝ)) ^ (1 / 2 : ℝ) = 2 * (j : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hj_pos.le]
    have h4sqrt : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
      rw [← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h4sqrt]
  linarith

private lemma infinite_product_P_DG_clause
    (ξ e : ℕ → ℝ) (C : ℝ) (j₁ : ℕ)
    (hC : 0 ≤ C) (hj₁ : 2 ≤ j₁)
    (hξ : ∀ j ≥ j₁, 0 < ξ j ∧ ξ (j + 1) = (1 + 1 / (j : ℝ) + e j) * ξ j ∧
      |e j| ≤ C * Real.log ((j + 2 : ℕ) : ℝ) / (j : ℝ) ^ 2) :
    ∃ P_DG : ℝ, 0 < P_DG ∧
      Tendsto (fun j : ℕ => ξ j / (j : ℝ)) atTop (nhds P_DG) := by
  let a : ℕ → ℝ := fun j => ξ j / (j : ℝ)
  have ha_pos : ∀ j ≥ j₁, 0 < a j := fun j hj =>
    div_pos (hξ j hj).1 (by have : 2 ≤ j := le_trans hj₁ hj; positivity)
  have he_rpow : ∀ j ≥ j₁, |e j| ≤ 4 * C * ((j : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    intro j hj
    have hj_pos : (0 : ℝ) < (j : ℝ) := by have : 2 ≤ j := le_trans hj₁ hj; positivity
    have hlog := log_add_two_le_four_sqrt j (by omega)
    have h1 := (hξ j hj).2.2
    have h2 : C * Real.log ((j + 2 : ℕ) : ℝ) / (j : ℝ) ^ 2 ≤
        C * (4 * (j : ℝ) ^ (1 / 2 : ℝ)) / (j : ℝ) ^ 2 := by
      gcongr
    have h3 : C * (4 * (j : ℝ) ^ (1 / 2 : ℝ)) / (j : ℝ) ^ 2 =
        4 * C * ((j : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
      have hsq : (j : ℝ) ^ 2 = (j : ℝ) ^ (1 / 2 : ℝ) * (j : ℝ) ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_add hj_pos]
        norm_num
      rw [hsq]
      have h12 : (j : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hj_pos _).ne'
      have h32 : (j : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hj_pos _).ne'
      field_simp [h12, h32]
    linarith
  have hsum_rpow : Summable (fun j : ℕ => ((j : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  -- Pick j₂ ≥ j₁ so 4 * C * (j^(3/2))⁻¹ ≤ 1/2 for j ≥ j₂
  have hlim0 : Tendsto (fun j : ℕ => 4 * C * ((j : ℝ) ^ (3 / 2 : ℝ))⁻¹) atTop (nhds 0) := by
    simpa using (hsum_rpow.tendsto_atTop_zero.const_mul (4 * C))
  obtain ⟨j₂_raw, hj₂_raw⟩ := eventually_atTop.mp (hlim0.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  let j₂ : ℕ := max j₁ j₂_raw
  have hj₂_ge : j₁ ≤ j₂ := le_max_left _ _
  -- Show fun k => Real.log (a (j₂ + k)) is Cauchy
  have hdist : ∀ k : ℕ,
      dist (Real.log (a (j₂ + k))) (Real.log (a (j₂ + (k + 1)))) ≤
        8 * C * (((j₂ + k : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
    intro k
    have hj : j₁ ≤ j₂ + k := le_trans hj₂_ge (Nat.le_add_right _ _)
    have hj_pos : (0 : ℝ) < ((j₂ + k : ℕ) : ℝ) := by have : 2 ≤ j₂ + k := le_trans hj₁ hj; positivity
    have hj1_pos : (0 : ℝ) < ((j₂ + (k + 1) : ℕ) : ℝ) := by positivity
    have haj_pos : 0 < a (j₂ + k) := ha_pos (j₂ + k) hj
    have haj1_pos : 0 < a (j₂ + (k + 1)) := ha_pos (j₂ + (k + 1)) (by omega)
    let u : ℝ := ((j₂ + k : ℕ) : ℝ) / ((j₂ + (k + 1) : ℕ) : ℝ) * e (j₂ + k)
    have hratio : a (j₂ + (k + 1)) / a (j₂ + k) = 1 + u := by
      simp only [a, u]
      have hξ_step := (hξ (j₂ + k) hj).2.1
      have hidx : j₂ + (k + 1) = (j₂ + k) + 1 := by omega
      rw [hidx, hξ_step]
      have hξ_ne : ξ (j₂ + k) ≠ 0 := (hξ (j₂ + k) hj).1.ne'
      push_cast at hj_pos hj1_pos ⊢
      field_simp [hj_pos.ne', hj1_pos.ne', hξ_ne]
    have hu_le : |u| ≤ |e (j₂ + k)| := by
      simp only [u, abs_mul]
      have hfrac : |((j₂ + k : ℕ) : ℝ) / ((j₂ + (k + 1) : ℕ) : ℝ)| ≤ 1 := by
        rw [abs_of_pos (div_pos hj_pos hj1_pos), div_le_one hj1_pos]
        exact_mod_cast (show j₂ + k ≤ j₂ + (k + 1) by omega)
      nlinarith [abs_nonneg (e (j₂ + k))]
    have he_small : |e (j₂ + k)| ≤ 1 / 2 :=
      (he_rpow (j₂ + k) hj).trans (le_of_lt (hj₂_raw (j₂ + k) (le_trans (le_max_right _ _) (Nat.le_add_right _ _))))
    have hlog_step : |Real.log (a (j₂ + (k + 1))) - Real.log (a (j₂ + k))| ≤ 2 * |u| := by
      rw [← Real.log_div haj1_pos.ne' haj_pos.ne', hratio]
      exact abs_log_one_add_le_two_mul (hu_le.trans he_small)
    rw [Real.dist_eq, abs_sub_comm]
    calc
      |Real.log (a (j₂ + (k + 1))) - Real.log (a (j₂ + k))|
          ≤ 2 * |u| := hlog_step
      _ ≤ 2 * |e (j₂ + k)| := by linarith
      _ ≤ 2 * (4 * C * (((j₂ + k : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by linarith [he_rpow (j₂ + k) hj]
      _ = 8 * C * (((j₂ + k : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by ring
  have hsum_dist : Summable (fun k : ℕ => 8 * C * (((j₂ + k : ℕ) : ℝ) ^ (3 / 2 : ℝ))⁻¹) := by
    have h1 := ((summable_nat_add_iff j₂).mpr hsum_rpow).mul_left (8 * C)
    refine h1.congr (fun k => ?_)
    have : k + j₂ = j₂ + k := Nat.add_comm k j₂
    rw [this]
  have hcauchy : CauchySeq (fun k : ℕ => Real.log (a (j₂ + k))) :=
    cauchySeq_of_dist_le_of_summable _ hdist hsum_dist
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨Real.exp L, Real.exp_pos L, ?_⟩
  have hexp_shift : Tendsto (fun k : ℕ => a (j₂ + k)) atTop (nhds (Real.exp L)) := by
    have h1 := Real.continuous_exp.continuousAt.tendsto.comp hL
    refine h1.congr (fun k => ?_)
    exact Real.exp_log (ha_pos (j₂ + k) (le_trans hj₂_ge (Nat.le_add_right _ _)))
  have hcomm : (fun k : ℕ => a (k + j₂)) = (fun k : ℕ => a (j₂ + k)) := by
    ext k; rw [Nat.add_comm]
  rw [← tendsto_add_atTop_iff_nat j₂, hcomm]
  exact hexp_shift

/-! ### Part 3: Full-Integer Power-Law Assembly and Normalization Ratio `κ_n → 1` -/

private def badSeqIter (f : ℕ → ℕ) (D : ℕ) : ℕ → ℕ
  | 0 => f D
  | k + 1 => f (badSeqIter f D k + 1)

private lemma power_law_assembly_general
    (M C_corr G_diag : ℕ → ℝ) (K c₀ c_shape C_m θ_m : ℝ) (D L_s : ℕ)
    (hK : 0 < K) (_hc_shape : 0 < c_shape) (_hCm : 0 ≤ C_m) (hθ0 : 0 ≤ θ_m) (hθ1 : θ_m < 1)
    (hD : 1 ≤ D) (hLs : 2 ≤ L_s)
    (hM_pos : ∀ n, 1 ≤ n → 0 < M n)
    (hM_geom : ∀ j : ℕ, |Real.log (M (D * L_s ^ (j + 1))) - Real.log (M (D * L_s ^ j)) +
      (spinExponent K / 2) * Real.log (L_s : ℝ)| ≤ C_m * θ_m ^ j)
    (hM_ratio : ∀ (u v : ℕ → ℕ) (d : ℝ), 0 < d → (∀ k, 1 ≤ u k ∧ 1 ≤ v k) →
      Tendsto u atTop atTop →
      Tendsto (fun k => (v k : ℝ) / (u k : ℝ)) atTop (nhds d) →
      Tendsto (fun k => M (v k) / M (u k)) atTop (nhds (d ^ (-(spinExponent K / 2)))))
    (hC_shape : Tendsto (fun r : ℕ => C_corr r / (M r) ^ 2) atTop (nhds c_shape))
    (hG_diag : Tendsto (fun n : ℕ => G_diag n - (1 / (2 * Real.pi)) * Real.log (n : ℝ))
      atTop (nhds c₀)) :
    ∃ A_mag : ℝ, 0 < A_mag ∧
      Tendsto (fun n : ℕ => M n / (n : ℝ) ^ (-(spinExponent K / 2))) atTop (nhds A_mag) ∧
      Tendsto (fun r : ℕ => C_corr r / (r : ℝ) ^ (-(spinExponent K))) atTop
        (nhds (c_shape * A_mag ^ 2)) ∧
      Tendsto
        (fun n : ℕ => (Real.exp (-c₀ / (2 * K)) / A_mag) * M n * Real.exp (G_diag n / (2 * K)))
        atTop (nhds 1) := by
  let η : ℝ := spinExponent K
  let B : ℕ → ℝ := fun n => Real.log (M n) + (η / 2) * Real.log (n : ℝ)
  have hLs_pos : (0 : ℝ) < (L_s : ℝ) := by positivity
  have hD_pos : (0 : ℝ) < (D : ℝ) := by positivity
  -- Step 1: B converges along n_j = D * L_s^j
  have hB_dist : ∀ j : ℕ, dist (B (D * L_s ^ j)) (B (D * L_s ^ (j + 1))) ≤ C_m * θ_m ^ j := by
    intro j
    rw [Real.dist_eq, abs_sub_comm]
    have hlog_pow :
        Real.log ((D * L_s ^ (j + 1) : ℕ) : ℝ) - Real.log ((D * L_s ^ j : ℕ) : ℝ) =
          Real.log (L_s : ℝ) := by
      have h1 : ((D * L_s ^ (j + 1) : ℕ) : ℝ) = ((D * L_s ^ j : ℕ) : ℝ) * (L_s : ℝ) := by
        push_cast; rw [pow_succ]; ring
      have hne1 : ((D * L_s ^ j : ℕ) : ℝ) ≠ 0 := by positivity
      rw [h1, Real.log_mul hne1 hLs_pos.ne']
      ring
    have hdiff : B (D * L_s ^ (j + 1)) - B (D * L_s ^ j) =
        Real.log (M (D * L_s ^ (j + 1))) - Real.log (M (D * L_s ^ j)) +
          (η / 2) * Real.log (L_s : ℝ) := by
      simp only [B]
      linarith [congrArg ((η / 2) * ·) hlog_pow]
    rw [hdiff]
    exact hM_geom j
  have hsum_geom : Summable (fun j : ℕ => C_m * θ_m ^ j) :=
    (summable_geometric_of_lt_one hθ0 hθ1).mul_left C_m
  obtain ⟨B_inf, hB_sub⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_dist_le_of_summable _ hB_dist hsum_geom)
  -- Step 2: Upgrade B (D * L_s^j) → B_inf to full sequence B n → B_inf
  have hB_full : Tendsto B atTop (nhds B_inf) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    -- Construct strictly increasing bad sequence φ with φ k ≥ D and |B (φ k) - B_inf| ≥ ε
    have hstep_bad : ∀ N : ℕ, ∃ n ≥ max N D, ε ≤ |B n - B_inf| := by
      intro N
      obtain ⟨n, hn, hdist⟩ := hbad (max N D)
      rw [Real.dist_eq] at hdist
      exact ⟨n, hn, hdist⟩
    choose f hf_ge hf_bad using hstep_bad
    let seq : ℕ → ℕ := badSeqIter f D
    have hφ_strict : StrictMono seq := by
      refine strictMono_nat_of_lt_succ (fun k => ?_)
      have h := hf_ge (seq k + 1)
      have h1 : seq k + 1 ≤ max (seq k + 1) D := le_max_left _ _
      exact Nat.lt_of_succ_le (le_trans h1 h)
    have hφ_geD : ∀ k, D ≤ seq k := by
      intro k
      cases k with
      | zero => exact le_trans (le_max_right _ _) (hf_ge D)
      | succ m => exact le_trans (le_max_right _ _) (hf_ge (seq m + 1))
    have hφ_bad : ∀ k, ε ≤ |B (seq k) - B_inf| := by
      intro k
      cases k with
      | zero => exact hf_bad D
      | succ m => exact hf_bad (seq m + 1)
    -- Index j(k) := Nat.log L_s (seq k / D)
    let jk : ℕ → ℕ := fun k => Nat.log L_s (seq k / D)
    let u : ℕ → ℕ := fun k => D * L_s ^ (jk k)
    have hu_le : ∀ k, u k ≤ seq k := by
      intro k
      have hq_pos : 1 ≤ seq k / D := Nat.div_pos (hφ_geD k) (by omega)
      have h1 : L_s ^ (jk k) ≤ seq k / D := Nat.pow_log_le_self L_s (by omega)
      calc
        D * L_s ^ (jk k) ≤ D * (seq k / D) := Nat.mul_le_mul_left D h1
        _ ≤ seq k := Nat.mul_div_le (seq k) D
    have hφ_lt : ∀ k, seq k < D * L_s ^ (jk k + 1) + D := by
      intro k
      have h1 : seq k / D < L_s ^ (jk k + 1) := Nat.lt_pow_succ_log_self (by omega) (seq k / D)
      have h2 : seq k < D * (seq k / D + 1) := by
        have hdm := Nat.div_add_mod (seq k) D
        have hml := Nat.mod_lt (seq k) (show 0 < D by omega)
        nlinarith
      have h3 : D * (seq k / D + 1) ≤ D * L_s ^ (jk k + 1) :=
        Nat.mul_le_mul_left D h1
      omega
    have hratio_mem : ∀ k, ((seq k : ℝ) / (u k : ℝ)) ∈ Set.Icc (1 : ℝ) ((L_s : ℝ) + 1) := by
      intro k
      have hu_pos : (0 : ℝ) < (u k : ℝ) := by
        have : 1 ≤ u k := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
        positivity
      refine ⟨?_, ?_⟩
      · rw [one_le_div hu_pos]; exact_mod_cast hu_le k
      · rw [div_le_iff₀ hu_pos]
        have h1 : seq k ≤ u k * L_s + D := by
          have := hφ_lt k
          have hpow : D * L_s ^ (jk k + 1) = u k * L_s := by
            simp only [u, pow_succ]; ring
          omega
        have h2 : D ≤ u k := Nat.le_mul_of_pos_right D (Nat.pow_pos (by omega))
        have h3 : seq k ≤ u k * (L_s + 1) := by nlinarith
        have h3R : (seq k : ℝ) ≤ (u k : ℝ) * ((L_s : ℝ) + 1) := by exact_mod_cast h3
        linarith
    obtain ⟨d, hd_mem, ψ, hψ_strict, hratio_lim⟩ :=
      isCompact_Icc.tendsto_subseq hratio_mem
    have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd_mem.1
    have hφψ_top : Tendsto (fun k => seq (ψ k)) atTop atTop :=
      hφ_strict.tendsto_atTop.comp hψ_strict.tendsto_atTop
    have hjk_top : Tendsto (fun k => jk (ψ k)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hφψ_top (D * L_s ^ (b + 1) + D)
      refine ⟨N, fun k hk => ?_⟩
      have h1 := hN k hk
      have h2 := hφ_lt (ψ k)
      have h3 : L_s ^ (b + 1) < L_s ^ (jk (ψ k) + 1) := by
        by_contra hle
        push Not at hle
        have : D * L_s ^ (jk (ψ k) + 1) ≤ D * L_s ^ (b + 1) := Nat.mul_le_mul_left D hle
        omega
      have h4 : b + 1 < jk (ψ k) + 1 := (Nat.pow_lt_pow_iff_right (by omega : 1 < L_s)).mp h3
      omega
    have huψ_top : Tendsto (fun k => u (ψ k)) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hjk_top b
      refine ⟨N, fun k hk => ?_⟩
      have h1 : b ≤ jk (ψ k) := hN k hk
      have h2 : jk (ψ k) < L_s ^ (jk (ψ k)) := Nat.lt_pow_self (by omega : 1 < L_s)
      have h3 : L_s ^ (jk (ψ k)) ≤ u (ψ k) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hM_sub := hM_ratio (fun k => u (ψ k)) (fun k => seq (ψ k)) d hd_pos
      (fun k => ⟨Nat.mul_pos (by omega) (Nat.pow_pos (by omega)), le_trans hD (hφ_geD (ψ k))⟩)
      huψ_top hratio_lim
    have hB_diff_zero : Tendsto (fun k => B (seq (ψ k)) - B (u (ψ k))) atTop (nhds 0) := by
      have hlogM : Tendsto (fun k => Real.log (M (seq (ψ k)) / M (u (ψ k)))) atTop
          (nhds (Real.log (d ^ (-(η / 2))))) :=
        (Real.continuousAt_log (Real.rpow_pos_of_pos hd_pos _).ne').tendsto.comp hM_sub
      have hlogR : Tendsto (fun k => (η / 2) * Real.log ((seq (ψ k) : ℝ) / (u (ψ k) : ℝ))) atTop
          (nhds ((η / 2) * Real.log d)) :=
        ((Real.continuousAt_log hd_pos.ne').tendsto.comp hratio_lim).const_mul (η / 2)
      have hsum := hlogM.add hlogR
      have hzero : Real.log (d ^ (-(η / 2))) + (η / 2) * Real.log d = 0 := by
        rw [Real.log_rpow hd_pos]; ring
      rw [hzero] at hsum
      refine hsum.congr (fun k => ?_)
      have hu1 : 1 ≤ u (ψ k) := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
      have hv1 : 1 ≤ seq (ψ k) := le_trans hD (hφ_geD (ψ k))
      have hMu : M (u (ψ k)) ≠ 0 := (hM_pos _ hu1).ne'
      have hMv : M (seq (ψ k)) ≠ 0 := (hM_pos _ hv1).ne'
      have huR : (u (ψ k) : ℝ) ≠ 0 := by positivity
      have hvR : (seq (ψ k) : ℝ) ≠ 0 := by positivity
      simp only [B]
      rw [Real.log_div hMv hMu, Real.log_div hvR huR]
      ring
    have hBu_lim : Tendsto (fun k => B (u (ψ k))) atTop (nhds B_inf) :=
      hB_sub.comp hjk_top
    have hBφ_lim : Tendsto (fun k => B (seq (ψ k))) atTop (nhds B_inf) := by
      have h := hB_diff_zero.add hBu_lim
      rw [zero_add] at h
      exact h.congr (fun k => by ring)
    have hclose := eventually_atTop.mp (hBφ_lim.eventually (Metric.ball_mem_nhds B_inf hε))
    obtain ⟨k, hk⟩ := hclose
    have hlt : |B (seq (ψ k)) - B_inf| < ε := by simpa [Real.dist_eq] using hk k le_rfl
    linarith [hφ_bad (ψ k)]
  -- Step 3: Deduce M_n, C_r, and κ_n limits from B n → B_inf
  let A_mag : ℝ := Real.exp B_inf
  have hA_pos : 0 < A_mag := Real.exp_pos B_inf
  have hM_lim : Tendsto (fun n : ℕ => M n / (n : ℝ) ^ (-(η / 2))) atTop (nhds A_mag) := by
    have hexp := Real.continuous_exp.continuousAt.tendsto.comp hB_full
    refine hexp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hMn_pos : 0 < M n := hM_pos n hn
    simp only [Function.comp_apply, B]
    rw [Real.exp_add, Real.exp_log hMn_pos, Real.rpow_def_of_pos hn_pos,
      eq_div_iff (Real.exp_pos _).ne', mul_assoc, ← Real.exp_add]
    have h0 : η / 2 * Real.log (n : ℝ) + Real.log (n : ℝ) * -(η / 2) = 0 := by ring
    rw [h0, Real.exp_zero, mul_one]
  have hC_lim : Tendsto (fun r : ℕ => C_corr r / (r : ℝ) ^ (-η)) atTop (nhds (c_shape * A_mag ^ 2)) := by
    have hprod := hC_shape.mul (hM_lim.pow 2)
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with r hr
    have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
    have hMr_ne : M r ≠ 0 := (hM_pos r hr).ne'
    have hpow_sq : ((r : ℝ) ^ (-(η / 2))) ^ 2 = (r : ℝ) ^ (-η) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
      congr 1; push_cast; ring
    rw [div_pow, hpow_sq]
    field_simp [hMr_ne, (Real.rpow_pos_of_pos hr_pos (-η)).ne']
  have hκ_lim :
      Tendsto (fun n : ℕ => (Real.exp (-c₀ / (2 * K)) / A_mag) * M n * Real.exp (G_diag n / (2 * K)))
        atTop (nhds 1) := by
    have h1 : Tendsto (fun n : ℕ => (M n / (n : ℝ) ^ (-(η / 2))) / A_mag) atTop (nhds (A_mag / A_mag)) :=
      hM_lim.div_const A_mag
    rw [div_self hA_pos.ne'] at h1
    have h2 : Tendsto (fun n : ℕ =>
        Real.exp ((G_diag n - (1 / (2 * Real.pi)) * Real.log (n : ℝ) - c₀) / (2 * K)))
        atTop (nhds (Real.exp ((c₀ - c₀) / (2 * K)))) :=
      Real.continuous_exp.continuousAt.tendsto.comp ((hG_diag.sub_const c₀).div_const (2 * K))
    rw [sub_self, zero_div, Real.exp_zero] at h2
    have hprod := h1.mul h2
    rw [mul_one] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hpi : 0 < Real.pi := Real.pi_pos
    have hpow_eq : (n : ℝ) ^ (-(η / 2)) = Real.exp (-(1 / (2 * Real.pi)) * Real.log (n : ℝ) / (2 * K)) := by
      rw [Real.rpow_def_of_pos hn_pos]
      congr 1
      simp only [η, spinExponent]
      field_simp [hpi.ne', hK.ne']
    rw [hpow_eq, div_eq_mul_inv, div_eq_mul_inv, ← Real.exp_neg]
    have hexp_comb :
        Real.exp (-(-(1 / (2 * Real.pi)) * Real.log (n : ℝ) / (2 * K))) *
          Real.exp ((G_diag n - (1 / (2 * Real.pi)) * Real.log (n : ℝ) - c₀) / (2 * K)) =
        Real.exp (-c₀ / (2 * K)) * Real.exp (G_diag n / (2 * K)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp [hpi.ne', hK.ne']
      ring
    calc
      M n * Real.exp (-(-(1 / (2 * Real.pi)) * Real.log (n : ℝ) / (2 * K))) * A_mag⁻¹ *
          Real.exp ((G_diag n - (1 / (2 * Real.pi)) * Real.log (n : ℝ) - c₀) / (2 * K))
          = A_mag⁻¹ * M n * (Real.exp (-(-(1 / (2 * Real.pi)) * Real.log (n : ℝ) / (2 * K))) *
              Real.exp ((G_diag n - (1 / (2 * Real.pi)) * Real.log (n : ℝ) - c₀) / (2 * K))) := by ring
      _ = A_mag⁻¹ * M n * (Real.exp (-c₀ / (2 * K)) * Real.exp (G_diag n / (2 * K))) := by
            rw [hexp_comb]
      _ = Real.exp (-c₀ / (2 * K)) / A_mag * M n * Real.exp (G_diag n / (2 * K)) := by
            rw [div_eq_mul_inv]; ring
  exact ⟨A_mag, hA_pos, hM_lim, hC_lim, hκ_lim⟩

/-! ### Part 4: One-Point Stiffness Uniqueness (Section 6.3) -/

private lemma one_point_stiffness_uniqueness_clause
    (M G : ℕ → ℝ) (c_b C_fld K₁ K₂ : ℝ)
    (hcb : 0 < c_b) (hCfld : 0 < C_fld) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (hM : ∀ n, 0 < M n)
    (hG : Tendsto G atTop atTop)
    (h1 : Tendsto (fun n => c_b⁻¹ * M n * Real.exp (G n / (2 * K₁))) atTop (nhds 1))
    (h2 : Tendsto (fun n => C_fld * M n * Real.exp (G n / (2 * K₂))) atTop (nhds 1)) :
    K₁ = K₂ := by
  have hratio : Tendsto (fun n => (C_fld * c_b) * Real.exp (G n * (1 / (2 * K₂) - 1 / (2 * K₁))))
      atTop (nhds (1 / 1)) := by
    have hd := h2.div h1 one_ne_zero
    refine hd.congr (fun n => ?_)
    have hMn : M n ≠ 0 := (hM n).ne'
    have hexp_sub : Real.exp (G n / (2 * K₂)) / Real.exp (G n / (2 * K₁)) =
        Real.exp (G n * (1 / (2 * K₂) - 1 / (2 * K₁))) := by
      rw [← Real.exp_sub]; congr 1; ring
    calc
      C_fld * M n * Real.exp (G n / (2 * K₂)) / (c_b⁻¹ * M n * Real.exp (G n / (2 * K₁)))
          = (C_fld / c_b⁻¹) * (M n / M n) * (Real.exp (G n / (2 * K₂)) / Real.exp (G n / (2 * K₁))) := by
            field_simp [hMn, hcb.ne', (Real.exp_pos _).ne']
      _ = (C_fld * c_b) * Real.exp (G n * (1 / (2 * K₂) - 1 / (2 * K₁))) := by
            rw [div_inv_eq_mul, div_self hMn, mul_one, hexp_sub]
  rw [div_one] at hratio
  have hlog : Tendsto (fun n => Real.log (C_fld * c_b) + G n * (1 / (2 * K₂) - 1 / (2 * K₁)))
      atTop (nhds 0) := by
    have hl := (Real.continuousAt_log one_ne_zero).tendsto.comp hratio
    rw [Real.log_one] at hl
    refine hl.congr (fun n => ?_)
    rw [Function.comp_apply, Real.log_mul (mul_pos hCfld hcb).ne' (Real.exp_pos _).ne', Real.log_exp]
  have hG_inv : Tendsto (fun n => (G n)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hG
  have hcoef : Tendsto (fun n =>
      (Real.log (C_fld * c_b) + G n * (1 / (2 * K₂) - 1 / (2 * K₁))) * (G n)⁻¹)
      atTop (nhds (0 * 0)) := hlog.mul hG_inv
  rw [mul_zero] at hcoef
  have hconst_lim : Tendsto (fun n => Real.log (C_fld * c_b) * (G n)⁻¹ + (1 / (2 * K₂) - 1 / (2 * K₁)))
      atTop (nhds (Real.log (C_fld * c_b) * 0 + (1 / (2 * K₂) - 1 / (2 * K₁)))) :=
    (hG_inv.const_mul (Real.log (C_fld * c_b))).add tendsto_const_nhds
  rw [mul_zero, zero_add] at hconst_lim
  have hcongr : Tendsto (fun n =>
      (Real.log (C_fld * c_b) + G n * (1 / (2 * K₂) - 1 / (2 * K₁))) * (G n)⁻¹)
      atTop (nhds (1 / (2 * K₂) - 1 / (2 * K₁))) := by
    refine hconst_lim.congr' ?_
    filter_upwards [hG.eventually (eventually_gt_atTop (0 : ℝ))] with n hn
    field_simp [hn.ne']
  have hdiff0 : 1 / (2 * K₂) - 1 / (2 * K₁) = 0 := tendsto_nhds_unique hcongr hcoef
  have heq : 1 / (2 * K₂) = 1 / (2 * K₁) := sub_eq_zero.mp hdiff0
  field_simp [hK₁.ne', hK₂.ne'] at heq
  linarith

/-! ### Main Theorem (`target9_villain_critical_matrix_and_low_temp_asymptotics`) -/

/-- **Target 9 (Section 6 Proposition 6.3, Section 6.3, Section 7 Eqs. 7.4--7.6 — Unconditional):**
Villain critical trajectory asymptotic, `2 × 2` matrix components for `P_DG ∈ (0, ∞)`
(eigen-identities, split-sum remainder bound, and convergent scalar recurrence product),
full-integer power-law assembly and normalization ratio `κ_n → 1`, and one-point stiffness uniqueness. -/
public theorem target9_villain_critical_matrix_and_low_temp_asymptotics :
    (∀ (x y : ℕ → ℝ) (C c₁ c₂ : ℝ) (j₀ : ℕ),
      0 ≤ C → 0 < c₁ → c₁ ≤ c₂ → 1 ≤ j₀ →
      Filter.Tendsto (fun j => x j - y j) Filter.atTop (nhds 0) →
      (∀ j ≥ j₀, 0 < x j ∧ c₁ / (j : ℝ) ≤ y j ∧ y j ≤ c₂ / (j : ℝ)) →
      (∀ j ≥ j₀, |x (j + 1) - (x j - y j ^ 2)| ≤ C / (j : ℝ) ^ 3 ∧
        |y (j + 1) - (y j - x j * y j)| ≤ C / (j : ℝ) ^ 3) →
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ j ≥ j₀,
        |x j - y j| ≤ C' / (j : ℝ) ^ 2 ∧
        |y j - 1 / (j : ℝ)| ≤ C' * Real.log ((j + 2 : ℕ) : ℝ) / (j : ℝ) ^ 2) ∧
    ((critStepMatrix critUnstableVec = critUnstableVec ∧
      critStepMatrix critStableVec = (-2 * critStableVec.1, -2 * critStableVec.2) ∧
      critProj critUnstableVec = 1 ∧ critProj critStableVec = 0 ∧
      ∀ (v : ℝ × ℝ) (t : ℝ),
        critProj (v.1 + t * (critStepMatrix v).1, v.2 + t * (critStepMatrix v).2) =
          (1 + t) * critProj v) ∧
      (∀ (r V : ℕ → ℝ) (θ₂ α C : ℝ) (j₁ : ℕ),
        0 ≤ θ₂ → θ₂ < α → α < 1 → 0 ≤ C → 1 ≤ j₁ →
        (∀ i ≥ j₁, 0 ≤ r i ∧ 0 < V i ∧ V i ≤ α⁻¹ * V (i + 1)) →
        Filter.Tendsto V Filter.atTop Filter.atTop →
        (∀ i ≥ j₁, r (i + 1) ≤ θ₂ * r i + C * (i : ℝ)⁻¹ * V i) →
        ∃ C' : ℝ, 0 ≤ C' ∧ ∀ j ≥ 2 * j₁, r j ≤ C' * V j / (j : ℝ)) ∧
      (∀ (ξ e : ℕ → ℝ) (C : ℝ) (j₁ : ℕ),
        0 ≤ C → 2 ≤ j₁ →
        (∀ j ≥ j₁, 0 < ξ j ∧ ξ (j + 1) = (1 + 1 / (j : ℝ) + e j) * ξ j ∧
          |e j| ≤ C * Real.log ((j + 2 : ℕ) : ℝ) / (j : ℝ) ^ 2) →
        ∃ P_DG : ℝ, 0 < P_DG ∧
          Filter.Tendsto (fun j : ℕ => ξ j / (j : ℝ)) Filter.atTop (nhds P_DG))) ∧
    (∀ (M C_corr G_diag : ℕ → ℝ) (K c₀ c_shape C_m θ_m : ℝ) (D_s L_s : ℕ),
      0 < K → 0 < c_shape → 0 ≤ C_m → 0 ≤ θ_m → θ_m < 1 → 1 ≤ D_s → 2 ≤ L_s →
      (∀ n, 1 ≤ n → 0 < M n) →
      (∀ j : ℕ, |Real.log (M (D_s * L_s ^ (j + 1))) - Real.log (M (D_s * L_s ^ j)) +
        (spinExponent K / 2) * Real.log (L_s : ℝ)| ≤ C_m * θ_m ^ j) →
      (∀ (u v : ℕ → ℕ) (d : ℝ), 0 < d → (∀ k, 1 ≤ u k ∧ 1 ≤ v k) →
        Filter.Tendsto u Filter.atTop Filter.atTop →
        Filter.Tendsto (fun k => (v k : ℝ) / (u k : ℝ)) Filter.atTop (nhds d) →
        Filter.Tendsto (fun k => M (v k) / M (u k)) Filter.atTop (nhds (d ^ (-(spinExponent K / 2))))) →
      Filter.Tendsto (fun r : ℕ => C_corr r / (M r) ^ 2) Filter.atTop (nhds c_shape) →
      Filter.Tendsto (fun n : ℕ => G_diag n - (1 / (2 * Real.pi)) * Real.log (n : ℝ))
        Filter.atTop (nhds c₀) →
      ∃ A_mag : ℝ, 0 < A_mag ∧
        Filter.Tendsto (fun n : ℕ => M n / (n : ℝ) ^ (-(spinExponent K / 2))) Filter.atTop (nhds A_mag) ∧
        Filter.Tendsto (fun r : ℕ => C_corr r / (r : ℝ) ^ (-(spinExponent K))) Filter.atTop
          (nhds (c_shape * A_mag ^ 2)) ∧
        Filter.Tendsto
          (fun n : ℕ => (Real.exp (-c₀ / (2 * K)) / A_mag) * M n * Real.exp (G_diag n / (2 * K)))
          Filter.atTop (nhds 1)) ∧
    (∀ (M G : ℕ → ℝ) (c_b C_fld K₁ K₂ : ℝ),
      0 < c_b → 0 < C_fld → 0 < K₁ → 0 < K₂ → (∀ n, 0 < M n) →
      Filter.Tendsto G Filter.atTop Filter.atTop →
      Filter.Tendsto (fun n => c_b⁻¹ * M n * Real.exp (G n / (2 * K₁))) Filter.atTop (nhds 1) →
      Filter.Tendsto (fun n => C_fld * M n * Real.exp (G n / (2 * K₂))) Filter.atTop (nhds 1) →
      K₁ = K₂) :=
  ⟨fun x y C c₁ c₂ j₀ hC hc₁ hc12 hj₀ hd hxy hrec =>
     villain_critical_trajectory_clause x y C c₁ c₂ j₀ hC hc₁ hc12 hj₀ hd hxy hrec,
   ⟨crit_matrix_eigen_clause,
    fun r V θ₂ α C j₁ hθ0 hθα hα1 hC hj₁ hV hV_top hrec =>
      split_sum_remainder_clause r V θ₂ α C j₁ hθ0 hθα hα1 hC hj₁ hV hV_top hrec,
    fun ξ e C j₁ hC hj₁ hξ => infinite_product_P_DG_clause ξ e C j₁ hC hj₁ hξ⟩,
   fun M C_corr G_diag K c₀ c_shape C_m θ_m D_s L_s hK hc_shape hCm hθ0 hθ1 hDs hLs hM_pos
       hM_geom hM_ratio hC_shape hG_diag =>
     power_law_assembly_general M C_corr G_diag K c₀ c_shape C_m θ_m D_s L_s hK hc_shape
       hCm hθ0 hθ1 hDs hLs hM_pos hM_geom hM_ratio hC_shape hG_diag,
   fun M G c_b C_fld K₁ K₂ hcb hCfld hK₁ hK₂ hM hG h1 h2 =>
     one_point_stiffness_uniqueness_clause M G c_b C_fld K₁ K₂ hcb hCfld hK₁ hK₂ hM hG h1 h2⟩

end NelsonKosterlitzXY
