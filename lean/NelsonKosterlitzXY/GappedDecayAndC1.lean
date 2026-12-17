-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NelsonKosterlitzXY.Core
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Target 4 — Gapped Exponential Decay and Balanced Cauchy-Window `C¹` Regularity

Proves `target4_gapped_decay_and_c1_regularity`:
1. One-row gapped exponential decay and torus convolution (Theorem 4.2, Eqs. 4.1, 4.3);
2. Super-exponential telescoping of `|u_∞^(k)|` along `s_k = L^k s_0`;
3. Balanced Cauchy-window `C¹` regularity theorem (Theorem 4.3, Eqs. 4.5--4.6);
4. Differentiating integrated strict increase `Υ'(b) ≥ Υ(b)² / b² > 0` (Eq. 4.4).
-/

@[expose] public section

namespace NelsonKosterlitzXY

open scoped Topology
open Filter

/-! ### Clause 1: One-row gapped exponential decay and torus convolution -/

private lemma gapped_decay_and_torus_conv
    (θ' θ'' C_g ρ : ℝ)
    (hθ'0 : 0 ≤ θ') (hθ'lt : θ' < θ'') (hθ''1 : θ'' < 1)
    (hCg : 0 ≤ C_g) (hρ : 0 < ρ)
    (hsmall : C_g * (2 * ρ) / (1 - θ') ≤ 1 / 2) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧
      ∀ (u B B_tor : ℕ → ℝ),
        |u 0| ≤ ρ → 0 ≤ B 0 → B 0 ≤ ρ → 0 ≤ B_tor 0 → B_tor 0 ≤ ρ →
        (∀ j, 0 ≤ B (j + 1) ∧ B (j + 1) ≤ θ' * B j) →
        (∀ j, |u (j + 1) - u j| ≤ C_g * (|u j| + B j) * B j) →
        (∀ j, 0 ≤ B_tor (j + 1) ∧ B_tor (j + 1) ≤ θ' * B_tor j + C_g * (|u j| + B j) * B j) →
        ∃ u_inf : ℝ, Filter.Tendsto u Filter.atTop (nhds u_inf) ∧
          ∀ j : ℕ, |u j - u_inf| + B j + B_tor j ≤ C_K * θ'' ^ j := by
  have h1mθ' : 0 < 1 - θ' := by linarith
  have hθ''mθ' : 0 < θ'' - θ' := by linarith
  have hθ'1 : θ' < 1 := by linarith
  have hθ''0 : 0 ≤ θ'' := by linarith
  have hCgρ : C_g * ρ ≤ (1 / 4) * (1 - θ') := by
    have hmul : C_g * (2 * ρ) ≤ (1 / 2) * (1 - θ') := (div_le_iff₀ h1mθ').mp hsmall
    linarith
  let A : ℝ := (3 / 4) * ρ * (1 - θ')
  have hA0 : 0 ≤ A := by positivity
  let M_tor : ℝ := ρ + A / (θ'' - θ')
  have hM_tor0 : 0 ≤ M_tor := by positivity
  refine ⟨(3 / 4) * ρ + ρ + M_tor, by positivity, ?_⟩
  intro u B B_tor hu0 hB0_nonneg hB0 hBtor0_nonneg hBtor0 hB_step hu_step hBtor_step
  have hB_bounds : ∀ j, 0 ≤ B j ∧ B j ≤ ρ * θ' ^ j := by
    intro j
    induction j with
    | zero =>
        simpa using And.intro hB0_nonneg hB0
    | succ j ih =>
        refine ⟨(hB_step j).1, ?_⟩
        calc
          B (j + 1) ≤ θ' * B j := (hB_step j).2
          _ ≤ θ' * (ρ * θ' ^ j) := mul_le_mul_of_nonneg_left ih.2 hθ'0
          _ = ρ * θ' ^ (j + 1) := by rw [pow_succ]; ring
  have hθ'_pow_le1 : ∀ j, θ' ^ j ≤ 1 := fun j => pow_le_one₀ hθ'0 (le_of_lt hθ'1)
  have hu_bound : ∀ j, |u j| ≤ ρ + (3 / 4) * ρ * (1 - θ' ^ j) := by
    intro j
    induction j with
    | zero =>
        simpa using hu0
    | succ j ih =>
        have hpow0 : 0 ≤ θ' ^ j := pow_nonneg hθ'0 j
        have huj_le : |u j| ≤ 2 * ρ := by nlinarith
        have hBj_le : B j ≤ ρ := by
          calc
            B j ≤ ρ * θ' ^ j := (hB_bounds j).2
            _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left (hθ'_pow_le1 j) (le_of_lt hρ)
            _ = ρ := mul_one ρ
        have hstep_j : |u (j + 1) - u j| ≤ A * θ' ^ j := by
          calc
            |u (j + 1) - u j| ≤ C_g * (|u j| + B j) * B j := hu_step j
            _ ≤ C_g * (2 * ρ + ρ) * (ρ * θ' ^ j) := by
                have h1 : 0 ≤ C_g * (|u j| + B j) := by
                  have := (hB_bounds j).1
                  positivity
                have h2 : C_g * (|u j| + B j) ≤ C_g * (2 * ρ + ρ) := by
                  exact mul_le_mul_of_nonneg_left (by linarith) hCg
                exact mul_le_mul h2 (hB_bounds j).2 (hB_bounds j).1 (by positivity)
            _ = 3 * ρ * (C_g * ρ) * θ' ^ j := by ring
            _ ≤ 3 * ρ * ((1 / 4) * (1 - θ')) * θ' ^ j := by
                have h3 : 0 ≤ 3 * ρ := by positivity
                exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCgρ h3) hpow0
            _ = A * θ' ^ j := by simp only [A]; ring
        have htri : |u (j + 1)| ≤ |u j| + |u (j + 1) - u j| := by
          have := abs_add_le (u j) (u (j + 1) - u j)
          simpa [add_sub_cancel] using this
        have hpow_succ : θ' ^ (j + 1) = θ' * θ' ^ j := by rw [pow_succ']
        have hA_eq : A * θ' ^ j = (3 / 4) * ρ * (θ' ^ j - θ' ^ (j + 1)) := by
          simp only [A]
          rw [hpow_succ]
          ring
        linarith
  have hstep_all : ∀ j, C_g * (|u j| + B j) * B j ≤ A * θ' ^ j := by
    intro j
    have hpow0 : 0 ≤ θ' ^ j := pow_nonneg hθ'0 j
    have huj_le : |u j| ≤ 2 * ρ := by
      have := hu_bound j
      nlinarith
    have hBj_le : B j ≤ ρ := by
      calc
        B j ≤ ρ * θ' ^ j := (hB_bounds j).2
        _ ≤ ρ * 1 := mul_le_mul_of_nonneg_left (hθ'_pow_le1 j) (le_of_lt hρ)
        _ = ρ := mul_one ρ
    calc
      C_g * (|u j| + B j) * B j
        ≤ C_g * (2 * ρ + ρ) * (ρ * θ' ^ j) := by
            have h2 : C_g * (|u j| + B j) ≤ C_g * (2 * ρ + ρ) :=
              mul_le_mul_of_nonneg_left (by linarith) hCg
            exact mul_le_mul h2 (hB_bounds j).2 (hB_bounds j).1 (by positivity)
      _ = 3 * ρ * (C_g * ρ) * θ' ^ j := by ring
      _ ≤ 3 * ρ * ((1 / 4) * (1 - θ')) * θ' ^ j :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCgρ (by positivity)) hpow0
      _ = A * θ' ^ j := by simp only [A]; ring
  have hu_diff_tail : ∀ j m, |u j - u (j + m)| ≤ (3 / 4) * ρ * (θ' ^ j - θ' ^ (j + m)) := by
    intro j m
    induction m with
    | zero =>
        simp
    | succ m ih =>
        have htri : |u j - u (j + (m + 1))| ≤ |u j - u (j + m)| + |u (j + m + 1) - u (j + m)| := by
          have heq : u j - u (j + (m + 1)) = (u j - u (j + m)) - (u (j + m + 1) - u (j + m)) := by
            rw [← add_assoc]; ring
          rw [heq]
          exact abs_sub _ _
        have hstep_jm : |u (j + m + 1) - u (j + m)| ≤ A * θ' ^ (j + m) :=
          le_trans (hu_step (j + m)) (hstep_all (j + m))
        have hA_eq : A * θ' ^ (j + m) = (3 / 4) * ρ * (θ' ^ (j + m) - θ' ^ (j + (m + 1))) := by
          simp only [A]
          rw [← add_assoc, pow_succ]
          ring
        linarith
  have hu_diff_le : ∀ j m, j ≤ m → |u j - u m| ≤ (3 / 4) * ρ * θ' ^ j := by
    intro j m hjm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjm
    have h1 := hu_diff_tail j k
    have hpow0 : 0 ≤ θ' ^ (j + k) := pow_nonneg hθ'0 (j + k)
    nlinarith
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have htend : Tendsto (fun n : ℕ => (3 / 4) * ρ * θ' ^ n) atTop (nhds ((3 / 4) * ρ * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθ'0 hθ'1).const_mul ((3 / 4) * ρ)
    rw [mul_zero] at htend
    have hev := (Metric.tendsto_atTop.mp htend) ε hε
    rcases hev with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    rcases le_total m n with hmn | hnm
    · have h1 := hu_diff_le m n hmn
      have hpow_le : θ' ^ m ≤ θ' ^ N := pow_le_pow_of_le_one hθ'0 (le_of_lt hθ'1) hm
      have hN' : (3 / 4) * ρ * θ' ^ N < ε := by
        have := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
        exact this
      have hle : (3 / 4) * ρ * θ' ^ m ≤ (3 / 4) * ρ * θ' ^ N :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      linarith
    · rw [abs_sub_comm]
      have h1 := hu_diff_le n m hnm
      have hpow_le : θ' ^ n ≤ θ' ^ N := pow_le_pow_of_le_one hθ'0 (le_of_lt hθ'1) hn
      have hN' : (3 / 4) * ρ * θ' ^ N < ε := by
        have := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
        exact this
      have hle : (3 / 4) * ρ * θ' ^ n ≤ (3 / 4) * ρ * θ' ^ N :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      linarith
  obtain ⟨u_inf, hu_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hu_tail_lim : ∀ j, |u j - u_inf| ≤ (3 / 4) * ρ * θ' ^ j := by
    intro j
    have ht : Tendsto (fun m => |u j - u m|) atTop (nhds |u j - u_inf|) :=
      ((tendsto_const_nhds.sub hu_lim).abs)
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop j] with m hm
    exact hu_diff_le j m hm
  have hBtor_bound : ∀ j, B_tor j ≤ M_tor * θ'' ^ j := by
    intro j
    induction j with
    | zero =>
        simp only [pow_zero, mul_one, M_tor]
        have : 0 ≤ A / (θ'' - θ') := by positivity
        linarith
    | succ j ih =>
        have hstep1 : B_tor (j + 1) ≤ θ' * B_tor j + A * θ' ^ j := by
          have := (hBtor_step j).2
          have := hstep_all j
          linarith
        have hpow_le : θ' ^ j ≤ θ'' ^ j := pow_le_pow_left₀ hθ'0 (le_of_lt hθ'lt) j
        have hpow_nonneg : 0 ≤ θ'' ^ j := pow_nonneg hθ''0 j
        have hcoef : θ' * M_tor + A ≤ θ'' * M_tor := by
          have hdiv : (θ'' - θ') * (A / (θ'' - θ')) = A := mul_div_cancel₀ A (ne_of_gt hθ''mθ')
          simp only [M_tor]
          nlinarith
        calc
          B_tor (j + 1) ≤ θ' * (M_tor * θ'' ^ j) + A * θ'' ^ j := by
            have h1 := mul_le_mul_of_nonneg_left ih hθ'0
            have h2 := mul_le_mul_of_nonneg_left hpow_le hA0
            linarith
          _ = (θ' * M_tor + A) * θ'' ^ j := by ring
          _ ≤ (θ'' * M_tor) * θ'' ^ j := mul_le_mul_of_nonneg_right hcoef hpow_nonneg
          _ = M_tor * θ'' ^ (j + 1) := by rw [pow_succ]; ring
  refine ⟨u_inf, hu_lim, fun j => ?_⟩
  have hpow_le : θ' ^ j ≤ θ'' ^ j := pow_le_pow_left₀ hθ'0 (le_of_lt hθ'lt) j
  have h1 : |u j - u_inf| ≤ (3 / 4) * ρ * θ'' ^ j :=
    le_trans (hu_tail_lim j) (mul_le_mul_of_nonneg_left hpow_le (by positivity))
  have h2 : B j ≤ ρ * θ'' ^ j :=
    le_trans (hB_bounds j).2 (mul_le_mul_of_nonneg_left hpow_le (le_of_lt hρ))
  have h3 := hBtor_bound j
  linarith

/-! ### Clause 2: Super-exponential telescoping of `|u_∞^(k)|` -/

private lemma rpow_three_halves_ge_two {L : ℝ} (hL : 2 ≤ L) :
    (2 : ℝ) ≤ L ^ ((3 : ℝ) / 2) := by
  have hL0 : 0 ≤ L := by linarith
  have hpos : 0 ≤ L ^ ((3 : ℝ) / 2) := Real.rpow_nonneg hL0 _
  have hsq : (L ^ ((3 : ℝ) / 2)) ^ 2 = L ^ 3 := by
    rw [← Real.rpow_natCast (L ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hL0]
    norm_num
  have hL2 : (4 : ℝ) ≤ L ^ 2 := by nlinarith
  have hL3 : (4 : ℝ) ≤ L ^ 3 := by nlinarith
  nlinarith

private lemma superexp_telescoping
    (L s₀ C₄ c₂ : ℝ) (u_inf : ℕ → ℝ)
    (hL : 2 ≤ L) (hs₀ : 1 ≤ s₀) (hC₄ : 0 ≤ C₄) (hc₂ : 0 < c₂)
    (hlim : Filter.Tendsto u_inf Filter.atTop (nhds 0))
    (hdiff : ∀ k : ℕ, |u_inf (k + 1) - u_inf k| ≤ C₄ * Real.exp (-c₂ * (L ^ k * s₀) ^ ((3 : ℝ) / 2))) :
    ∃ C_K : ℝ, 0 ≤ C_K ∧
      ∀ k : ℕ, |u_inf k| ≤ C_K * Real.exp (-c₂ * (L ^ k * s₀) ^ ((3 : ℝ) / 2)) := by
  let r : ℝ := Real.exp (-c₂)
  have hr_pos : 0 < r := Real.exp_pos (-c₂)
  have hr_lt1 : r < 1 := by
    rw [show (1 : ℝ) = Real.exp 0 by simp]
    exact Real.exp_lt_exp.mpr (by linarith)
  have h1mr : 0 < 1 - r := by linarith
  let E : ℕ → ℝ := fun k => Real.exp (-c₂ * (L ^ k * s₀) ^ ((3 : ℝ) / 2))
  have hE_step : ∀ j : ℕ, E (j + 1) ≤ r * E j := by
    intro j
    have hL0 : 0 ≤ L := by linarith
    have hsj_ge1 : 1 ≤ L ^ j * s₀ := by
      have hpow1 : (1 : ℝ) ≤ L ^ j := one_le_pow₀ (by linarith)
      nlinarith
    have hsj_pow_ge1 : (1 : ℝ) ≤ (L ^ j * s₀) ^ ((3 : ℝ) / 2) := by
      simpa using Real.rpow_le_rpow (by norm_num) hsj_ge1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hsplit : (L ^ (j + 1) * s₀) ^ ((3 : ℝ) / 2) =
        L ^ ((3 : ℝ) / 2) * (L ^ j * s₀) ^ ((3 : ℝ) / 2) := by
      rw [pow_succ', mul_assoc, Real.mul_rpow hL0 (by linarith)]
    have hL32 : (2 : ℝ) ≤ L ^ ((3 : ℝ) / 2) := rpow_three_halves_ge_two hL
    have hexp_ge : (L ^ j * s₀) ^ ((3 : ℝ) / 2) + 1 ≤ (L ^ (j + 1) * s₀) ^ ((3 : ℝ) / 2) := by
      rw [hsplit]
      nlinarith
    simp only [E, r]
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hE_iter : ∀ k m : ℕ, E (k + m) ≤ r ^ m * E k := by
    intro k m
    induction m with
    | zero => simp
    | succ m ih =>
        calc
          E (k + (m + 1)) = E (k + m + 1) := by rw [add_assoc]
          _ ≤ r * E (k + m) := hE_step (k + m)
          _ ≤ r * (r ^ m * E k) := mul_le_mul_of_nonneg_left ih (le_of_lt hr_pos)
          _ = r ^ (m + 1) * E k := by rw [pow_succ']; ring
  refine ⟨C₄ / (1 - r), by positivity, fun k => ?_⟩
  have hE_pos : 0 ≤ E k := le_of_lt (Real.exp_pos _)
  have hpart : ∀ m : ℕ, |u_inf k - u_inf (k + m)| ≤ C₄ * E k * (1 - r ^ m) / (1 - r) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have htri : |u_inf k - u_inf (k + (m + 1))| ≤
            |u_inf k - u_inf (k + m)| + |u_inf (k + m + 1) - u_inf (k + m)| := by
          have heq : u_inf k - u_inf (k + (m + 1)) =
              (u_inf k - u_inf (k + m)) - (u_inf (k + m + 1) - u_inf (k + m)) := by
            rw [← add_assoc]; ring
          rw [heq]
          exact abs_sub _ _
        have hstep_m : |u_inf (k + m + 1) - u_inf (k + m)| ≤ C₄ * (r ^ m * E k) :=
          le_trans (hdiff (k + m)) (mul_le_mul_of_nonneg_left (hE_iter k m) hC₄)
        have halg : C₄ * E k * (1 - r ^ m) / (1 - r) + C₄ * (r ^ m * E k) =
            C₄ * E k * (1 - r ^ (m + 1)) / (1 - r) := by
          have hne : 1 - r ≠ 0 := ne_of_gt h1mr
          field_simp [hne]
          rw [pow_succ]
          ring
        linarith
  have hlim_shift : Tendsto (fun m : ℕ => u_inf (k + m)) atTop (nhds 0) :=
    hlim.comp (by simpa [add_comm] using tendsto_add_atTop_nat k)
  have hlim_abs : Tendsto (fun m : ℕ => |u_inf k - u_inf (k + m)|) atTop (nhds |u_inf k|) := by
    simpa [sub_zero] using (tendsto_const_nhds.sub hlim_shift).abs
  refine le_of_tendsto hlim_abs ?_
  refine Filter.Eventually.of_forall fun m => ?_
  calc
    |u_inf k - u_inf (k + m)| ≤ C₄ * E k * (1 - r ^ m) / (1 - r) := hpart m
    _ ≤ C₄ * E k * 1 / (1 - r) := by
        have hrm : 0 ≤ r ^ m := pow_nonneg (le_of_lt hr_pos) m
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₄ hE_pos))
          (le_of_lt h1mr)
    _ = C₄ / (1 - r) * E k := by ring

/-! ### Clause 3: Balanced Cauchy-window `C¹` regularity theorem -/

private lemma local_c2_diff_quot_bound
    (a Φ ψ : ℝ → ℝ) (b R M₂ ε : ℝ)
    (_hR : 0 < R) (hM₂ : 0 ≤ M₂) (_hε : 0 ≤ ε)
    (hΦ : ∀ b', |b' - b| ≤ R → HasDerivAt Φ (ψ b') b')
    (hψ : ∀ b', |b' - b| ≤ R → ∃ d₂ : ℝ, HasDerivAt ψ d₂ b' ∧ |d₂| ≤ M₂)
    (herr : ∀ b', |b' - b| ≤ R → |a b' - Φ b'| ≤ ε) :
    (∀ x y, |x - b| ≤ R → |y - b| ≤ R → |ψ y - ψ x| ≤ M₂ * |y - x|) ∧
    (∀ x h, |x - b| ≤ R → |x + h - b| ≤ R → h ≠ 0 →
      |(a (x + h) - a x) / h - ψ x| ≤ 2 * ε / |h| + M₂ * |h|) := by
  have hψ_lip : ∀ x y, |x - b| ≤ R → |y - b| ≤ R → |ψ y - ψ x| ≤ M₂ * |y - x| := by
    intro x y hx hy
    have hmem_iff : ∀ z, z ∈ Set.Icc (b - R) (b + R) ↔ |z - b| ≤ R := fun z => by
      rw [Set.mem_Icc, abs_sub_le_iff]
      constructor <;> intro h <;> constructor <;> linarith
    have hderiv_on : ∀ z ∈ Set.Icc (b - R) (b + R),
        ∃ d₂, HasDerivWithinAt ψ d₂ (Set.Icc (b - R) (b + R)) z ∧ ‖d₂‖ ≤ M₂ := by
      intro z hz
      obtain ⟨d₂, hd₂, hbd⟩ := hψ z ((hmem_iff z).mp hz)
      exact ⟨d₂, hd₂.hasDerivWithinAt, by simpa [Real.norm_eq_abs] using hbd⟩
    have hbound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := ψ) (f' := fun z => deriv ψ z) (s := Set.Icc (b - R) (b + R))
      (fun z hz => by
        obtain ⟨d₂, hd₂, _⟩ := hψ z ((hmem_iff z).mp hz)
        rw [hd₂.deriv]
        exact hd₂.hasDerivWithinAt)
      (fun z hz => by
        obtain ⟨d₂, hd₂, hbd⟩ := hψ z ((hmem_iff z).mp hz)
        rw [hd₂.deriv, Real.norm_eq_abs]
        exact hbd)
      (convex_Icc (b - R) (b + R))
      ((hmem_iff x).mpr hx) ((hmem_iff y).mpr hy)
    simpa [Real.norm_eq_abs] using hbound
  refine ⟨hψ_lip, fun x h hx hxh hh => ?_⟩
  let lo := min x (x + h)
  let hi := max x (x + h)
  have hsub : ∀ z ∈ Set.Icc lo hi, |z - b| ≤ R ∧ |z - x| ≤ |h| := by
    intro z hz
    rw [Set.mem_Icc] at hz
    have h1 : |z - b| ≤ R := by
      rw [abs_sub_le_iff] at hx hxh ⊢
      have hlo : b - R ≤ lo := le_min (by linarith) (by linarith)
      have hhi : hi ≤ b + R := max_le (by linarith) (by linarith)
      constructor <;> linarith
    have h2 : |z - x| ≤ |h| := by
      rw [abs_le]
      rcases le_or_gt 0 h with hh0 | hh0
      · have hlo : lo = x := min_eq_left (by linarith)
        have hhi : hi = x + h := max_eq_right (by linarith)
        rw [abs_of_nonneg hh0]
        rw [hlo, hhi] at hz
        constructor <;> linarith
      · have hlo : lo = x + h := min_eq_right (by linarith)
        have hhi : hi = x := max_eq_left (by linarith)
        rw [abs_of_neg hh0]
        rw [hlo, hhi] at hz
        constructor <;> linarith
    exact ⟨h1, h2⟩
  let F : ℝ → ℝ := fun z => Φ z - ψ x * z
  have hF_bound := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := fun z => ψ z - ψ x) (s := Set.Icc lo hi)
    (fun z hz => by
      have hdΦ := hΦ z (hsub z hz).1
      have hdlin : HasDerivAt (fun t => ψ x * t) (ψ x) z := by
        simpa using (hasDerivAt_id z).const_mul (ψ x)
      exact (hdΦ.sub hdlin).hasDerivWithinAt)
    (fun z hz => by
      rw [Real.norm_eq_abs]
      calc
        |ψ z - ψ x| ≤ M₂ * |z - x| := hψ_lip x z hx (hsub z hz).1
        _ ≤ M₂ * |h| := mul_le_mul_of_nonneg_left (hsub z hz).2 hM₂)
    (convex_Icc lo hi)
    (⟨min_le_left _ _, le_max_left _ _⟩)
    (⟨min_le_right _ _, le_max_right _ _⟩)
  have hF_diff : F (x + h) - F x = Φ (x + h) - Φ x - ψ x * h := by
    simp only [F]; ring
  have hΦ_lin : |Φ (x + h) - Φ x - ψ x * h| ≤ M₂ * |h| ^ 2 := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hF_diff, add_sub_cancel_left] at hF_bound
    calc
      |Φ (x + h) - Φ x - ψ x * h| ≤ M₂ * |h| * |h| := hF_bound
      _ = M₂ * |h| ^ 2 := by ring
  have ha_lin : |a (x + h) - a x - ψ x * h| ≤ 2 * ε + M₂ * |h| ^ 2 := by
    have heq : a (x + h) - a x - ψ x * h =
        (a (x + h) - Φ (x + h)) - (a x - Φ x) + (Φ (x + h) - Φ x - ψ x * h) := by ring
    rw [heq]
    have h1 := herr (x + h) hxh
    have h2 := herr x hx
    calc
      |(a (x + h) - Φ (x + h)) - (a x - Φ x) + (Φ (x + h) - Φ x - ψ x * h)|
        ≤ |(a (x + h) - Φ (x + h)) - (a x - Φ x)| + |Φ (x + h) - Φ x - ψ x * h| := abs_add_le _ _
      _ ≤ (|a (x + h) - Φ (x + h)| + |a x - Φ x|) + M₂ * |h| ^ 2 :=
            add_le_add (abs_sub _ _) hΦ_lin
      _ ≤ 2 * ε + M₂ * |h| ^ 2 := by linarith
  have hdiv_eq : |(a (x + h) - a x) / h - ψ x| = |a (x + h) - a x - ψ x * h| / |h| := by
    rw [← abs_div]
    congr 1
    field_simp [hh]
  rw [hdiv_eq]
  have hh_pos : 0 < |h| := abs_pos.mpr hh
  calc
    |a (x + h) - a x - ψ x * h| / |h|
      ≤ (2 * ε + M₂ * |h| ^ 2) / |h| := div_le_div_of_nonneg_right ha_lin (le_of_lt hh_pos)
    _ = 2 * ε / |h| + M₂ * |h| := by
        field_simp [ne_of_gt hh_pos]

private lemma poly_mul_stretched_exp_le
    {c s : ℝ} (hc : 0 < c) (hs : 1 ≤ s) (m : ℕ) :
    s ^ m * Real.exp (-c * s ^ ((3 : ℝ) / 2)) ≤
      ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp (-(c / 2) * s ^ ((3 : ℝ) / 2)) := by
  have hs0 : 0 ≤ s := by linarith
  have hs_le : s ≤ s ^ ((3 : ℝ) / 2) := by
    calc
      s = s ^ (1 : ℝ) := (Real.rpow_one s).symm
      _ ≤ s ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow_of_exponent_le hs (by norm_num)
  have hsm_le : s ^ m ≤ (s ^ ((3 : ℝ) / 2)) ^ m := pow_le_pow_left₀ hs0 hs_le m
  let y : ℝ := (c / 2) * s ^ ((3 : ℝ) / 2)
  have hy : 0 ≤ y := by
    have := Real.rpow_nonneg hs0 ((3 : ℝ) / 2)
    positivity
  have hexp_dom : y ^ m / (m.factorial : ℝ) ≤ Real.exp y :=
    Real.pow_div_factorial_le_exp y hy m
  have hfact_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hc2_pos : 0 < (c / 2) ^ m := pow_pos (by linarith) m
  have hspow_dom : (s ^ ((3 : ℝ) / 2)) ^ m ≤
      ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp y := by
    have hmul : y ^ m ≤ (m.factorial : ℝ) * Real.exp y := by
      have := (div_le_iff₀ hfact_pos).mp hexp_dom
      linarith
    have hy_eq : y ^ m = (c / 2) ^ m * (s ^ ((3 : ℝ) / 2)) ^ m := by
      simp only [y, mul_pow]
    rw [hy_eq] at hmul
    have hdiv := (le_div_iff₀' hc2_pos).mpr hmul
    calc
      (s ^ ((3 : ℝ) / 2)) ^ m ≤ (m.factorial : ℝ) * Real.exp y / (c / 2) ^ m := hdiv
      _ = ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp y := by ring
  calc
    s ^ m * Real.exp (-c * s ^ ((3 : ℝ) / 2))
      ≤ ((m.factorial : ℝ) / (c / 2) ^ m * Real.exp y) * Real.exp (-c * s ^ ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right (le_trans hsm_le hspow_dom) (le_of_lt (Real.exp_pos _))
    _ = ((m.factorial : ℝ) / (c / 2) ^ m) * (Real.exp y * Real.exp (-c * s ^ ((3 : ℝ) / 2))) := by
        ring
    _ = ((m.factorial : ℝ) / (c / 2) ^ m) * Real.exp (-(c / 2) * s ^ ((3 : ℝ) / 2)) := by
        rw [← Real.exp_add]
        congr 2
        simp only [y]
        ring

private lemma tendsto_poly_mul_stretched_exp_zero
    {L_g s₀ c : ℝ} (hL : 2 ≤ L_g) (hs₀ : 1 ≤ s₀) (hc : 0 < c) (m : ℕ) :
    Tendsto
      (fun k : ℕ => (L_g ^ k * s₀) ^ m * Real.exp (-c * (L_g ^ k * s₀) ^ ((3 : ℝ) / 2)))
      atTop (nhds 0) := by
  let C_dom : ℝ := (m.factorial : ℝ) / (c / 2) ^ m
  let r : ℝ := Real.exp (-(c / 2))
  have hr0 : 0 ≤ r := le_of_lt (Real.exp_pos _)
  have hr1 : r < 1 := by
    rw [show (1 : ℝ) = Real.exp 0 by simp]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hupper : Tendsto (fun k : ℕ => C_dom * r ^ k) atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C_dom
  refine squeeze_zero (fun k => by
    have : 0 ≤ L_g ^ k * s₀ := by positivity
    positivity) (fun k => ?_) hupper
  have hsk_ge1 : 1 ≤ L_g ^ k * s₀ := by
    have hpow : (1 : ℝ) ≤ L_g ^ k := one_le_pow₀ (by linarith)
    nlinarith
  have hdom := poly_mul_stretched_exp_le hc hsk_ge1 m
  have hk_le_sk : (k : ℝ) ≤ (L_g ^ k * s₀) ^ ((3 : ℝ) / 2) := by
    have hk_le_2k : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      have hnat : k ≤ 2 ^ k := le_of_lt (Nat.lt_two_pow_self)
      exact_mod_cast hnat
    have h2k_le : (2 : ℝ) ^ k ≤ L_g ^ k := pow_le_pow_left₀ (by norm_num) hL k
    have hpow_le : L_g ^ k ≤ L_g ^ k * s₀ := by
      have : 0 ≤ L_g ^ k := by positivity
      nlinarith
    have hsk_le : L_g ^ k * s₀ ≤ (L_g ^ k * s₀) ^ ((3 : ℝ) / 2) := by
      calc
        L_g ^ k * s₀ = (L_g ^ k * s₀) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (L_g ^ k * s₀) ^ ((3 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le hsk_ge1 (by norm_num)
    linarith
  have hexp_le : Real.exp (-(c / 2) * (L_g ^ k * s₀) ^ ((3 : ℝ) / 2)) ≤ r ^ k := by
    simp only [r, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith
  exact le_trans hdom (mul_le_mul_of_nonneg_left hexp_le (by positivity))

private lemma balanced_cauchy_window_hasDerivAt
    (L_g s₀ c_R₀ C₂ C_star c_star M_unif r : ℝ) (K₀ : ℕ)
    (a : ℝ → ℝ) (b ψ_val : ℝ)
    (hL : 2 ≤ L_g) (hs₀ : 1 ≤ s₀) (hcR : 0 < c_R₀) (hC₂ : 0 ≤ C₂) (hCstar : 0 ≤ C_star)
    (hcstar : 0 < c_star) (hM_unif0 : 0 ≤ M_unif) (hr0 : 0 ≤ r) (hr1 : r < 1)
    (Φk ψk : ℕ → ℝ → ℝ)
    (hspec : ∀ k : ℕ,
      let s := L_g ^ k * s₀
      let R := (1 / 2) * c_R₀ * s ^ (-2 : ℤ)
      (∀ b', |b' - b| ≤ R → HasDerivAt (Φk k) (ψk k b') b') ∧
      (∀ b', |b' - b| ≤ R → ∃ d₂ : ℝ, HasDerivAt (ψk k) d₂ b' ∧ |d₂| ≤ C₂ * s ^ 4) ∧
      (∀ b', |b' - b| ≤ R → |a b' - Φk k b'| ≤ C_star * Real.exp (-c_star * s ^ ((3 : ℝ) / 2))))
    (hunif : ∀ k ≥ K₀, |ψk k b - ψ_val| ≤ (M_unif / (1 - r)) * r ^ k) :
    HasDerivAt a ψ_val b := by
  let s : ℕ → ℝ := fun k => L_g ^ k * s₀
  let R : ℕ → ℝ := fun k => (1 / 2) * c_R₀ * (s k) ^ (-2 : ℤ)
  let M₂ : ℕ → ℝ := fun k => C₂ * (s k) ^ 4
  let εs : ℕ → ℝ := fun k => C_star * Real.exp (-c_star * (s k) ^ ((3 : ℝ) / 2))
  have hs_ge1 : ∀ k, 1 ≤ s k := fun k => by
    have hpow : (1 : ℝ) ≤ L_g ^ k := one_le_pow₀ (by linarith)
    simp only [s]; nlinarith
  have hs_pos : ∀ k, 0 < s k := fun k => lt_of_lt_of_le zero_lt_one (hs_ge1 k)
  have hs_succ : ∀ k, s (k + 1) = L_g * s k := fun k => by
    simp only [s, pow_succ']; ring
  have hR_eq : ∀ k, R k = (1 / 2) * c_R₀ / (s k) ^ 2 := fun k => by
    simp only [R, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  have hR_pos : ∀ k, 0 < R k := fun k => by
    rw [hR_eq]; have := hs_pos k; positivity
  have h1mr : 0 < 1 - r := by linarith
  have hLg_pos0 : 0 < L_g := by linarith
  have hC2_1_pos : 0 < C₂ + 1 := by linarith
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let u : ℕ → ℝ := fun k => min (R k) (ε / (3 * (C₂ + 1) * (s k) ^ 4))
  have hu_pos : ∀ k, 0 < u k := fun k => by
    have := hR_pos k; have := hs_pos k; exact lt_min ‹_› (by positivity)
  have hu_tend_zero : Tendsto u atTop (nhds 0) := by
    have hs_inv : Tendsto (fun k : ℕ => (ε / (3 * (C₂ + 1))) * (L_g⁻¹) ^ k) atTop (nhds 0) := by
      have hLi0 : 0 ≤ L_g⁻¹ := by positivity
      have hLi1 : L_g⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hLi0 hLi1).const_mul
        (ε / (3 * (C₂ + 1)))
    refine squeeze_zero (fun k => le_of_lt (hu_pos k)) (fun k => ?_) hs_inv
    calc
      u k ≤ ε / (3 * (C₂ + 1) * (s k) ^ 4) := min_le_right _ _
      _ ≤ ε / (3 * (C₂ + 1) * L_g ^ k) := by
          have hpow : L_g ^ k ≤ (s k) ^ 4 := by
            have hLg0 : 0 ≤ L_g ^ k := pow_nonneg (le_of_lt hLg_pos0) k
            have h1 : L_g ^ k ≤ s k := by simp only [s]; nlinarith only [hLg0, hs₀]
            have hge := hs_ge1 k
            have hsq : s k ≤ (s k) ^ 2 := by nlinarith only [hge]
            have h2 : s k ≤ (s k) ^ 4 := by nlinarith only [hge, hsq]
            linarith only [h1, h2]
          exact div_le_div_of_nonneg_left (le_of_lt hε) (by positivity)
            (mul_le_mul_of_nonneg_left hpow (by positivity))
      _ = (ε / (3 * (C₂ + 1))) * (L_g⁻¹) ^ k := by
          rw [inv_pow]
          field_simp [ne_of_gt (pow_pos hLg_pos0 k)]
  have ht_unif : Tendsto (fun k : ℕ => (M_unif / (1 - r)) * r ^ k) atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (M_unif / (1 - r))
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht_unif) (ε / 3) (by linarith)
  have ht_s4 : Tendsto (fun k : ℕ => (s k) ^ 4 * Real.exp (-c_star * (s k) ^ ((3 : ℝ) / 2)))
      atTop (nhds 0) :=
    tendsto_poly_mul_stretched_exp_zero hL hs₀ hcstar 4
  let thresh : ℝ := min (c_R₀ / (2 * L_g ^ 2)) (ε / (3 * (C₂ + 1) * L_g ^ 4))
  have hthresh_pos : 0 < thresh := lt_min (by positivity) (by positivity)
  have hgap_ex : ∃ N₂ : ℕ, ∀ k ≥ N₂, 6 * εs k / ε < u (k + 1) := by
    by_cases hCs0 : C_star = 0
    · refine ⟨0, fun k _ => ?_⟩
      simp only [εs, hCs0, zero_mul, mul_zero, zero_div]
      exact hu_pos (k + 1)
    · have hCs_pos : 0 < C_star := lt_of_le_of_ne hCstar (Ne.symm hCs0)
      have hgoal_pos : 0 < ε * thresh / (6 * C_star) := by positivity
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp ht_s4) (ε * thresh / (6 * C_star)) hgoal_pos
      refine ⟨N₂, fun k hk => ?_⟩
      have hlt := hN₂ k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := hs_pos k; positivity)] at hlt
      have hmul : 6 * εs k / ε < thresh / (s k) ^ 4 := by
        have hsp4 : 0 < (s k) ^ 4 := pow_pos (hs_pos k) 4
        have h1 : (s k) ^ 4 * Real.exp (-c_star * (s k) ^ ((3 : ℝ) / 2)) * (6 * C_star) < ε * thresh :=
          (lt_div_iff₀ (by positivity : 0 < 6 * C_star)).mp hlt
        rw [div_lt_div_iff₀ hε hsp4]
        simp only [εs]
        linarith
      have hthresh_le : thresh / (s k) ^ 4 ≤ u (k + 1) := by
        have hsk1 := hs_ge1 k
        have hsp4 : 0 < (s k) ^ 4 := pow_pos (hs_pos k) 4
        have hsq_le4 : (s k) ^ 2 ≤ (s k) ^ 4 := by
          have h1 : 1 ≤ (s k) ^ 2 := by nlinarith only [hsk1]
          nlinarith only [h1]
        apply le_min
        · rw [hR_eq, hs_succ]
          calc
            thresh / (s k) ^ 4 ≤ (c_R₀ / (2 * L_g ^ 2)) / (s k) ^ 4 :=
              div_le_div_of_nonneg_right (min_le_left _ _) (le_of_lt hsp4)
            _ ≤ (c_R₀ / (2 * L_g ^ 2)) / (s k) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hsq_le4
            _ = (1 / 2) * c_R₀ / (L_g * s k) ^ 2 := by
              field_simp [ne_of_gt (hs_pos k), ne_of_gt hLg_pos0]
        · rw [hs_succ]
          calc
            thresh / (s k) ^ 4 ≤ (ε / (3 * (C₂ + 1) * L_g ^ 4)) / (s k) ^ 4 :=
              div_le_div_of_nonneg_right (min_le_right _ _) (le_of_lt hsp4)
            _ = ε / (3 * (C₂ + 1) * (L_g * s k) ^ 4) := by
              field_simp [ne_of_gt (hs_pos k), ne_of_gt hLg_pos0]
      exact lt_of_lt_of_le hmul hthresh_le
  obtain ⟨N₂, hN₂⟩ := hgap_ex
  let K₁ := max K₀ (max N₁ N₂)
  refine ⟨u K₁, hu_pos K₁, fun t ht_ne ht_dist => ?_⟩
  rw [Set.mem_compl_iff, Set.mem_singleton_iff] at ht_ne
  rw [Real.dist_eq, sub_zero] at ht_dist
  have ht_pos : 0 < |t| := abs_pos.mpr ht_ne
  have hex_below : ∃ m : ℕ, u (K₁ + m) < |t| := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hu_tend_zero) |t| ht_pos
    refine ⟨N, ?_⟩
    have hlt := hN (K₁ + N) (Nat.le_add_left N K₁)
    rw [Real.dist_eq, sub_zero, abs_of_pos (hu_pos _)] at hlt
    exact hlt
  classical
  let m := Nat.find hex_below
  have hm_spec : u (K₁ + m) < |t| := Nat.find_spec hex_below
  have hm_ne0 : m ≠ 0 := by
    intro hm0; rw [hm0, add_zero] at hm_spec; linarith
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm_ne0
  let k := K₁ + j
  have hk_K₁ : K₁ ≤ k := Nat.le_add_right K₁ j
  have hk_K₀ : K₀ ≤ k := le_trans (le_max_left _ _) hk_K₁
  have hk_N1 : N₁ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk_K₁
  have hk_N2 : N₂ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk_K₁
  have ht_gt_uk1 : u (k + 1) < |t| := by
    have : K₁ + m = k + 1 := by simp only [k, hj]; omega
    rwa [← this]
  have ht_le_uk : |t| ≤ u k := le_of_not_gt (Nat.find_min hex_below (by omega))
  have ht_le_Rk : |t| ≤ R k := le_trans ht_le_uk (min_le_left _ _)
  have ht_le_M : |t| ≤ ε / (3 * (C₂ + 1) * (s k) ^ 4) := le_trans ht_le_uk (min_le_right _ _)
  have hloc := (local_c2_diff_quot_bound a (Φk k) (ψk k)
    b (R k) (M₂ k) (εs k) (hR_pos k) (by have := hs_pos k; positivity)
    (by positivity) (hspec k).1 (hspec k).2.1 (hspec k).2.2).2
    b t (by simp [le_of_lt (hR_pos k)]) (by simpa [add_sub_cancel_left] using ht_le_Rk) ht_ne
  have hterm1 : 2 * εs k / |t| < ε / 3 := by
    have h6 : 6 * εs k / ε < |t| := lt_trans (hN₂ k hk_N2) ht_gt_uk1
    have hmul : 6 * εs k < |t| * ε := (div_lt_iff₀ hε).mp h6
    rw [div_lt_div_iff₀ ht_pos (by norm_num : (0 : ℝ) < 3)]
    linarith
  have hterm2 : M₂ k * |t| ≤ ε / 3 := by
    have hsp4 : 0 < (s k) ^ 4 := pow_pos (hs_pos k) 4
    have h1 : (C₂ + 1) * (s k) ^ 4 * |t| ≤ ε / 3 := by
      have hden : 0 < 3 * (C₂ + 1) * (s k) ^ 4 := mul_pos (mul_pos (by norm_num) hC2_1_pos) hsp4
      have hle := (le_div_iff₀ hden).mp ht_le_M
      linarith only [hle]
    have h2 : M₂ k * |t| ≤ (C₂ + 1) * (s k) ^ 4 * |t| := by
      simp only [M₂]
      have hnonneg : 0 ≤ (s k) ^ 4 * |t| := mul_nonneg (le_of_lt hsp4) (le_of_lt ht_pos)
      calc
        C₂ * (s k) ^ 4 * |t| = C₂ * ((s k) ^ 4 * |t|) := by ring
        _ ≤ (C₂ + 1) * ((s k) ^ 4 * |t|) := mul_le_mul_of_nonneg_right (by linarith only) hnonneg
        _ = (C₂ + 1) * (s k) ^ 4 * |t| := by ring
    linarith only [h1, h2]
  have hterm3 : |ψk k b - ψ_val| < ε / 3 := by
    have h1 := hunif k hk_K₀
    have h2 := hN₁ k hk_N1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    linarith
  rw [Real.dist_eq, smul_eq_mul, inv_mul_eq_div]
  have htri : |(a (b + t) - a b) / t - ψ_val| ≤
      |(a (b + t) - a b) / t - ψk k b| + |ψk k b - ψ_val| := by
    have heq : (a (b + t) - a b) / t - ψ_val =
        ((a (b + t) - a b) / t - ψk k b) + (ψk k b - ψ_val) := by ring
    rw [heq]
    exact abs_add_le _ _
  linarith only [htri, hloc, hterm1, hterm2, hterm3]

private lemma balanced_cauchy_window_c1
    (b₁ b₂ δ_nbhd L_g s₀ c_R₀ C₂ C_star c_star : ℝ) (a : ℝ → ℝ)
    (_hb₁₂ : b₁ < b₂) (_hδ : 0 < δ_nbhd) (hL : 2 ≤ L_g) (hs₀ : 1 ≤ s₀)
    (hcR : 0 < c_R₀) (hC₂ : 0 ≤ C₂) (hCstar : 0 ≤ C_star) (hcstar : 0 < c_star)
    (_hcont : ContinuousOn a (Set.Ioo (b₁ - δ_nbhd) (b₂ + δ_nbhd)))
    (happrox : ∀ (k : ℕ) (b : ℝ), b₁ ≤ b → b ≤ b₂ →
      let s : ℝ := L_g ^ k * s₀
      ∃ Φ ψ : ℝ → ℝ,
        (∀ b', |b' - b| ≤ (1 / 2) * c_R₀ * s ^ (-2 : ℤ) → HasDerivAt Φ (ψ b') b') ∧
        (∀ b', |b' - b| ≤ (1 / 2) * c_R₀ * s ^ (-2 : ℤ) →
          ∃ d₂ : ℝ, HasDerivAt ψ d₂ b' ∧ |d₂| ≤ C₂ * s ^ 4) ∧
        (∀ b', |b' - b| ≤ (1 / 2) * c_R₀ * s ^ (-2 : ℤ) →
          |a b' - Φ b'| ≤ C_star * Real.exp (-c_star * s ^ ((3 : ℝ) / 2)))) :
    ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Icc b₁ b₂) ∧
      ∀ b, b₁ ≤ b → b ≤ b₂ → HasDerivAt a (ψ b) b := by
  let s : ℕ → ℝ := fun k => L_g ^ k * s₀
  let R : ℕ → ℝ := fun k => (1 / 2) * c_R₀ * (s k) ^ (-2 : ℤ)
  let M₂ : ℕ → ℝ := fun k => C₂ * (s k) ^ 4
  let εs : ℕ → ℝ := fun k => C_star * Real.exp (-c_star * (s k) ^ ((3 : ℝ) / 2))
  let hstep : ℕ → ℝ := fun k => Real.exp (-(c_star / 2) * (s k) ^ ((3 : ℝ) / 2))
  have hs_ge1 : ∀ k, 1 ≤ s k := fun k => by
    have hpow : (1 : ℝ) ≤ L_g ^ k := one_le_pow₀ (by linarith)
    simp only [s]; nlinarith
  have hs_pos : ∀ k, 0 < s k := fun k => lt_of_lt_of_le zero_lt_one (hs_ge1 k)
  have hs_succ : ∀ k, s (k + 1) = L_g * s k := fun k => by
    simp only [s, pow_succ']; ring
  have hR_eq : ∀ k, R k = (1 / 2) * c_R₀ / (s k) ^ 2 := fun k => by
    simp only [R, zpow_neg, zpow_ofNat, div_eq_mul_inv]
  have hR_pos : ∀ k, 0 < R k := fun k => by
    rw [hR_eq]
    have := hs_pos k
    positivity
  have hR_anti : ∀ k, R (k + 1) ≤ R k := fun k => by
    rw [hR_eq, hR_eq, hs_succ]
    have hsp := hs_pos k
    have hle : s k ≤ L_g * s k := by nlinarith
    have hsq : (s k) ^ 2 ≤ (L_g * s k) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
  have hh_pos : ∀ k, 0 < hstep k := fun k => Real.exp_pos _
  -- Choose canonical Φ, ψ and derivative evaluations g at every (k, b) for b ∈ [b₁, b₂]
  obtain ⟨Φch, ψch, hch_spec⟩ :
      ∃ (Φch ψch : ℕ → ∀ b : ℝ, b₁ ≤ b → b ≤ b₂ → ℝ → ℝ),
        ∀ k b (h1 : b₁ ≤ b) (h2 : b ≤ b₂),
          (∀ b', |b' - b| ≤ R k → HasDerivAt (Φch k b h1 h2) (ψch k b h1 h2 b') b') ∧
          (∀ b', |b' - b| ≤ R k → ∃ d₂ : ℝ, HasDerivAt (ψch k b h1 h2) d₂ b' ∧ |d₂| ≤ M₂ k) ∧
          (∀ b', |b' - b| ≤ R k → |a b' - Φch k b h1 h2 b'| ≤ εs k) := by
    refine ⟨fun k b h1 h2 => (happrox k b h1 h2).choose,
      fun k b h1 h2 => (happrox k b h1 h2).choose_spec.choose,
      fun k b h1 h2 => (happrox k b h1 h2).choose_spec.choose_spec⟩
  obtain ⟨g, hg_eq⟩ :
      ∃ g : ℕ → ℝ → ℝ, ∀ k b (h1 : b₁ ≤ b) (h2 : b ≤ b₂), g k b = ψch k b h1 h2 b :=
    ⟨fun k b => if h : b₁ ≤ b ∧ b ≤ b₂ then ψch k b h.1 h.2 b else 0,
      fun k b h1 h2 => by simp [h1, h2]⟩
  -- Find K₀ so that hstep k ≤ R (k + 1) / 2 (hence also ≤ R k / 2) for all k ≥ K₀
  have htend_s2h : Tendsto (fun k : ℕ => (s k) ^ 2 * hstep k) atTop (nhds 0) :=
    tendsto_poly_mul_stretched_exp_zero hL hs₀ (by linarith : 0 < c_star / 2) 2
  have hK₀_ex : ∃ K₀ : ℕ, ∀ k ≥ K₀, hstep k ≤ R (k + 1) / 2 := by
    have hthr : 0 < c_R₀ / (4 * L_g ^ 2) := by positivity
    obtain ⟨K₀, hK₀⟩ := (Metric.tendsto_atTop.mp htend_s2h) (c_R₀ / (4 * L_g ^ 2)) hthr
    refine ⟨K₀, fun k hk => ?_⟩
    have hlt := hK₀ k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by have := hs_pos k; have := hh_pos k; positivity)] at hlt
    rw [hR_eq, hs_succ]
    have hsp := hs_pos k
    have hden_pos : 0 < (L_g * s k) ^ 2 := by positivity
    rw [div_div, le_div_iff₀ (by positivity : 0 < (L_g * s k) ^ 2 * 2)]
    have hmul : (s k) ^ 2 * hstep k * (4 * L_g ^ 2) ≤ c_R₀ := by
      have := (lt_div_iff₀ (by positivity : 0 < 4 * L_g ^ 2)).mp hlt
      linarith
    nlinarith
  obtain ⟨K₀, hK₀⟩ := hK₀_ex
  -- Uniform geometric bound on |g (k + 1) b - g k b| for k ≥ K₀
  let r : ℝ := Real.exp (-(c_star / 4))
  have hr0 : 0 ≤ r := le_of_lt (Real.exp_pos _)
  have hr1 : r < 1 := by
    rw [show (1 : ℝ) = Real.exp 0 by simp]
    exact Real.exp_lt_exp.mpr (by linarith)
  have h1mr : 0 < 1 - r := by linarith
  let C_dom4 : ℝ := ((Nat.factorial 4 : ℝ) / (c_star / 4) ^ 4)
  let M_unif : ℝ := 4 * C_star + C₂ * (1 + L_g ^ 4) * C_dom4
  have hM_unif0 : 0 ≤ M_unif := by positivity
  have hexp_le_rk : ∀ k : ℕ, Real.exp (-(c_star / 4) * (s k) ^ ((3 : ℝ) / 2)) ≤ r ^ k := by
    intro k
    have hk_le_sk : (k : ℝ) ≤ (s k) ^ ((3 : ℝ) / 2) := by
      have hk_le_2k : (k : ℝ) ≤ (2 : ℝ) ^ k := by
        have hnat : k ≤ 2 ^ k := le_of_lt Nat.lt_two_pow_self
        exact_mod_cast hnat
      have h2k_le : (2 : ℝ) ^ k ≤ L_g ^ k := pow_le_pow_left₀ (by norm_num) hL k
      have hpow_le : L_g ^ k ≤ s k := by
        simp only [s]
        have hLg_nonneg : 0 ≤ L_g ^ k := by positivity
        nlinarith
      have hsk_le : s k ≤ (s k) ^ ((3 : ℝ) / 2) := by
        calc
          s k = (s k) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (s k) ^ ((3 : ℝ) / 2) :=
            Real.rpow_le_rpow_of_exponent_le (hs_ge1 k) (by norm_num)
      linarith
    simp only [r, ← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hbound_terms : ∀ k : ℕ,
      2 * εs k / hstep k + M₂ k * hstep k ≤
        (2 * C_star + C₂ * C_dom4) * Real.exp (-(c_star / 4) * (s k) ^ ((3 : ℝ) / 2)) := by
    intro k
    have h1 : 2 * εs k / hstep k =
        2 * C_star * Real.exp (-(c_star / 2) * (s k) ^ ((3 : ℝ) / 2)) := by
      simp only [εs, hstep]
      rw [← mul_assoc, mul_div_assoc, ← Real.exp_sub]
      congr 2
      ring
    have h1_le : 2 * εs k / hstep k ≤
        2 * C_star * Real.exp (-(c_star / 4) * (s k) ^ ((3 : ℝ) / 2)) := by
      rw [h1]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have := Real.rpow_nonneg (le_of_lt (hs_pos k)) ((3 : ℝ) / 2)
      nlinarith
    have h2 : M₂ k * hstep k ≤
        C₂ * C_dom4 * Real.exp (-(c_star / 4) * (s k) ^ ((3 : ℝ) / 2)) := by
      have hdom := poly_mul_stretched_exp_le (by linarith : 0 < c_star / 2) (hs_ge1 k) 4
      have hhalf : (c_star / 2) / 2 = c_star / 4 := by ring
      rw [hhalf] at hdom
      simp only [M₂, hstep, C_dom4]
      calc
        C₂ * (s k) ^ 4 * Real.exp (-(c_star / 2) * (s k) ^ ((3 : ℝ) / 2))
          = C₂ * ((s k) ^ 4 * Real.exp (-(c_star / 2) * (s k) ^ ((3 : ℝ) / 2))) := by ring
        _ ≤ C₂ * ((Nat.factorial 4 : ℝ) / (c_star / 4) ^ 4 *
              Real.exp (-(c_star / 4) * (s k) ^ ((3 : ℝ) / 2))) :=
            mul_le_mul_of_nonneg_left hdom hC₂
        _ = C₂ * ((Nat.factorial 4 : ℝ) / (c_star / 4) ^ 4) *
              Real.exp (-(c_star / 4) * (s k) ^ ((3 : ℝ) / 2)) := by ring
    linarith
  have hg_step : ∀ k ≥ K₀, ∀ b, b₁ ≤ b → b ≤ b₂ → |g (k + 1) b - g k b| ≤ M_unif * r ^ k := by
    intro k hk b h1 h2
    have hh_le_R1 : hstep k ≤ R (k + 1) := by
      have := hK₀ k hk
      have := hR_pos (k + 1)
      linarith
    have hh_le_Rk : hstep k ≤ R k := le_trans hh_le_R1 (hR_anti k)
    have hloc_k := (local_c2_diff_quot_bound a (Φch k b h1 h2) (ψch k b h1 h2)
      b (R k) (M₂ k) (εs k) (hR_pos k) (by have := hs_pos k; positivity)
      (by positivity) (hch_spec k b h1 h2).1 (hch_spec k b h1 h2).2.1 (hch_spec k b h1 h2).2.2).2
      b (hstep k) (by simp [le_of_lt (hR_pos k)])
      (by simpa [add_sub_cancel_left, abs_of_pos (hh_pos k)] using hh_le_Rk)
      (ne_of_gt (hh_pos k))
    have hloc_k1 := (local_c2_diff_quot_bound a (Φch (k + 1) b h1 h2) (ψch (k + 1) b h1 h2)
      b (R (k + 1)) (M₂ (k + 1)) (εs (k + 1)) (hR_pos (k + 1)) (by have := hs_pos (k + 1); positivity)
      (by positivity) (hch_spec (k + 1) b h1 h2).1 (hch_spec (k + 1) b h1 h2).2.1
      (hch_spec (k + 1) b h1 h2).2.2).2
      b (hstep k) (by simp [le_of_lt (hR_pos (k + 1))])
      (by simpa [add_sub_cancel_left, abs_of_pos (hh_pos k)] using hh_le_R1)
      (ne_of_gt (hh_pos k))
    rw [abs_of_pos (hh_pos k)] at hloc_k hloc_k1
    have hg_eq_k : g k b = ψch k b h1 h2 b := hg_eq k b h1 h2
    have hg_eq_k1 : g (k + 1) b = ψch (k + 1) b h1 h2 b := hg_eq (k + 1) b h1 h2
    have htri : |g (k + 1) b - g k b| ≤
        (2 * εs (k + 1) / hstep k + M₂ (k + 1) * hstep k) +
        (2 * εs k / hstep k + M₂ k * hstep k) := by
      rw [hg_eq_k1, hg_eq_k]
      have heq : ψch (k + 1) b h1 h2 b - ψch k b h1 h2 b =
          ((a (b + hstep k) - a b) / hstep k - ψch k b h1 h2 b) -
          ((a (b + hstep k) - a b) / hstep k - ψch (k + 1) b h1 h2 b) := by ring
      rw [heq]
      exact le_trans (abs_sub _ _) (by linarith)
    have hεk1_le : εs (k + 1) ≤ εs k := by
      simp only [εs]
      apply mul_le_mul_of_nonneg_left _ hCstar
      apply Real.exp_le_exp.mpr
      have hsk_le_sk1 : s k ≤ s (k + 1) := by
        rw [hs_succ]; have := hs_pos k; nlinarith
      have hrp := Real.rpow_le_rpow (le_of_lt (hs_pos k)) hsk_le_sk1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
      nlinarith
    have hM2k1 : M₂ (k + 1) = L_g ^ 4 * M₂ k := by
      simp only [M₂, hs_succ]; ring
    have hterm_k := hbound_terms k
    have hterm_k1 : 2 * εs (k + 1) / hstep k + M₂ (k + 1) * hstep k ≤
        (2 * C_star + C₂ * L_g ^ 4 * C_dom4) * Real.exp (-(c_star / 4) * (s k) ^ ((3 : ℝ) / 2)) := by
      have hA : 2 * εs (k + 1) / hstep k ≤
          2 * C_star * Real.exp (-(c_star / 4) * (s k) ^ ((3 : ℝ) / 2)) := by
        calc
          2 * εs (k + 1) / hstep k ≤ 2 * εs k / hstep k :=
            div_le_div_of_nonneg_right (by linarith) (le_of_lt (hh_pos k))
          _ = 2 * C_star * Real.exp (-(c_star / 2) * (s k) ^ ((3 : ℝ) / 2)) := by
              simp only [εs, hstep]; rw [← mul_assoc, mul_div_assoc, ← Real.exp_sub]; congr 2; ring
          _ ≤ 2 * C_star * Real.exp (-(c_star / 4) * (s k) ^ ((3 : ℝ) / 2)) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Real.exp_le_exp.mpr
              have := Real.rpow_nonneg (le_of_lt (hs_pos k)) ((3 : ℝ) / 2)
              nlinarith
      have hB : M₂ (k + 1) * hstep k ≤
          C₂ * L_g ^ 4 * C_dom4 * Real.exp (-(c_star / 4) * (s k) ^ ((3 : ℝ) / 2)) := by
        rw [hM2k1]
        have hdom := poly_mul_stretched_exp_le (by linarith : 0 < c_star / 2) (hs_ge1 k) 4
        have hhalf : (c_star / 2) / 2 = c_star / 4 := by ring
        rw [hhalf] at hdom
        simp only [M₂, hstep, C_dom4]
        calc
          L_g ^ 4 * (C₂ * (s k) ^ 4) * Real.exp (-(c_star / 2) * (s k) ^ ((3 : ℝ) / 2))
            = C₂ * L_g ^ 4 * ((s k) ^ 4 * Real.exp (-(c_star / 2) * (s k) ^ ((3 : ℝ) / 2))) := by
              ring
          _ ≤ C₂ * L_g ^ 4 * ((Nat.factorial 4 : ℝ) / (c_star / 4) ^ 4 *
                Real.exp (-(c_star / 4) * (s k) ^ ((3 : ℝ) / 2))) :=
              mul_le_mul_of_nonneg_left hdom (by positivity)
          _ = C₂ * L_g ^ 4 * ((Nat.factorial 4 : ℝ) / (c_star / 4) ^ 4) *
                Real.exp (-(c_star / 4) * (s k) ^ ((3 : ℝ) / 2)) := by ring
      linarith
    calc
      |g (k + 1) b - g k b|
        ≤ (2 * C_star + C₂ * L_g ^ 4 * C_dom4 + (2 * C_star + C₂ * C_dom4)) *
            Real.exp (-(c_star / 4) * (s k) ^ ((3 : ℝ) / 2)) := by linarith
      _ = M_unif * Real.exp (-(c_star / 4) * (s k) ^ ((3 : ℝ) / 2)) := by
          simp only [M_unif]; ring
      _ ≤ M_unif * r ^ k := mul_le_mul_of_nonneg_left (hexp_le_rk k) hM_unif0
  -- Uniform Cauchy tail for g k b on [b₁, b₂]
  have hg_tail : ∀ b, b₁ ≤ b → b ≤ b₂ → ∀ k ≥ K₀, ∀ m : ℕ,
      |g k b - g (k + m) b| ≤ (M_unif / (1 - r)) * r ^ k := by
    intro b h1 h2 k hk m
    have hpart : |g k b - g (k + m) b| ≤ M_unif * (r ^ k - r ^ (k + m)) / (1 - r) := by
      induction m with
      | zero => simp
      | succ m ih =>
          have htri : |g k b - g (k + (m + 1)) b| ≤
              |g k b - g (k + m) b| + |g (k + m + 1) b - g (k + m) b| := by
            have heq : g k b - g (k + (m + 1)) b =
                (g k b - g (k + m) b) - (g (k + m + 1) b - g (k + m) b) := by
              rw [← add_assoc]; ring
            rw [heq]
            exact abs_sub _ _
          have hstep_m := hg_step (k + m) (by omega) b h1 h2
          have halg : M_unif * (r ^ k - r ^ (k + m)) / (1 - r) + M_unif * r ^ (k + m) =
              M_unif * (r ^ k - r ^ (k + (m + 1))) / (1 - r) := by
            have hne : 1 - r ≠ 0 := ne_of_gt h1mr
            field_simp [hne]
            rw [← add_assoc, pow_succ]
            ring
          linarith
    have hrm : 0 ≤ r ^ (k + m) := pow_nonneg hr0 _
    calc
      |g k b - g (k + m) b| ≤ M_unif * (r ^ k - r ^ (k + m)) / (1 - r) := hpart
      _ ≤ M_unif * r ^ k / (1 - r) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hM_unif0) (le_of_lt h1mr)
      _ = (M_unif / (1 - r)) * r ^ k := by ring
  -- Pointwise limit ψ_lim b for each b ∈ [b₁, b₂]
  have hg_conv : ∀ b, b₁ ≤ b → b ≤ b₂ → ∃ L : ℝ, Tendsto (fun k => g k b) atTop (nhds L) := by
    intro b h1 h2
    refine cauchySeq_tendsto_of_complete ?_
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have ht : Tendsto (fun k : ℕ => (M_unif / (1 - r)) * r ^ k) atTop (nhds 0) := by
      simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (M_unif / (1 - r))
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht) ε hε
    refine ⟨max K₀ N₁, fun m hm n hn => ?_⟩
    rw [Real.dist_eq]
    have hN1_lt : (M_unif / (1 - r)) * r ^ max K₀ N₁ < ε := by
      have := hN₁ (max K₀ N₁) (le_max_right _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    rcases le_total m n with hmn | hnm
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
      have h1' := hg_tail b h1 h2 m (le_trans (le_max_left _ _) hm) d
      have hpow : r ^ m ≤ r ^ max K₀ N₁ := pow_le_pow_of_le_one hr0 (le_of_lt hr1) hm
      have hle : (M_unif / (1 - r)) * r ^ m ≤ (M_unif / (1 - r)) * r ^ max K₀ N₁ :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      linarith
    · rw [abs_sub_comm]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
      have h1' := hg_tail b h1 h2 n (le_trans (le_max_left _ _) hn) d
      have hpow : r ^ n ≤ r ^ max K₀ N₁ := pow_le_pow_of_le_one hr0 (le_of_lt hr1) hn
      have hle : (M_unif / (1 - r)) * r ^ n ≤ (M_unif / (1 - r)) * r ^ max K₀ N₁ :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
      linarith
  obtain ⟨ψ_lim, hψ_unif⟩ : ∃ ψ_lim : ℝ → ℝ, ∀ k ≥ K₀, ∀ b, b₁ ≤ b → b ≤ b₂ →
      |g k b - ψ_lim b| ≤ (M_unif / (1 - r)) * r ^ k := by
    refine ⟨fun b => if h : b₁ ≤ b ∧ b ≤ b₂ then (hg_conv b h.1 h.2).choose else 0, ?_⟩
    intro k hk b h1 h2
    have hlim : Tendsto (fun n => g n b) atTop
        (nhds (if h : b₁ ≤ b ∧ b ≤ b₂ then (hg_conv b h.1 h.2).choose else 0)) := by
      simp only [h1, h2, and_self, ↓reduceDIte]
      exact (hg_conv b h1 h2).choose_spec
    have hshift : Tendsto (fun m => |g k b - g (k + m) b|) atTop
        (nhds |g k b - (if h : b₁ ≤ b ∧ b ≤ b₂ then (hg_conv b h.1 h.2).choose else 0)|) :=
      (tendsto_const_nhds.sub (hlim.comp (by simpa [add_comm] using tendsto_add_atTop_nat k))).abs
    exact le_of_tendsto hshift (Filter.Eventually.of_forall (hg_tail b h1 h2 k hk))
  -- Continuity of ψ_lim on [b₁, b₂]
  have hψ_cont : ContinuousOn ψ_lim (Set.Icc b₁ b₂) := by
    rw [Metric.continuousOn_iff]
    intro b hb ε hε
    have hb1 : b₁ ≤ b := hb.1
    have hb2 : b ≤ b₂ := hb.2
    -- Pick k ≥ K₀ so uniform error < ε/4 and local oscillation error < ε/4
    have ht1 : Tendsto (fun k : ℕ => (M_unif / (1 - r)) * r ^ k) atTop (nhds 0) := by
      simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul (M_unif / (1 - r))
    have ht2 : Tendsto (fun k : ℕ => 2 * (2 * C_star + C₂ * C_dom4) * r ^ k) atTop (nhds 0) := by
      simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul
        (2 * (2 * C_star + C₂ * C_dom4))
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht1) (ε / 4) (by linarith)
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp ht2) (ε / 4) (by linarith)
    let k := max K₀ (max N₁ N₂)
    have hk_K₀ : K₀ ≤ k := le_max_left _ _
    have hk_N1 : N₁ ≤ k := le_trans (le_max_left _ _) (le_max_right _ _)
    have hk_N2 : N₂ ≤ k := le_trans (le_max_right _ _) (le_max_right _ _)
    have herr1 : (M_unif / (1 - r)) * r ^ k < ε / 4 := by
      have := hN₁ k hk_N1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    have herr2 : 2 * (2 * C_star + C₂ * C_dom4) * r ^ k < ε / 4 := by
      have := hN₂ k hk_N2
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
      exact this
    let δ := min (R k / 2) (ε / (4 * (M₂ k + 1)))
    have hδ_pos : 0 < δ := by
      have hRp := hR_pos k
      have hM2p : 0 < M₂ k + 1 := by have := hs_pos k; positivity
      exact lt_min (by linarith) (by positivity)
    refine ⟨δ, hδ_pos, fun b' hb' hdist => ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hb'1 : b₁ ≤ b' := hb'.1
    have hb'2 : b' ≤ b₂ := hb'.2
    have hbb'_R : |b' - b| ≤ R k / 2 := le_trans (le_of_lt hdist) (min_le_left _ _)
    have hbb'_M : |b' - b| < ε / (4 * (M₂ k + 1)) := lt_of_lt_of_le hdist (min_le_right _ _)
    have hh_Rk2 : hstep k ≤ R k / 2 := by
      have := hK₀ k hk_K₀
      have := hR_anti k
      linarith
    have hb'_in_Rk : |b' - b| ≤ R k := by have := hR_pos k; linarith
    have hb'h_in_Rk : |b' + hstep k - b| ≤ R k := by
      have heq : b' + hstep k - b = (b' - b) + hstep k := by ring
      rw [heq]
      calc
        |(b' - b) + hstep k| ≤ |b' - b| + |hstep k| := abs_add_le _ _
        _ = |b' - b| + hstep k := by rw [abs_of_pos (hh_pos k)]
        _ ≤ R k / 2 + R k / 2 := add_le_add hbb'_R hh_Rk2
        _ = R k := by ring
    have hloc_b := local_c2_diff_quot_bound a (Φch k b hb1 hb2) (ψch k b hb1 hb2)
      b (R k) (M₂ k) (εs k) (hR_pos k) (by have := hs_pos k; positivity)
      (by positivity) (hch_spec k b hb1 hb2).1 (hch_spec k b hb1 hb2).2.1 (hch_spec k b hb1 hb2).2.2
    have hloc_b' := (local_c2_diff_quot_bound a (Φch k b' hb'1 hb'2) (ψch k b' hb'1 hb'2)
      b' (R k) (M₂ k) (εs k) (hR_pos k) (by have := hs_pos k; positivity)
      (by positivity) (hch_spec k b' hb'1 hb'2).1 (hch_spec k b' hb'1 hb'2).2.1
      (hch_spec k b' hb'1 hb'2).2.2).2
      b' (hstep k) (by simp [le_of_lt (hR_pos k)])
      (by simpa [add_sub_cancel_left, abs_of_pos (hh_pos k)] using le_trans hh_Rk2 (by have := hR_pos k; linarith))
      (ne_of_gt (hh_pos k))
    have hloc_b_at_b' := hloc_b.2 b' (hstep k) hb'_in_Rk hb'h_in_Rk (ne_of_gt (hh_pos k))
    rw [abs_of_pos (hh_pos k)] at hloc_b' hloc_b_at_b'
    have hlip := hloc_b.1 b b' (by simp [le_of_lt (hR_pos k)]) hb'_in_Rk
    have hgk_diff : |g k b' - g k b| ≤
        2 * (2 * εs k / hstep k + M₂ k * hstep k) + M₂ k * |b' - b| := by
      have hg_b : g k b = ψch k b hb1 hb2 b := hg_eq k b hb1 hb2
      have hg_b' : g k b' = ψch k b' hb'1 hb'2 b' := hg_eq k b' hb'1 hb'2
      rw [hg_b', hg_b]
      have h1 : |ψch k b' hb'1 hb'2 b' - ψch k b hb1 hb2 b'| ≤
          2 * (2 * εs k / hstep k + M₂ k * hstep k) := by
        have heq : ψch k b' hb'1 hb'2 b' - ψch k b hb1 hb2 b' =
            ((a (b' + hstep k) - a b') / hstep k - ψch k b hb1 hb2 b') -
            ((a (b' + hstep k) - a b') / hstep k - ψch k b' hb'1 hb'2 b') := by ring
        rw [heq]
        exact le_trans (abs_sub _ _) (by linarith)
      have heq2 : ψch k b' hb'1 hb'2 b' - ψch k b hb1 hb2 b =
          (ψch k b' hb'1 hb'2 b' - ψch k b hb1 hb2 b') +
          (ψch k b hb1 hb2 b' - ψch k b hb1 hb2 b) := by ring
      rw [heq2]
      exact le_trans (abs_add_le _ _) (add_le_add h1 hlip)
    have hterm_le : 2 * (2 * εs k / hstep k + M₂ k * hstep k) < ε / 4 := by
      have hb_t := hbound_terms k
      have hrk := hexp_le_rk k
      have hpos : 0 ≤ 2 * (2 * C_star + C₂ * C_dom4) := by positivity
      have h1 : 2 * (2 * εs k / hstep k + M₂ k * hstep k) ≤
          2 * (2 * C_star + C₂ * C_dom4) * Real.exp (-(c_star / 4) * (s k) ^ ((3 : ℝ) / 2)) := by
        linarith only [hb_t]
      have h2 : 2 * (2 * C_star + C₂ * C_dom4) * Real.exp (-(c_star / 4) * (s k) ^ ((3 : ℝ) / 2)) ≤
          2 * (2 * C_star + C₂ * C_dom4) * r ^ k :=
        mul_le_mul_of_nonneg_left hrk hpos
      linarith only [h1, h2, herr2]
    have hM2_dist : M₂ k * |b' - b| < ε / 4 := by
      have hM2_nonneg : 0 ≤ M₂ k := by have := hs_pos k; positivity
      have h1 : (M₂ k + 1) * |b' - b| < ε / 4 := by
        have hpos4 : 0 < 4 * (M₂ k + 1) := by linarith only [hM2_nonneg]
        have hlt := (lt_div_iff₀ hpos4).mp hbb'_M
        linarith only [hlt]
      have h2 : M₂ k * |b' - b| ≤ (M₂ k + 1) * |b' - b| :=
        mul_le_mul_of_nonneg_right (by linarith only) (abs_nonneg (b' - b))
      linarith only [h1, h2]
    have hu_b := hψ_unif k hk_K₀ b hb1 hb2
    have hu_b' := hψ_unif k hk_K₀ b' hb'1 hb'2
    have htri_all : |ψ_lim b' - ψ_lim b| ≤
        |g k b' - ψ_lim b'| + |g k b' - g k b| + |g k b - ψ_lim b| := by
      have heq : ψ_lim b' - ψ_lim b =
          -(g k b' - ψ_lim b') + (g k b' - g k b) + (g k b - ψ_lim b) := by ring
      rw [heq]
      calc
        |-(g k b' - ψ_lim b') + (g k b' - g k b) + (g k b - ψ_lim b)|
          ≤ |-(g k b' - ψ_lim b') + (g k b' - g k b)| + |g k b - ψ_lim b| := abs_add_le _ _
        _ ≤ (|-(g k b' - ψ_lim b')| + |g k b' - g k b|) + |g k b - ψ_lim b| :=
            add_le_add_left (abs_add_le _ _) _
        _ = |g k b' - ψ_lim b'| + |g k b' - g k b| + |g k b - ψ_lim b| := by rw [abs_neg]
    linarith only [htri_all, hu_b, hu_b', herr1, hgk_diff, hterm_le, hM2_dist]
  -- Differentiability: HasDerivAt a (ψ_lim b) b for every b ∈ [b₁, b₂]
  refine ⟨ψ_lim, hψ_cont, fun b hb1 hb2 => ?_⟩
  exact balanced_cauchy_window_hasDerivAt L_g s₀ c_R₀ C₂ C_star c_star M_unif r K₀
    a b (ψ_lim b) hL hs₀ hcR hC₂ hCstar hcstar hM_unif0 hr0 hr1
    (fun k => Φch k b hb1 hb2) (fun k => ψch k b hb1 hb2)
    (fun k => hch_spec k b hb1 hb2)
    (fun k hk => by rw [← hg_eq k b hb1 hb2]; exact hψ_unif k hk b hb1 hb2)

/-! ### Clause 4: Differentiating integrated strict increase -/

private lemma diff_integrated_strict_increase
    (b_c b d : ℝ) (Υ : ℝ → ℝ)
    (hb_c : 0 < b_c) (hb : b_c < b) (hΥb : 0 < Υ b) (hderiv : HasDerivAt Υ d b)
    (hinv : ∀ b₁ b₂, b_c < b₁ → b₁ < b₂ →
      0 < Υ b₁ ∧ 0 < Υ b₂ ∧ (Υ b₁)⁻¹ - (Υ b₂)⁻¹ ≥ b₁⁻¹ - b₂⁻¹) :
    d ≥ (Υ b) ^ 2 / b ^ 2 ∧ 0 < (Υ b) ^ 2 / b ^ 2 := by
  have hb_pos : 0 < b := lt_trans hb_c hb
  have hpos_rhs : 0 < (Υ b) ^ 2 / b ^ 2 := by positivity
  refine ⟨?_, hpos_rhs⟩
  have hd_inv_Υ : HasDerivAt (fun x => (Υ x)⁻¹) (-d / (Υ b) ^ 2) b :=
    hderiv.inv (ne_of_gt hΥb)
  have hd_inv_id : HasDerivAt (fun x : ℝ => x⁻¹) (-1 / b ^ 2) b :=
    (hasDerivAt_id b).inv (ne_of_gt hb_pos)
  have hd_diff : HasDerivAt (fun x => (Υ x)⁻¹ - x⁻¹) (-d / (Υ b) ^ 2 - (-1 / b ^ 2)) b :=
    hd_inv_Υ.sub hd_inv_id
  have hslope := hd_diff.tendsto_slope_zero_right
  have hnonpos : -d / (Υ b) ^ 2 - (-1 / b ^ 2) ≤ 0 := by
    refine le_of_tendsto hslope ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_pos : 0 < t := ht
    have hstep := (hinv b (b + t) hb (by linarith)).2.2
    rw [smul_eq_mul]
    have hnum : ((Υ (b + t))⁻¹ - (b + t)⁻¹) - ((Υ b)⁻¹ - b⁻¹) ≤ 0 := by linarith
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt ht_pos)) hnum
  have hnonpos' : -d / (Υ b) ^ 2 + 1 / b ^ 2 ≤ 0 := by
    have heq : -d / (Υ b) ^ 2 + 1 / b ^ 2 = -d / (Υ b) ^ 2 - -1 / b ^ 2 := by ring
    linarith
  have hmul : (-d / (Υ b) ^ 2 + 1 / b ^ 2) * ((Υ b) ^ 2 * b ^ 2) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hnonpos' (by positivity)
  have hneΥ : (Υ b) ^ 2 ≠ 0 := ne_of_gt (pow_pos hΥb 2)
  have hneb : b ^ 2 ≠ 0 := ne_of_gt (pow_pos hb_pos 2)
  have hsimpl : (-d / (Υ b) ^ 2 + 1 / b ^ 2) * ((Υ b) ^ 2 * b ^ 2) =
      (Υ b) ^ 2 - d * b ^ 2 := by
    field_simp [hneΥ, hneb]
    ring
  rw [hsimpl] at hmul
  rw [ge_iff_le, div_le_iff₀ (pow_pos hb_pos 2)]
  linarith

/-! ### Main Exported Theorem (Target 4) -/

/-- **Target 4 (Section 4 Theorem 4.2, Theorem 4.3, Eqs. 4.1--4.6 — Unconditional):**
1. One-row gapped exponential decay and torus convolution (Eqs. 4.1, 4.3);
2. Super-exponential telescoping of `|u_∞^(k)|`;
3. Balanced Cauchy-window `C¹` regularity theorem (Theorem 4.3, Eqs. 4.5--4.6);
4. Differentiating integrated strict increase (Eq. 4.4). -/
theorem target4_gapped_decay_and_c1_regularity :
    (∀ (θ' θ'' C_g ρ : ℝ),
      0 ≤ θ' → θ' < θ'' → θ'' < 1 → 0 ≤ C_g → 0 < ρ →
      C_g * (2 * ρ) / (1 - θ') ≤ 1 / 2 →
      ∃ C_K : ℝ, 0 ≤ C_K ∧
        ∀ (u B B_tor : ℕ → ℝ),
          |u 0| ≤ ρ → 0 ≤ B 0 → B 0 ≤ ρ → 0 ≤ B_tor 0 → B_tor 0 ≤ ρ →
          (∀ j, 0 ≤ B (j + 1) ∧ B (j + 1) ≤ θ' * B j) →
          (∀ j, |u (j + 1) - u j| ≤ C_g * (|u j| + B j) * B j) →
          (∀ j, 0 ≤ B_tor (j + 1) ∧ B_tor (j + 1) ≤ θ' * B_tor j + C_g * (|u j| + B j) * B j) →
          ∃ u_inf : ℝ, Filter.Tendsto u Filter.atTop (nhds u_inf) ∧
            ∀ j : ℕ, |u j - u_inf| + B j + B_tor j ≤ C_K * θ'' ^ j) ∧
    (∀ (L s₀ C₄ c₂ : ℝ) (u_inf : ℕ → ℝ),
      2 ≤ L → 1 ≤ s₀ → 0 ≤ C₄ → 0 < c₂ →
      Filter.Tendsto u_inf Filter.atTop (nhds 0) →
      (∀ k : ℕ, |u_inf (k + 1) - u_inf k| ≤ C₄ * Real.exp (-c₂ * (L ^ k * s₀) ^ ((3 : ℝ) / 2))) →
      ∃ C_K : ℝ, 0 ≤ C_K ∧
        ∀ k : ℕ, |u_inf k| ≤ C_K * Real.exp (-c₂ * (L ^ k * s₀) ^ ((3 : ℝ) / 2))) ∧
    (∀ (b₁ b₂ δ_nbhd L_g s₀ c_R₀ C₂ C_star c_star : ℝ) (a : ℝ → ℝ),
      b₁ < b₂ → 0 < δ_nbhd → 2 ≤ L_g → 1 ≤ s₀ → 0 < c_R₀ → 0 ≤ C₂ → 0 ≤ C_star → 0 < c_star →
      ContinuousOn a (Set.Ioo (b₁ - δ_nbhd) (b₂ + δ_nbhd)) →
      (∀ (k : ℕ) (b : ℝ), b₁ ≤ b → b ≤ b₂ →
        let s : ℝ := L_g ^ k * s₀
        ∃ Φ ψ : ℝ → ℝ,
          (∀ b', |b' - b| ≤ (1 / 2) * c_R₀ * s ^ (-2 : ℤ) → HasDerivAt Φ (ψ b') b') ∧
          (∀ b', |b' - b| ≤ (1 / 2) * c_R₀ * s ^ (-2 : ℤ) →
            ∃ d₂ : ℝ, HasDerivAt ψ d₂ b' ∧ |d₂| ≤ C₂ * s ^ 4) ∧
          (∀ b', |b' - b| ≤ (1 / 2) * c_R₀ * s ^ (-2 : ℤ) →
            |a b' - Φ b'| ≤ C_star * Real.exp (-c_star * s ^ ((3 : ℝ) / 2)))) →
      ∃ ψ : ℝ → ℝ, ContinuousOn ψ (Set.Icc b₁ b₂) ∧
        ∀ b, b₁ ≤ b → b ≤ b₂ → HasDerivAt a (ψ b) b) ∧
    (∀ (b_c b d : ℝ) (Υ : ℝ → ℝ),
      0 < b_c → b_c < b → 0 < Υ b → HasDerivAt Υ d b →
      (∀ b₁ b₂, b_c < b₁ → b₁ < b₂ → 0 < Υ b₁ ∧ 0 < Υ b₂ ∧ (Υ b₁)⁻¹ - (Υ b₂)⁻¹ ≥ b₁⁻¹ - b₂⁻¹) →
      d ≥ (Υ b) ^ 2 / b ^ 2 ∧ 0 < (Υ b) ^ 2 / b ^ 2) :=
  ⟨gapped_decay_and_torus_conv, superexp_telescoping, balanced_cauchy_window_c1,
    diff_integrated_strict_increase⟩

end NelsonKosterlitzXY
