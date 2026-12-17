-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NelsonKosterlitzXY.Core
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Target 7: Exact Jacobi Theta Poisson Summation and Prokof'ev--Svistunov--Hasenbusch Jump

Unconditional proof of `target7_jacobi_theta_poisson_and_square_torus_jump` covering
Section 1 Theorem 1.3 (Eqs. 1.8--1.10) and Section 5.3.
-/

@[expose] public section

namespace NelsonKosterlitzXY

open scoped BigOperators Topology
open Filter

/-! ### Part 1: Exact Jacobi Theta Poisson Summation -/

private noncomputable def thetaZ (a : ℝ) : ℝ :=
  ∑' n : ℤ, Real.exp (-Real.pi * a * (n : ℝ) ^ 2)

private noncomputable def thetaM (a : ℝ) : ℝ :=
  ∑' n : ℤ, (n : ℝ) ^ 2 * Real.exp (-Real.pi * a * (n : ℝ) ^ 2)

private lemma summable_thetaZ {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => Real.exp (-Real.pi * a * (n : ℝ) ^ 2)) := by
  have h := summable_pow_mul_jacobiTheta₂_term_bound 0 ha 0
  refine h.congr (fun n => ?_)
  simp [mul_assoc]

private lemma summable_thetaM {a : ℝ} (ha : 0 < a) :
    Summable (fun n : ℤ => (n : ℝ) ^ 2 * Real.exp (-Real.pi * a * (n : ℝ) ^ 2)) := by
  have h := summable_pow_mul_jacobiTheta₂_term_bound 0 ha 2
  refine h.congr (fun n => ?_)
  simp [sq_abs, mul_assoc]

private lemma thetaZ_ge_one {a : ℝ} (ha : 0 < a) : 1 ≤ thetaZ a := by
  unfold thetaZ
  have h0 : (1 : ℝ) = Real.exp (-Real.pi * a * ((0 : ℤ) : ℝ) ^ 2) := by simp
  rw [h0]
  exact (summable_thetaZ ha).le_tsum 0 (fun n _ => (Real.exp_pos _).le)

private lemma thetaZ_pos {a : ℝ} (ha : 0 < a) : 0 < thetaZ a :=
  lt_of_lt_of_le zero_lt_one (thetaZ_ge_one ha)

private lemma thetaZ_poisson {a : ℝ} (ha : 0 < a) :
    thetaZ a = a ^ (-(1 / 2 : ℝ)) * thetaZ a⁻¹ := by
  unfold thetaZ
  have h := Real.tsum_exp_neg_mul_int_sq ha
  have h1 : (1 : ℝ) / a ^ (1 / 2 : ℝ) = a ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, Real.rpow_neg ha.le]
  rw [h1] at h
  exact h

private lemma jacobiTheta_poisson_clause (σ : ℝ) (hσ : 0 < σ) :
    jacobiTheta (σ ^ 2) =
      Real.sqrt (2 * Real.pi) * σ *
        ∑' k : ℤ, Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (k : ℝ) ^ 2) := by
  let a : ℝ := (2 * Real.pi * σ ^ 2)⁻¹
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha : 0 < a := by positivity
  have h1 : jacobiTheta (σ ^ 2) = thetaZ a := by
    unfold jacobiTheta thetaZ
    refine tsum_congr (fun m => ?_)
    congr 1; simp only [a]; field_simp [hpi.ne', hσ.ne']
  have h2 : thetaZ a⁻¹ = ∑' k : ℤ, Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (k : ℝ) ^ 2) := by
    unfold thetaZ
    refine tsum_congr (fun k => ?_)
    congr 1
    simp only [a, inv_inv]
    ring
  have h3 : a ^ (-(1 / 2 : ℝ)) = Real.sqrt (2 * Real.pi) * σ := by
    simp only [a]
    rw [Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
      ← Real.sqrt_eq_rpow, Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
  rw [h1, thetaZ_poisson ha, h2, h3]

/-! ### Part 2: Exact Prokof'ev--Svistunov--Hasenbusch Identity via Differentiation -/

private lemma hasDerivAt_thetaZ {a : ℝ} (ha : 0 < a) :
    HasDerivAt thetaZ (-Real.pi * thetaM a) a := by
  let t : Set ℝ := Set.Ioi (a / 2)
  have ht_open : IsOpen t := isOpen_Ioi
  have ht_conn : IsPreconnected t := isPreconnected_Ioi
  have ha_mem : a ∈ t := by simp only [t, Set.mem_Ioi]; linarith
  have hhalf : 0 < a / 2 := half_pos ha
  let g : ℤ → ℝ → ℝ := fun n y => Real.exp (-Real.pi * y * (n : ℝ) ^ 2)
  let g' : ℤ → ℝ → ℝ := fun n y => -Real.pi * (n : ℝ) ^ 2 * Real.exp (-Real.pi * y * (n : ℝ) ^ 2)
  let u : ℤ → ℝ := fun n => Real.pi * (n : ℝ) ^ 2 * Real.exp (-Real.pi * (a / 2) * (n : ℝ) ^ 2)
  have hu : Summable u := by
    have h := (summable_thetaM hhalf).mul_left Real.pi
    refine h.congr (fun n => ?_)
    simp only [u]
    ring
  have hg : ∀ (n : ℤ) (y : ℝ), y ∈ t → HasDerivAt (g n) (g' n y) y := by
    intro n y _
    have hlin : HasDerivAt (fun z : ℝ => -Real.pi * z * (n : ℝ) ^ 2) (-Real.pi * (n : ℝ) ^ 2) y := by
      have h1 : HasDerivAt (fun z : ℝ => (-Real.pi * (n : ℝ) ^ 2) * z) ((-Real.pi * (n : ℝ) ^ 2) * 1) y :=
        (hasDerivAt_id y).const_mul (-Real.pi * (n : ℝ) ^ 2)
      rw [mul_one] at h1
      refine h1.congr_of_eventuallyEq (Eventually.of_forall (fun z => by ring))
    have hexp := hlin.exp
    refine hexp.congr_deriv ?_
    simp only [g']
    ring
  have hg' : ∀ (n : ℤ) (y : ℝ), y ∈ t → ‖g' n y‖ ≤ u n := by
    intro n y hy
    simp only [g', u, Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_pos Real.pi_pos, abs_of_nonneg (sq_nonneg (n : ℝ)),
      abs_of_pos (Real.exp_pos _)]
    have hy' : a / 2 < y := hy
    have hexp_le : Real.exp (-Real.pi * y * (n : ℝ) ^ 2) ≤ Real.exp (-Real.pi * (a / 2) * (n : ℝ) ^ 2) := by
      apply Real.exp_le_exp.mpr
      have hpi : 0 < Real.pi := Real.pi_pos
      have hn : 0 ≤ (n : ℝ) ^ 2 := sq_nonneg _
      have hneg : -Real.pi * y ≤ -Real.pi * (a / 2) := by nlinarith
      exact mul_le_mul_of_nonneg_right hneg hn
    exact mul_le_mul_of_nonneg_left hexp_le (by positivity)
  have hg0 : Summable (fun n : ℤ => g n a) := summable_thetaZ ha
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu ht_open ht_conn hg hg' ha_mem hg0 ha_mem
  have htsum_eq : ∑' n : ℤ, g' n a = -Real.pi * thetaM a := by
    unfold thetaM
    rw [← tsum_mul_left]
    refine tsum_congr (fun n => ?_)
    simp only [g']
    ring
  have hderiv' : HasDerivAt (fun z => ∑' n : ℤ, g n z) (-Real.pi * thetaM a) a := by
    rw [← htsum_eq]; exact hderiv
  exact hderiv'

private lemma thetaM_div_thetaZ_duality {a : ℝ} (ha : 0 < a) :
    thetaM a / thetaZ a =
      1 / (2 * Real.pi * a) - thetaM a⁻¹ / (a ^ 2 * thetaZ a⁻¹) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha_inv : 0 < a⁻¹ := inv_pos.mpr ha
  have hd_lhs : HasDerivAt thetaZ (-Real.pi * thetaM a) a := hasDerivAt_thetaZ ha
  have hd_pow : HasDerivAt (fun y : ℝ => y ^ (-(1 / 2 : ℝ)))
      (-(1 / 2 : ℝ) * a ^ (-(1 / 2 : ℝ) - 1)) a :=
    Real.hasDerivAt_rpow_const (Or.inl ha.ne')
  have hd_inv : HasDerivAt (fun y : ℝ => y⁻¹) (-(a ^ 2)⁻¹) a :=
    hasDerivAt_inv ha.ne'
  have hd_comp : HasDerivAt (fun y : ℝ => thetaZ y⁻¹)
      ((-Real.pi * thetaM a⁻¹) * (-(a ^ 2)⁻¹)) a :=
    (hasDerivAt_thetaZ ha_inv).comp a hd_inv
  have hd_rhs : HasDerivAt (fun y : ℝ => y ^ (-(1 / 2 : ℝ)) * thetaZ y⁻¹)
      ((-(1 / 2 : ℝ) * a ^ (-(1 / 2 : ℝ) - 1)) * thetaZ a⁻¹ +
        a ^ (-(1 / 2 : ℝ)) * ((-Real.pi * thetaM a⁻¹) * (-(a ^ 2)⁻¹))) a :=
    hd_pow.mul hd_comp
  have heq_nhds : thetaZ =ᶠ[nhds a] (fun y : ℝ => y ^ (-(1 / 2 : ℝ)) * thetaZ y⁻¹) := by
    filter_upwards [Ioi_mem_nhds ha] with y hy
    exact thetaZ_poisson hy
  have hd_eq : -Real.pi * thetaM a =
      (-(1 / 2 : ℝ) * a ^ (-(1 / 2 : ℝ) - 1)) * thetaZ a⁻¹ +
        a ^ (-(1 / 2 : ℝ)) * ((-Real.pi * thetaM a⁻¹) * (-(a ^ 2)⁻¹)) :=
    hd_lhs.unique (hd_rhs.congr_of_eventuallyEq heq_nhds)
  have hrpow_sub : a ^ (-(1 / 2 : ℝ) - 1) = a ^ (-(1 / 2 : ℝ)) * a⁻¹ := by
    rw [Real.rpow_sub ha, Real.rpow_one, div_eq_mul_inv]
  have hZa : thetaZ a = a ^ (-(1 / 2 : ℝ)) * thetaZ a⁻¹ := thetaZ_poisson ha
  have hZa_pos : 0 < thetaZ a := thetaZ_pos ha
  have hZai_pos : 0 < thetaZ a⁻¹ := thetaZ_pos ha_inv
  have hpow_pos : 0 < a ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos ha _
  rw [hrpow_sub] at hd_eq
  rw [hZa]
  have hd_eq2 :
      -Real.pi * thetaM a * (2 * a ^ 2) =
        a ^ (-(1 / 2 : ℝ)) * (-a * thetaZ a⁻¹ + 2 * Real.pi * thetaM a⁻¹) := by
    have hmul := congrArg (· * (2 * a ^ 2)) hd_eq
    have ha_ne : a ≠ 0 := ha.ne'
    calc
      -Real.pi * thetaM a * (2 * a ^ 2)
          = ((-(1 / 2 : ℝ) * (a ^ (-(1 / 2 : ℝ)) * a⁻¹)) * thetaZ a⁻¹ +
              a ^ (-(1 / 2 : ℝ)) * ((-Real.pi * thetaM a⁻¹) * (-(a ^ 2)⁻¹))) * (2 * a ^ 2) := hmul
      _ = a ^ (-(1 / 2 : ℝ)) * (-a * thetaZ a⁻¹ + 2 * Real.pi * thetaM a⁻¹) := by
          field_simp [ha_ne]
  field_simp [hpi.ne', ha.ne', hZai_pos.ne', hpow_pos.ne']
  simp only [one_div] at hd_eq2 ⊢
  linarith

private lemma twistedTorusDirect_eq_poisson (τ K : ℝ) (hτ : 0 < τ) (hK : 0 < K) :
    twistedTorusDirect τ K = twistedTorusPoisson τ K := by
  let a : ℝ := (2 * Real.pi * τ * K)⁻¹
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha : 0 < a := by positivity
  have hdirect : twistedTorusDirect τ K = (1 / τ) * (thetaM a / thetaZ a) := by
    unfold twistedTorusDirect thetaM thetaZ
    congr 1
    congr 1
    · refine tsum_congr (fun m => ?_)
      congr 2; simp only [a]; field_simp [hpi.ne', hτ.ne', hK.ne']
    · refine tsum_congr (fun m => ?_)
      congr 1; simp only [a]; field_simp [hpi.ne', hτ.ne', hK.ne']
  have hpoisson : twistedTorusPoisson τ K =
      K * (1 - 4 * Real.pi ^ 2 * τ * K * (thetaM a⁻¹ / thetaZ a⁻¹)) := by
    unfold twistedTorusPoisson thetaM thetaZ
    congr 2
    congr 1
    congr 1
    · refine tsum_congr (fun k => ?_)
      congr 2; simp only [a, inv_inv]; ring
    · refine tsum_congr (fun k => ?_)
      congr 1; simp only [a, inv_inv]; ring
  rw [hdirect, hpoisson, thetaM_div_thetaZ_duality ha]
  simp only [a, inv_inv]
  have hZai_ne : thetaZ (2 * Real.pi * τ * K) ≠ 0 := (thetaZ_pos (by positivity)).ne'
  field_simp [hpi.ne', hτ.ne', hK.ne', hZai_ne]
  ring

/-! ### Part 3: Recovery `lim_{τ → ∞} twistedTorusDirect τ K = K` -/

private lemma twistedTorus_tendsto_K (K : ℝ) (hK : 0 < K) :
    Tendsto (fun τ : ℝ => twistedTorusDirect τ K) atTop (nhds K) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  let c : ℝ := 2 * Real.pi ^ 2 * K
  have hc : 0 < c := by positivity
  let a1 : ℝ := 2 * Real.pi * K
  have ha1 : 0 < a1 := by positivity
  have hM1_nonneg : 0 ≤ thetaM a1 :=
    tsum_nonneg (fun k => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  have hcorr_zero :
      Tendsto (fun τ : ℝ =>
        4 * Real.pi ^ 2 * τ * K * (thetaM (2 * Real.pi * τ * K) / thetaZ (2 * Real.pi * τ * K)))
        atTop (nhds 0) := by
    have hupper_tendsto :
        Tendsto (fun τ : ℝ =>
          (4 * Real.pi ^ 2 * K * thetaM a1 * Real.exp c) * (τ * Real.exp (-c * τ)))
          atTop (nhds 0) := by
      have h1 : Tendsto (fun u : ℝ => u ^ 1 * Real.exp (-u)) atTop (nhds 0) :=
        Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h2 : Tendsto (fun τ : ℝ => (c * τ) ^ 1 * Real.exp (-(c * τ))) atTop (nhds 0) :=
        h1.comp (tendsto_id.const_mul_atTop hc)
      have h3 : Tendsto (fun τ : ℝ => τ * Real.exp (-c * τ)) atTop (nhds 0) := by
        have h3' := h2.const_mul c⁻¹
        rw [mul_zero] at h3'
        refine h3'.congr (fun τ => ?_)
        simp only [pow_one, neg_mul]
        field_simp [hc.ne']
      simpa using h3.const_mul (4 * Real.pi ^ 2 * K * thetaM a1 * Real.exp c)
    refine squeeze_zero' ?_ ?_ hupper_tendsto
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ hτ
      have hτpos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ
      have haτ : 0 < 2 * Real.pi * τ * K := by positivity
      have hM_nonneg : 0 ≤ thetaM (2 * Real.pi * τ * K) :=
        tsum_nonneg (fun k => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      have hZ_pos : 0 < thetaZ (2 * Real.pi * τ * K) := thetaZ_pos haτ
      positivity
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with τ hτ
      have hτpos : 0 < τ := lt_of_lt_of_le zero_lt_one hτ
      have haτ : 0 < 2 * Real.pi * τ * K := by positivity
      have hZ_ge : 1 ≤ thetaZ (2 * Real.pi * τ * K) := thetaZ_ge_one haτ
      have hM_le : thetaM (2 * Real.pi * τ * K) ≤ Real.exp (-c * (τ - 1)) * thetaM a1 := by
        unfold thetaM
        rw [← tsum_mul_left]
        refine (summable_thetaM haτ).tsum_le_tsum (fun k => ?_) ((summable_thetaM ha1).mul_left _)
        by_cases hk : k = 0
        · subst hk; simp
        · have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by
            have hk' : 1 ≤ k.natAbs := Int.natAbs_pos.mpr hk
            have hk2 : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast hk'
            have hsq : ((k.natAbs : ℝ)) ^ 2 = (k : ℝ) ^ 2 := by simp
            nlinarith
          have hexp :
              Real.exp (-Real.pi * (2 * Real.pi * τ * K) * (k : ℝ) ^ 2) ≤
                Real.exp (-c * (τ - 1)) * Real.exp (-Real.pi * a1 * (k : ℝ) ^ 2) := by
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            simp only [c, a1]
            have hdiff : 0 ≤ τ - 1 := sub_nonneg.mpr hτ
            have hfac :
                -(2 * Real.pi ^ 2 * K) * (τ - 1) + -Real.pi * (2 * Real.pi * K) * (k : ℝ) ^ 2 -
                  (-Real.pi * (2 * Real.pi * τ * K) * (k : ℝ) ^ 2) =
                  (2 * Real.pi ^ 2 * K) * (τ - 1) * ((k : ℝ) ^ 2 - 1) := by ring
            have hnonneg : 0 ≤ (2 * Real.pi ^ 2 * K) * (τ - 1) * ((k : ℝ) ^ 2 - 1) := by
              have h1 : 0 ≤ 2 * Real.pi ^ 2 * K := by positivity
              have h2 : 0 ≤ (k : ℝ) ^ 2 - 1 := by linarith
              exact mul_nonneg (mul_nonneg h1 hdiff) h2
            linarith
          have hstep := mul_le_mul_of_nonneg_left hexp (sq_nonneg (k : ℝ))
          refine hstep.trans_eq ?_
          ring
      have hdiv_le :
          thetaM (2 * Real.pi * τ * K) / thetaZ (2 * Real.pi * τ * K) ≤
            Real.exp (-c * (τ - 1)) * thetaM a1 := by
        have hM_nonneg : 0 ≤ thetaM (2 * Real.pi * τ * K) :=
          tsum_nonneg (fun k => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
        exact (div_le_self hM_nonneg hZ_ge).trans hM_le
      have hexp_split : Real.exp (-c * (τ - 1)) = Real.exp c * Real.exp (-c * τ) := by
        rw [← Real.exp_add]; congr 1; ring
      have hmul := mul_le_mul_of_nonneg_left hdiv_le (show 0 ≤ 4 * Real.pi ^ 2 * τ * K by positivity)
      rw [hexp_split] at hmul
      refine hmul.trans_eq ?_
      ring
  have hpois_lim :
      Tendsto (fun τ : ℝ =>
        K * (1 - 4 * Real.pi ^ 2 * τ * K *
          (thetaM (2 * Real.pi * τ * K) / thetaZ (2 * Real.pi * τ * K))))
        atTop (nhds (K * (1 - 0))) :=
    (tendsto_const_nhds.sub hcorr_zero).const_mul K
  rw [sub_zero, mul_one] at hpois_lim
  refine hpois_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  rw [twistedTorusDirect_eq_poisson τ K hτ hK]
  unfold twistedTorusPoisson thetaM thetaZ
  congr 2
  congr 1
  congr 1
  · refine tsum_congr (fun k => ?_); congr 2; ring
  · refine tsum_congr (fun k => ?_); congr 1; ring

/-! ### Part 4: Certified Square-Torus Critical Jump `0.636508 < Υ_1^tw(2/π) < 0.636509` -/

private lemma exp_four_pi_bounds :
    (286740 : ℝ) < Real.exp (4 * Real.pi) ∧ Real.exp (4 * Real.pi) < (286763 : ℝ) := by
  have hpi_lo : (3.14159265 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (3.14159266 : ℝ) := by linarith [Real.pi_lt_d20]
  let x : ℝ := Real.pi / 8
  have hx_lo : (0.39269908 : ℝ) < x := by simp only [x]; linarith
  have hx_hi : x < (0.39269909 : ℝ) := by simp only [x]; linarith
  have hx_nonneg : 0 ≤ x := by linarith
  have hx_abs : |x| ≤ 1 := by rw [abs_of_nonneg hx_nonneg]; linarith
  have hbound := Real.exp_bound hx_abs (n := 7) (by norm_num)
  have hsum_eval :
      ∑ m ∈ Finset.range 7, x ^ m / (m.factorial : ℝ) =
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hsum_eval] at hbound
  have hpow_lo :
      (1.4809723 : ℝ) <
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 := by
    have h2 : (0.39269908 : ℝ) ^ 2 < x ^ 2 := by nlinarith
    have h3 : (0.39269908 : ℝ) ^ 3 < x ^ 3 := by nlinarith
    have h4 : (0.39269908 : ℝ) ^ 4 < x ^ 4 := by nlinarith
    have h5 : (0.39269908 : ℝ) ^ 5 < x ^ 5 := by nlinarith
    have h6 : (0.39269908 : ℝ) ^ 6 < x ^ 6 := by nlinarith
    linarith
  have hpow_hi :
      1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720 <
        (1.4809725 : ℝ) := by
    have h2 : x ^ 2 < (0.39269909 : ℝ) ^ 2 := by nlinarith
    have h3 : x ^ 3 < (0.39269909 : ℝ) ^ 3 := by nlinarith
    have h4 : x ^ 4 < (0.39269909 : ℝ) ^ 4 := by nlinarith
    have h5 : x ^ 5 < (0.39269909 : ℝ) ^ 5 := by nlinarith
    have h6 : x ^ 6 < (0.39269909 : ℝ) ^ 6 := by nlinarith
    linarith
  have herr : |x| ^ 7 * (((7 : ℕ).succ : ℝ) / ((7 : ℕ).factorial * (7 : ℕ))) < (5 : ℝ) / 10000000 := by
    rw [abs_of_nonneg hx_nonneg]
    have h7 : x ^ 7 < (0.39269909 : ℝ) ^ 7 := by
      have h2 : x ^ 2 < (0.39269909 : ℝ) ^ 2 := by nlinarith
      have h4 : x ^ 4 < (0.39269909 : ℝ) ^ 4 := by nlinarith
      have h6 : x ^ 6 < (0.39269909 : ℝ) ^ 6 := by nlinarith
      nlinarith
    norm_num [Nat.factorial] at *
    linarith
  have hexpx_lo : (1.4809718 : ℝ) < Real.exp x := by
    have h1 := (abs_sub_le_iff.mp hbound).2
    linarith
  have hexpx_hi : Real.exp x < (1.4809730 : ℝ) := by
    have h1 := (abs_sub_le_iff.mp hbound).1
    linarith
  have h32 : Real.exp (4 * Real.pi) = (((((Real.exp x) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    simp only [x]
    ring
  rw [h32]
  constructor
  · have p2 : (2.193277 : ℝ) < (Real.exp x) ^ 2 := by
      have h1 : (1.4809718 : ℝ) ^ 2 < (Real.exp x) ^ 2 :=
        pow_lt_pow_left₀ hexpx_lo (by norm_num) (by norm_num)
      linarith [show (2.193277 : ℝ) < (1.4809718 : ℝ) ^ 2 by norm_num]
    have p4 : (4.81046 : ℝ) < ((Real.exp x) ^ 2) ^ 2 := by
      have h1 : (2.193277 : ℝ) ^ 2 < ((Real.exp x) ^ 2) ^ 2 :=
        pow_lt_pow_left₀ p2 (by norm_num) (by norm_num)
      linarith [show (4.81046 : ℝ) < (2.193277 : ℝ) ^ 2 by norm_num]
    have p8 : (23.1405 : ℝ) < (((Real.exp x) ^ 2) ^ 2) ^ 2 := by
      have h1 : (4.81046 : ℝ) ^ 2 < (((Real.exp x) ^ 2) ^ 2) ^ 2 :=
        pow_lt_pow_left₀ p4 (by norm_num) (by norm_num)
      linarith [show (23.1405 : ℝ) < (4.81046 : ℝ) ^ 2 by norm_num]
    have p16 : (535.482 : ℝ) < ((((Real.exp x) ^ 2) ^ 2) ^ 2) ^ 2 := by
      have h1 : (23.1405 : ℝ) ^ 2 < ((((Real.exp x) ^ 2) ^ 2) ^ 2) ^ 2 :=
        pow_lt_pow_left₀ p8 (by norm_num) (by norm_num)
      linarith [show (535.482 : ℝ) < (23.1405 : ℝ) ^ 2 by norm_num]
    have h32lo : (535.482 : ℝ) ^ 2 < (((((Real.exp x) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 :=
      pow_lt_pow_left₀ p16 (by norm_num) (by norm_num)
    linarith [show (286740 : ℝ) < (535.482 : ℝ) ^ 2 by norm_num]
  · have p2 : (Real.exp x) ^ 2 < (2.193282 : ℝ) := by
      have h1 : (Real.exp x) ^ 2 < (1.4809730 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hexpx_hi (Real.exp_pos _).le (by norm_num)
      linarith [show (1.4809730 : ℝ) ^ 2 < (2.193282 : ℝ) by norm_num]
    have p4 : ((Real.exp x) ^ 2) ^ 2 < (4.81049 : ℝ) := by
      have h1 : ((Real.exp x) ^ 2) ^ 2 < (2.193282 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ p2 (sq_nonneg _) (by norm_num)
      linarith [show (2.193282 : ℝ) ^ 2 < (4.81049 : ℝ) by norm_num]
    have p8 : (((Real.exp x) ^ 2) ^ 2) ^ 2 < (23.1409 : ℝ) := by
      have h1 : (((Real.exp x) ^ 2) ^ 2) ^ 2 < (4.81049 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ p4 (sq_nonneg _) (by norm_num)
      linarith [show (4.81049 : ℝ) ^ 2 < (23.1409 : ℝ) by norm_num]
    have p16 : ((((Real.exp x) ^ 2) ^ 2) ^ 2) ^ 2 < (535.502 : ℝ) := by
      have h1 : ((((Real.exp x) ^ 2) ^ 2) ^ 2) ^ 2 < (23.1409 : ℝ) ^ 2 :=
        pow_lt_pow_left₀ p8 (sq_nonneg _) (by norm_num)
      linarith [show (23.1409 : ℝ) ^ 2 < (535.502 : ℝ) by norm_num]
    have h32hi : (((((Real.exp x) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 < (535.502 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ p16 (sq_nonneg _) (by norm_num)
    linarith [show (535.502 : ℝ) ^ 2 < (286763 : ℝ) by norm_num]

private lemma tsum_int_even {f : ℤ → ℝ} (hf : Summable f) (heven : ∀ k : ℤ, f (-k) = f k) :
    ∑' k : ℤ, f k = f 0 + 2 * ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
  have hnat : Summable (fun n : ℕ => f (n : ℤ)) :=
    hf.comp_injective Int.ofNat_injective
  have hneg : Summable (fun n : ℕ => f (-((n + 1 : ℕ) : ℤ))) := by
    have h1 : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) :=
      (summable_nat_add_iff 1).mpr hnat
    exact h1.congr (fun n => (heven _).symm)
  have hsplit : ∑' k : ℤ, f k = (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) := by
    have h := tsum_of_nat_of_neg_add_one hnat (by
      refine hneg.congr (fun n => ?_)
      simp only [Nat.cast_add, Nat.cast_one])
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hnat_split : ∑' n : ℕ, f (n : ℤ) = f 0 + ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) := by
    simpa using hnat.tsum_eq_zero_add
  have hneg_eq : ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) = ∑' n : ℕ, f ((n + 1 : ℕ) : ℤ) :=
    tsum_congr (fun n => heven _)
  rw [hsplit, hnat_split, hneg_eq]
  ring

private lemma square_torus_critical_bounds :
    twistedTorusDirect 1 (2 / Real.pi) = twistedTorusPoisson 1 (2 / Real.pi) ∧
    (636508 : ℝ) / 1000000 < twistedTorusDirect 1 (2 / Real.pi) ∧
    twistedTorusDirect 1 (2 / Real.pi) < (636509 : ℝ) / 1000000 ∧
    twistedTorusDirect 1 (2 / Real.pi) < 2 / Real.pi := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hK : 0 < 2 / Real.pi := by positivity
  have heq : twistedTorusDirect 1 (2 / Real.pi) = twistedTorusPoisson 1 (2 / Real.pi) :=
    twistedTorusDirect_eq_poisson 1 (2 / Real.pi) zero_lt_one hK
  refine ⟨heq, ?_⟩
  rw [heq]
  let q : ℝ := Real.exp (-4 * Real.pi)
  have hq_pos : 0 < q := Real.exp_pos _
  have h4pi := exp_four_pi_bounds
  have hq_inv : q = (Real.exp (4 * Real.pi))⁻¹ := by
    simp only [q, neg_mul, Real.exp_neg]
  have hq_lo : (3487 : ℝ) / 1000000000 < q := by
    rw [hq_inv, div_lt_iff₀ (by norm_num), mul_comm ((Real.exp _)⁻¹),
      ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
    linarith [h4pi.2]
  have hq_hi : q < (3488 : ℝ) / 1000000000 := by
    rw [hq_inv, lt_div_iff₀ (by norm_num), mul_comm ((Real.exp _)⁻¹),
      ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
    linarith [h4pi.1]
  have h4 : 0 < (4 : ℝ) := by norm_num
  have hsumD : Summable (fun k : ℤ => Real.exp (-4 * Real.pi * (k : ℝ) ^ 2)) := by
    have h := summable_thetaZ h4
    refine h.congr (fun k => ?_); congr 1; ring
  have hsumN : Summable (fun k : ℤ => (k : ℝ) ^ 2 * Real.exp (-4 * Real.pi * (k : ℝ) ^ 2)) := by
    have h := summable_thetaM h4
    refine h.congr (fun k => ?_); congr 2; ring
  let D : ℝ := ∑' k : ℤ, Real.exp (-4 * Real.pi * (k : ℝ) ^ 2)
  let N : ℝ := ∑' k : ℤ, (k : ℝ) ^ 2 * Real.exp (-4 * Real.pi * (k : ℝ) ^ 2)
  have hpois_eq : twistedTorusPoisson 1 (2 / Real.pi) = 2 / Real.pi - 16 * (N / D) := by
    unfold twistedTorusPoisson
    have hN_eq : (∑' k : ℤ, (k : ℝ) ^ 2 * Real.exp (-2 * Real.pi ^ 2 * 1 * (2 / Real.pi) * (k : ℝ) ^ 2)) = N := by
      refine tsum_congr (fun k => ?_); congr 2; field_simp [hpi.ne']; ring
    have hD_eq : (∑' k : ℤ, Real.exp (-2 * Real.pi ^ 2 * 1 * (2 / Real.pi) * (k : ℝ) ^ 2)) = D := by
      refine tsum_congr (fun k => ?_); congr 1; field_simp [hpi.ne']; ring
    rw [hN_eq, hD_eq]
    field_simp [hpi.ne']
    ring
  -- Express D and N via evenness
  have hD_even : D = 1 + 2 * ∑' n : ℕ, q ^ ((n + 1) ^ 2) := by
    have h := tsum_int_even hsumD (fun k => by simp)
    have h0 : Real.exp (-4 * Real.pi * ((0 : ℤ) : ℝ) ^ 2) = 1 := by simp
    rw [h0] at h
    refine h.trans ?_
    congr 2
    refine tsum_congr (fun n => ?_)
    simp only [q, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hN_even : N = 2 * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * q ^ ((n + 1) ^ 2) := by
    have h := tsum_int_even hsumN (fun k => by simp)
    have h0 : ((0 : ℤ) : ℝ) ^ 2 * Real.exp (-4 * Real.pi * ((0 : ℤ) : ℝ) ^ 2) = 0 := by simp
    rw [h0, zero_add] at h
    refine h.trans ?_
    congr 1
    refine tsum_congr (fun n => ?_)
    simp only [q, ← Real.exp_nat_mul, Int.cast_natCast]
    congr 2
    push_cast
    ring
  have hsum_qD : Summable (fun n : ℕ => q ^ ((n + 1) ^ 2)) := by
    have h1 := (summable_nat_add_iff 1).mpr (hsumD.comp_injective Int.ofNat_injective)
    refine h1.congr (fun n => ?_)
    simp only [Function.comp_apply, Int.ofNat_eq_natCast, Int.cast_natCast, q, ← Real.exp_nat_mul]
    congr 1; push_cast; ring
  have hsum_qN : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ 2 * q ^ ((n + 1) ^ 2)) := by
    have h1 := (summable_nat_add_iff 1).mpr (hsumN.comp_injective Int.ofNat_injective)
    refine h1.congr (fun n => ?_)
    simp only [Function.comp_apply, Int.ofNat_eq_natCast, Int.cast_natCast, q, ← Real.exp_nat_mul]
    congr 2; push_cast; ring
  -- Lower bounds: keep n = 0 term
  have hD_lo : 1 + 2 * q ≤ D := by
    rw [hD_even]
    have h0 : q ≤ ∑' n : ℕ, q ^ ((n + 1) ^ 2) := by
      have hterm := hsum_qD.le_tsum 0 (fun n _ => pow_nonneg hq_pos.le _)
      simpa using hterm
    linarith
  have hD_pos : 0 < D := by linarith
  have hN_lo : 2 * q ≤ N := by
    rw [hN_even]
    have h0 : q ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ 2 * q ^ ((n + 1) ^ 2) := by
      have hterm := hsum_qN.le_tsum 0 (fun n _ => mul_nonneg (sq_nonneg _) (pow_nonneg hq_pos.le _))
      simpa using hterm
    linarith
  have hN_pos : 0 < N := by linarith
  -- Upper bounds: split off n = 0 and dominate n + 1 ≥ 2 by geometric series in 4 * q^2
  have hr_lt : 4 * q ^ 2 < 1 / 2 := by nlinarith
  have hgeom : Summable (fun m : ℕ => (4 * q ^ 2) ^ m) :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  have hgeom_val : ∑' m : ℕ, (4 * q ^ 2) ^ m = (1 - 4 * q ^ 2)⁻¹ :=
    tsum_geometric_of_lt_one (by positivity) (by linarith)
  have htail_bound : ∀ m : ℕ,
      ((m + 2 : ℕ) : ℝ) ^ 2 * q ^ ((m + 2) ^ 2) ≤ (4 * q ^ 2) ^ (m + 2) := by
    intro m
    have h1 : ((m + 2 : ℕ) : ℝ) ^ 2 ≤ (4 : ℝ) ^ (m + 2) := by
      have hnat : (m + 2) ^ 2 ≤ 4 ^ (m + 2) := by
        induction m with
        | zero => norm_num
        | succ k ih =>
          have hpow : 4 ^ (k + 1 + 2) = 4 * 4 ^ (k + 2) := by
            rw [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ']
          have hstep : (k + 1 + 2) ^ 2 ≤ 4 * (k + 2) ^ 2 := by
            have h1 : (k + 1 + 2) ^ 2 ≤ (2 * (k + 2)) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            have h2 : (2 * (k + 2)) ^ 2 = 4 * (k + 2) ^ 2 := by ring
            omega
          calc
            (k + 1 + 2) ^ 2 ≤ 4 * (k + 2) ^ 2 := hstep
            _ ≤ 4 * 4 ^ (k + 2) := Nat.mul_le_mul_left 4 ih
            _ = 4 ^ (k + 1 + 2) := hpow.symm
      exact_mod_cast hnat
    have h2 : q ^ ((m + 2) ^ 2) ≤ (q ^ 2) ^ (m + 2) := by
      rw [← pow_mul]
      have hq1 : q ≤ 1 := by linarith
      have hexp : 2 * (m + 2) ≤ (m + 2) ^ 2 := by nlinarith
      exact pow_le_pow_of_le_one hq_pos.le hq1 hexp
    rw [mul_pow]
    exact mul_le_mul h1 h2 (pow_nonneg hq_pos.le _) (by positivity)
  have htail_sum :
      ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ 2 * q ^ ((m + 2) ^ 2) ≤ 32 * q ^ 4 := by
    have hsum_tail : Summable (fun m : ℕ => ((m + 2 : ℕ) : ℝ) ^ 2 * q ^ ((m + 2) ^ 2)) := by
      have h1 := (summable_nat_add_iff 1).mpr hsum_qN
      refine h1.congr (fun m => ?_)
      simp only [Nat.add_assoc]
    have hgeom_shift : Summable (fun m : ℕ => (4 * q ^ 2) ^ (m + 2)) :=
      (summable_nat_add_iff 2).mpr hgeom
    have hle : ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ 2 * q ^ ((m + 2) ^ 2) ≤
        ∑' m : ℕ, (4 * q ^ 2) ^ (m + 2) :=
      hsum_tail.tsum_le_tsum htail_bound hgeom_shift
    have hshift_eq : ∑' m : ℕ, (4 * q ^ 2) ^ (m + 2) = (4 * q ^ 2) ^ 2 * (1 - 4 * q ^ 2)⁻¹ := by
      have h1 : ∀ m : ℕ, (4 * q ^ 2) ^ (m + 2) = (4 * q ^ 2) ^ 2 * (4 * q ^ 2) ^ m := by
        intro m; rw [pow_add, mul_comm]
      rw [tsum_congr h1, tsum_mul_left, hgeom_val]
    rw [hshift_eq] at hle
    have hinv_le : (1 - 4 * q ^ 2)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hq4 : (4 * q ^ 2) ^ 2 * (1 - 4 * q ^ 2)⁻¹ ≤ 32 * q ^ 4 := by
      have hsq : (4 * q ^ 2) ^ 2 = 16 * q ^ 4 := by ring
      rw [hsq]
      nlinarith [pow_nonneg hq_pos.le 4]
    exact hle.trans hq4
  have hN_hi : N ≤ 2 * q + 64 * q ^ 4 := by
    rw [hN_even, hsum_qN.tsum_eq_zero_add]
    have h0 : ((0 + 1 : ℕ) : ℝ) ^ 2 * q ^ ((0 + 1) ^ 2) = q := by norm_num
    rw [h0]
    linarith [htail_sum]
  have hD_hi : D ≤ 1 + 2 * q + 64 * q ^ 4 := by
    rw [hD_even, hsum_qD.tsum_eq_zero_add]
    have h0 : q ^ ((0 + 1) ^ 2) = q := by norm_num
    rw [h0]
    have hsum_tailD : Summable (fun m : ℕ => q ^ ((m + 2) ^ 2)) := by
      have h1 := (summable_nat_add_iff 1).mpr hsum_qD
      refine h1.congr (fun m => ?_); simp only [Nat.add_assoc]
    have hsum_tailN : Summable (fun m : ℕ => ((m + 2 : ℕ) : ℝ) ^ 2 * q ^ ((m + 2) ^ 2)) := by
      have h1 := (summable_nat_add_iff 1).mpr hsum_qN
      refine h1.congr (fun m => ?_); simp only [Nat.add_assoc]
    have hle : ∑' m : ℕ, q ^ ((m + 2) ^ 2) ≤
        ∑' m : ℕ, ((m + 2 : ℕ) : ℝ) ^ 2 * q ^ ((m + 2) ^ 2) := by
      refine hsum_tailD.tsum_le_tsum (fun m => ?_) hsum_tailN
      have hm1 : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ m + 2 by omega)
        nlinarith
      nlinarith [pow_nonneg hq_pos.le ((m + 2) ^ 2)]
    linarith [hle.trans htail_sum]
  -- Final certified arithmetic bounds on 2 / π - 16 * (N / D)
  have hpi_lo : (3.14159265 : ℝ) < Real.pi := by linarith [Real.pi_gt_d20]
  have hpi_hi : Real.pi < (3.14159266 : ℝ) := by linarith [Real.pi_lt_d20]
  have h2pi_lo : (0.63661977 : ℝ) < 2 / Real.pi := by
    rw [lt_div_iff₀ hpi]; linarith
  have h2pi_hi : 2 / Real.pi < (0.63661978 : ℝ) := by
    rw [div_lt_iff₀ hpi]; linarith
  have hq4_tiny : 64 * q ^ 4 < (1 : ℝ) / 1000000000000 := by
    have hq_small : q < (1 : ℝ) / 100000 := by linarith
    have h2 : q ^ 2 < (1 : ℝ) / 10000000000 := by nlinarith
    have h4 : q ^ 4 < (1 : ℝ) / 100000000000000000000 := by nlinarith
    linarith
  have hND_hi : N / D < (6977 : ℝ) / 1000000000 := by
    rw [div_lt_iff₀ hD_pos]
    nlinarith [hN_hi, hD_lo, hq_hi, hq_lo, hq4_tiny]
  have hND_lo : (6973 : ℝ) / 1000000000 < N / D := by
    rw [lt_div_iff₀ hD_pos]
    nlinarith [hN_lo, hD_hi, hq_lo, hq_hi, hq4_tiny]
  rw [hpois_eq]
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linarith
  · have hpos : 0 < 16 * (N / D) := by positivity
    linarith

/-! ### Main Theorem (`target7_jacobi_theta_poisson_and_square_torus_jump`) -/

/-- **Target 7 (Section 1 Theorem 1.3 Eqs. 1.8--1.10, Section 5.3 — Unconditional):**
Exact Jacobi theta Poisson summation, exact Prokof'ev--Svistunov--Hasenbusch twisted-torus
identity, recovery of `K` as `τ → ∞`, and certified square-torus critical jump bounds. -/
public theorem target7_jacobi_theta_poisson_and_square_torus_jump :
    (∀ σ : ℝ, 0 < σ →
      jacobiTheta (σ ^ 2) =
        Real.sqrt (2 * Real.pi) * σ * ∑' k : ℤ, Real.exp (-2 * Real.pi ^ 2 * σ ^ 2 * (k : ℝ) ^ 2)) ∧
    (∀ τ K : ℝ, 0 < τ → 0 < K →
      twistedTorusDirect τ K = twistedTorusPoisson τ K) ∧
    (∀ K : ℝ, 0 < K →
      Filter.Tendsto (fun τ : ℝ => twistedTorusDirect τ K) Filter.atTop (nhds K)) ∧
    (twistedTorusDirect 1 (2 / Real.pi) = twistedTorusPoisson 1 (2 / Real.pi) ∧
      (636508 : ℝ) / 1000000 < twistedTorusDirect 1 (2 / Real.pi) ∧
      twistedTorusDirect 1 (2 / Real.pi) < (636509 : ℝ) / 1000000 ∧
      twistedTorusDirect 1 (2 / Real.pi) < 2 / Real.pi) :=
  ⟨fun σ hσ => jacobiTheta_poisson_clause σ hσ,
   fun τ K hτ hK => twistedTorusDirect_eq_poisson τ K hτ hK,
   fun K hK => twistedTorus_tendsto_K K hK,
   square_torus_critical_bounds⟩

end NelsonKosterlitzXY
