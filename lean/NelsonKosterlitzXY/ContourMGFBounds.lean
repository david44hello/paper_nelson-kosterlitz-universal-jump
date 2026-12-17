-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NelsonKosterlitzXY.Core
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Target 6: Modified Bessel Bounds, Complex Contour-Shift MGFs, and Constant-Flow Optimization

Unconditional proof of `target6_bessel_contour_mgf_and_villain_mgf` covering modified Bessel
bounds, pointwise McBryan--Spencer cosine and Villain quadratic contour shifts (Eq. 7.7),
uniform exponential-moment control from assumed Eq. (5.3), and constant-flow optimization (Eqs. 5.8--5.9).
-/

@[expose] public section

namespace NelsonKosterlitzXY

open scoped BigOperators Topology
open Filter

/-! ### Part 1: Modified Bessel `I_k(b)` Power-Series Bounds -/

private lemma factorial_mul_factorial_le_add (m r : ℕ) :
    m.factorial * r.factorial ≤ (m + r).factorial :=
  Nat.le_of_dvd (Nat.factorial_pos (m + r)) (Nat.factorial_mul_factorial_dvd_factorial_add m r)

private lemma besselI_zero_summable {b : ℝ} (hb : 0 < b) :
    Summable (fun r : ℕ =>
      (b / 2) ^ (0 + 2 * r) / ((r.factorial : ℝ) * ((0 + r).factorial : ℝ))) := by
  have hdom : Summable (fun r : ℕ => ((b / 2) ^ 2) ^ r / (r.factorial : ℝ)) :=
    Real.summable_pow_div_factorial ((b / 2) ^ 2)
  refine hdom.of_nonneg_of_le (fun r => by positivity) (fun r => ?_)
  have hfac1 : (1 : ℝ) ≤ (r.factorial : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos r)
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by positivity
  simp only [zero_add, pow_mul]
  rw [div_le_div_iff₀ (by positivity) hfac_pos]
  have hle : (r.factorial : ℝ) ≤ (r.factorial : ℝ) * (r.factorial : ℝ) := by nlinarith
  exact mul_le_mul_of_nonneg_left hle (by positivity)

private lemma besselI_term_le_zero (k : ℤ) {b : ℝ} (hb : 0 < b) (r : ℕ) :
    (b / 2) ^ (k.natAbs + 2 * r) / ((r.factorial : ℝ) * ((k.natAbs + r).factorial : ℝ)) ≤
      ((b / 2) ^ (0 + 2 * r) / ((r.factorial : ℝ) * ((0 + r).factorial : ℝ))) *
        ((b / 2) ^ k.natAbs / (k.natAbs.factorial : ℝ)) := by
  have hfac : ((k.natAbs.factorial : ℝ) * (r.factorial : ℝ)) ≤ ((k.natAbs + r).factorial : ℝ) := by
    exact_mod_cast factorial_mul_factorial_le_add k.natAbs r
  have hnum : (b / 2) ^ (k.natAbs + 2 * r) = (b / 2) ^ (0 + 2 * r) * (b / 2) ^ k.natAbs := by
    rw [zero_add, pow_add, mul_comm]
  rw [hnum, div_mul_div_comm]
  have hden :
      ((r.factorial : ℝ) * ((0 + r).factorial : ℝ)) * (k.natAbs.factorial : ℝ) ≤
        (r.factorial : ℝ) * ((k.natAbs + r).factorial : ℝ) := by
    simp only [zero_add]
    calc
      (r.factorial : ℝ) * (r.factorial : ℝ) * (k.natAbs.factorial : ℝ)
          = (r.factorial : ℝ) * ((k.natAbs.factorial : ℝ) * (r.factorial : ℝ)) := by ring
      _ ≤ (r.factorial : ℝ) * ((k.natAbs + r).factorial : ℝ) :=
          mul_le_mul_of_nonneg_left hfac (by positivity)
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden

private lemma besselI_clause (k : ℤ) (b : ℝ) (hb : 0 < b) :
    Summable (fun r : ℕ => (b / 2) ^ (k.natAbs + 2 * r) /
      ((r.factorial : ℝ) * ((k.natAbs + r).factorial : ℝ))) ∧
    besselI (-k) b = besselI k b ∧
    0 < besselI k b ∧
    besselI k b ≤ besselI 0 b * ((b / 2) ^ k.natAbs / (k.natAbs.factorial : ℝ)) := by
  have hsum0 : Summable (fun r : ℕ =>
      (b / 2) ^ (0 + 2 * r) / ((r.factorial : ℝ) * ((0 + r).factorial : ℝ))) :=
    besselI_zero_summable hb
  have hsumk : Summable (fun r : ℕ =>
      (b / 2) ^ (k.natAbs + 2 * r) / ((r.factorial : ℝ) * ((k.natAbs + r).factorial : ℝ))) := by
    refine (hsum0.mul_right ((b / 2) ^ k.natAbs / (k.natAbs.factorial : ℝ))).of_nonneg_of_le
      (fun r => by positivity) (fun r => besselI_term_le_zero k hb r)
  refine ⟨hsumk, ?_, ?_, ?_⟩
  · simp [besselI, Int.natAbs_neg]
  · have hterm0 :
        0 < (b / 2) ^ (k.natAbs + 2 * 0) /
          (((0 : ℕ).factorial : ℝ) * ((k.natAbs + 0).factorial : ℝ)) := by
      positivity
    exact lt_of_lt_of_le hterm0 (hsumk.le_tsum 0 (fun r _ => by positivity))
  · unfold besselI
    simp only [Int.natAbs_zero]
    rw [← tsum_mul_right]
    exact hsumk.tsum_le_tsum (fun r => besselI_term_le_zero k hb r)
      (hsum0.mul_right _)

/-! ### Part 2 & 3: McBryan--Spencer Cosine and Villain Quadratic Contour Shifts -/

private lemma mcbryan_spencer_shift (θ x : ℝ) :
    (Complex.cos ((θ : ℂ) + Complex.I * (x : ℂ))).re = Real.cos θ * Real.cosh x ∧
    Real.cos θ * Real.cosh x ≤ Real.cos θ + (Real.cosh x - 1) := by
  constructor
  · rw [Complex.cos_add]
    have h1 : Complex.cos (Complex.I * (x : ℂ)) = (Real.cosh x : ℂ) := by
      rw [mul_comm, Complex.cos_mul_I, Complex.ofReal_cosh]
    have h2 : Complex.sin (Complex.I * (x : ℂ)) = (Real.sinh x : ℂ) * Complex.I := by
      rw [mul_comm, Complex.sin_mul_I, Complex.ofReal_sinh]
    rw [h1, h2, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul]
  · have hcos : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hcosh : 1 ≤ Real.cosh x := Real.one_le_cosh x
    nlinarith

private lemma villain_quadratic_shift (b θ x : ℝ) :
    (-((b : ℂ) / 2) * ((θ : ℂ) + Complex.I * (x : ℂ)) ^ 2).re =
      -(b / 2) * θ ^ 2 + (b / 2) * x ^ 2 := by
  simp [sq, mul_add, add_mul]

/-! ### Part 4: Winding MGF Limits and Uniform Exponential-Moment Bound -/

private lemma cosh_sub_one_eq_two_sinh_sq (u : ℝ) :
    Real.cosh u - 1 = 2 * (Real.sinh (u / 2)) ^ 2 := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have h1 : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
    rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(u / 2)) * Real.exp (-(u / 2)) = Real.exp (-u) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp (u / 2) * Real.exp (-(u / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [sq (Real.exp (u / 2) - Real.exp (-(u / 2)))]

private lemma tendsto_cosh_sub_one_div_sq :
    Tendsto (fun u : ℝ => (Real.cosh u - 1) / u ^ 2) (nhdsWithin 0 ({0}ᶜ)) (nhds (1 / 2)) := by
  have hsinh_deriv : HasDerivAt Real.sinh 1 0 := by
    simpa using Real.hasDerivAt_sinh 0
  have hsinh_lim : Tendsto (fun t : ℝ => Real.sinh t / t) (nhdsWithin 0 ({0}ᶜ)) (nhds 1) := by
    have h := hsinh_deriv.tendsto_slope_zero
    simpa [smul_eq_mul, div_eq_inv_mul] using h
  have hhalf : Tendsto (fun u : ℝ => u / 2) (nhdsWithin 0 ({0}ᶜ)) (nhdsWithin 0 ({0}ᶜ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun u : ℝ => u / 2) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact div_ne_zero hu two_ne_zero
  have hcomp : Tendsto (fun u : ℝ => (1 / 2 : ℝ) * (Real.sinh (u / 2) / (u / 2)) ^ 2)
      (nhdsWithin 0 ({0}ᶜ)) (nhds ((1 / 2 : ℝ) * 1 ^ 2)) :=
    ((hsinh_lim.comp hhalf).pow 2).const_mul (1 / 2)
  rw [one_pow, mul_one] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  rw [cosh_sub_one_eq_two_sinh_sq]
  have hu2 : u ≠ 0 := hu
  field_simp [hu2]

private lemma tendsto_mgf_exp1 {b τ lam₀ : ℝ} {L₁ L₂ : ℕ → ℕ}
    (hlam₀ : 0 < lam₀)
    (hL : ∀ n, 2 ≤ L₁ n ∧ 2 ≤ L₂ n)
    (hL₁ : Tendsto L₁ atTop atTop)
    (hratio : Tendsto (fun n => (L₂ n : ℝ) / (L₁ n : ℝ)) atTop (nhds τ)) :
    Tendsto (fun n => b * (L₁ n : ℝ) * (L₂ n : ℝ) * (Real.cosh (2 * lam₀ / (L₁ n : ℝ)) - 1))
      atTop (nhds (2 * b * τ * lam₀ ^ 2)) := by
  have hL₁R : Tendsto (fun n => (L₁ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hL₁
  have hu : Tendsto (fun n => 2 * lam₀ / (L₁ n : ℝ)) atTop (nhdsWithin 0 ({0}ᶜ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall (fun n => ?_)⟩
    · exact tendsto_const_nhds.div_atTop hL₁R
    · have h1 : (0 : ℝ) < (L₁ n : ℝ) := by
        have := (hL n).1; positivity
      exact div_ne_zero (by positivity) h1.ne'
  have hq : Tendsto (fun n => (Real.cosh (2 * lam₀ / (L₁ n : ℝ)) - 1) / (2 * lam₀ / (L₁ n : ℝ)) ^ 2)
      atTop (nhds (1 / 2)) :=
    tendsto_cosh_sub_one_div_sq.comp hu
  have hprod :
      Tendsto (fun n =>
        b * (2 * lam₀) ^ 2 * ((L₂ n : ℝ) / (L₁ n : ℝ)) *
          ((Real.cosh (2 * lam₀ / (L₁ n : ℝ)) - 1) / (2 * lam₀ / (L₁ n : ℝ)) ^ 2))
        atTop (nhds (b * (2 * lam₀) ^ 2 * τ * (1 / 2))) :=
    ((hratio.const_mul (b * (2 * lam₀) ^ 2)).mul hq)
  have htarget : b * (2 * lam₀) ^ 2 * τ * (1 / 2) = 2 * b * τ * lam₀ ^ 2 := by ring
  rw [htarget] at hprod
  refine hprod.congr (fun n => ?_)
  have h1 : (L₁ n : ℝ) ≠ 0 := by
    have := (hL n).1; positivity
  have hl : (2 * lam₀ : ℝ) ≠ 0 := by positivity
  field_simp [h1, hl]

private lemma tendsto_mgf_exp2 {b τ lam₀ : ℝ} {L₁ L₂ : ℕ → ℕ}
    (hτ : 0 < τ) (hlam₀ : 0 < lam₀)
    (hL : ∀ n, 2 ≤ L₁ n ∧ 2 ≤ L₂ n)
    (hL₁ : Tendsto L₁ atTop atTop)
    (hratio : Tendsto (fun n => (L₂ n : ℝ) / (L₁ n : ℝ)) atTop (nhds τ)) :
    Tendsto (fun n => b * (L₁ n : ℝ) * (L₂ n : ℝ) * (Real.cosh (2 * lam₀ / (L₂ n : ℝ)) - 1))
      atTop (nhds (2 * b * lam₀ ^ 2 / τ)) := by
  have hL₁R : Tendsto (fun n => (L₁ n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hL₁
  have hL₂R : Tendsto (fun n => (L₂ n : ℝ)) atTop atTop := by
    have hmul : Tendsto (fun n => (L₁ n : ℝ) * ((L₂ n : ℝ) / (L₁ n : ℝ))) atTop atTop :=
      Filter.Tendsto.atTop_mul_pos hτ hL₁R hratio
    refine hmul.congr (fun n => ?_)
    have h1 : (L₁ n : ℝ) ≠ 0 := by have := (hL n).1; positivity
    field_simp [h1]
  have hv : Tendsto (fun n => 2 * lam₀ / (L₂ n : ℝ)) atTop (nhdsWithin 0 ({0}ᶜ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall (fun n => ?_)⟩
    · exact tendsto_const_nhds.div_atTop hL₂R
    · have h2 : (0 : ℝ) < (L₂ n : ℝ) := by have := (hL n).2; positivity
      exact div_ne_zero (by positivity) h2.ne'
  have hq : Tendsto (fun n => (Real.cosh (2 * lam₀ / (L₂ n : ℝ)) - 1) / (2 * lam₀ / (L₂ n : ℝ)) ^ 2)
      atTop (nhds (1 / 2)) :=
    tendsto_cosh_sub_one_div_sq.comp hv
  have hinv : Tendsto (fun n => ((L₂ n : ℝ) / (L₁ n : ℝ))⁻¹) atTop (nhds τ⁻¹) :=
    hratio.inv₀ hτ.ne'
  have hprod :
      Tendsto (fun n =>
        b * (2 * lam₀) ^ 2 * ((L₂ n : ℝ) / (L₁ n : ℝ))⁻¹ *
          ((Real.cosh (2 * lam₀ / (L₂ n : ℝ)) - 1) / (2 * lam₀ / (L₂ n : ℝ)) ^ 2))
        atTop (nhds (b * (2 * lam₀) ^ 2 * τ⁻¹ * (1 / 2))) :=
    ((hinv.const_mul (b * (2 * lam₀) ^ 2)).mul hq)
  have htarget : b * (2 * lam₀) ^ 2 * τ⁻¹ * (1 / 2) = 2 * b * lam₀ ^ 2 / τ := by ring
  rw [htarget] at hprod
  refine hprod.congr (fun n => ?_)
  have h1 : (L₁ n : ℝ) ≠ 0 := by have := (hL n).1; positivity
  have h2 : (L₂ n : ℝ) ≠ 0 := by have := (hL n).2; positivity
  have hl : (2 * lam₀ : ℝ) ≠ 0 := by positivity
  field_simp [h1, h2, hl]

private lemma exp_abs_sum_le (lam₀ x y : ℝ) :
    Real.exp (lam₀ * (|x| + |y|)) ≤
      (1 / 2 : ℝ) * (Real.exp (-(2 * lam₀) * x) + Real.exp (-(-(2 * lam₀)) * x) +
        Real.exp (-(2 * lam₀) * y) + Real.exp (-(-(2 * lam₀)) * y)) := by
  have hamgm :
      Real.exp (lam₀ * |x|) * Real.exp (lam₀ * |y|) ≤
        (1 / 2 : ℝ) * ((Real.exp (lam₀ * |x|)) ^ 2 + (Real.exp (lam₀ * |y|)) ^ 2) := by
    nlinarith [sq_nonneg (Real.exp (lam₀ * |x|) - Real.exp (lam₀ * |y|))]
  have hsplit : Real.exp (lam₀ * (|x| + |y|)) = Real.exp (lam₀ * |x|) * Real.exp (lam₀ * |y|) := by
    rw [mul_add, Real.exp_add]
  have hxsq : (Real.exp (lam₀ * |x|)) ^ 2 = Real.exp (2 * lam₀ * |x|) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hysq : (Real.exp (lam₀ * |y|)) ^ 2 = Real.exp (2 * lam₀ * |y|) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have habs : ∀ z : ℝ, Real.exp (2 * lam₀ * |z|) ≤
      Real.exp (-(2 * lam₀) * z) + Real.exp (-(-(2 * lam₀)) * z) := by
    intro z
    rcases le_or_gt 0 z with hz | hz
    · rw [abs_of_nonneg hz]
      have hpos : 0 ≤ Real.exp (-(2 * lam₀) * z) := (Real.exp_pos _).le
      have heq : -(-(2 * lam₀)) * z = 2 * lam₀ * z := by ring
      rw [heq]; linarith
    · rw [abs_of_neg hz]
      have hpos : 0 ≤ Real.exp (-(-(2 * lam₀)) * z) := (Real.exp_pos _).le
      have heq : -(2 * lam₀) * z = 2 * lam₀ * (-z) := by ring
      rw [heq]; linarith
  rw [hsplit]
  calc
    Real.exp (lam₀ * |x|) * Real.exp (lam₀ * |y|)
        ≤ (1 / 2 : ℝ) * (Real.exp (2 * lam₀ * |x|) + Real.exp (2 * lam₀ * |y|)) := by
          rw [← hxsq, ← hysq]; exact hamgm
    _ ≤ (1 / 2 : ℝ) * (Real.exp (-(2 * lam₀) * x) + Real.exp (-(-(2 * lam₀)) * x) +
          Real.exp (-(2 * lam₀) * y) + Real.exp (-(-(2 * lam₀)) * y)) := by
          linarith [habs x, habs y]

private lemma uniform_exp_moment_clause {b τ lam₀ : ℝ} {L₁ L₂ : ℕ → ℕ}
    (hτ : 0 < τ) (hlam₀ : 0 < lam₀)
    (hL : ∀ n, 2 ≤ L₁ n ∧ 2 ≤ L₂ n)
    (hL₁ : Tendsto L₁ atTop atTop)
    (hratio : Tendsto (fun n => (L₂ n : ℝ) / (L₁ n : ℝ)) atTop (nhds τ))
    (p : ℕ → ℤ × ℤ → ℝ)
    (hp_nonneg : ∀ n m, 0 ≤ p n m)
    (hmgf2 : ∀ n (lam : ℝ),
      Summable (fun m : ℤ × ℤ => Real.exp (-lam * (m.2 : ℝ)) * p n m) ∧
      ∑' m : ℤ × ℤ, Real.exp (-lam * (m.2 : ℝ)) * p n m ≤
        Real.exp (b * (L₁ n : ℝ) * (L₂ n : ℝ) * (Real.cosh (lam / (L₁ n : ℝ)) - 1)))
    (hmgf1 : ∀ n (lam : ℝ),
      Summable (fun m : ℤ × ℤ => Real.exp (-lam * (m.1 : ℝ)) * p n m) ∧
      ∑' m : ℤ × ℤ, Real.exp (-lam * (m.1 : ℝ)) * p n m ≤
        Real.exp (b * (L₁ n : ℝ) * (L₂ n : ℝ) * (Real.cosh (lam / (L₂ n : ℝ)) - 1))) :
    ∃ C_exp : ℝ, 0 ≤ C_exp ∧ ∀ n : ℕ,
      Summable (fun m : ℤ × ℤ => Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * p n m) ∧
      ∑' m : ℤ × ℤ, Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * p n m ≤ C_exp := by
  let A : ℕ → ℝ := fun n =>
    Real.exp (b * (L₁ n : ℝ) * (L₂ n : ℝ) * (Real.cosh (2 * lam₀ / (L₁ n : ℝ)) - 1))
  let B : ℕ → ℝ := fun n =>
    Real.exp (b * (L₁ n : ℝ) * (L₂ n : ℝ) * (Real.cosh (2 * lam₀ / (L₂ n : ℝ)) - 1))
  have hA : Tendsto A atTop (nhds (Real.exp (2 * b * τ * lam₀ ^ 2))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (tendsto_mgf_exp1 hlam₀ hL hL₁ hratio)
  have hB : Tendsto B atTop (nhds (Real.exp (2 * b * lam₀ ^ 2 / τ))) :=
    Real.continuous_exp.continuousAt.tendsto.comp (tendsto_mgf_exp2 hτ hlam₀ hL hL₁ hratio)
  have hAB : Tendsto (fun n => A n + B n) atTop
      (nhds (Real.exp (2 * b * τ * lam₀ ^ 2) + Real.exp (2 * b * lam₀ ^ 2 / τ))) :=
    hA.add hB
  obtain ⟨C₀, hC₀⟩ := hAB.bddAbove_range
  refine ⟨max C₀ 0, le_max_right _ _, fun n => ?_⟩
  have hs1p := (hmgf1 n (2 * lam₀)).1
  have hs1m := (hmgf1 n (-(2 * lam₀))).1
  have hs2p := (hmgf2 n (2 * lam₀)).1
  have hs2m := (hmgf2 n (-(2 * lam₀))).1
  let g : ℤ × ℤ → ℝ := fun m =>
    (1 / 2 : ℝ) * ((Real.exp (-(2 * lam₀) * (m.1 : ℝ)) * p n m +
      Real.exp (-(-(2 * lam₀)) * (m.1 : ℝ)) * p n m) +
      (Real.exp (-(2 * lam₀) * (m.2 : ℝ)) * p n m +
      Real.exp (-(-(2 * lam₀)) * (m.2 : ℝ)) * p n m))
  have hsg : Summable g := ((hs1p.add hs1m).add (hs2p.add hs2m)).mul_left (1 / 2)
  have hle : ∀ m : ℤ × ℤ,
      Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * p n m ≤ g m := by
    intro m
    have h := mul_le_mul_of_nonneg_right (exp_abs_sum_le lam₀ (m.1 : ℝ) (m.2 : ℝ)) (hp_nonneg n m)
    refine h.trans_eq ?_
    simp only [g]
    ring
  have hsum : Summable (fun m : ℤ × ℤ => Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * p n m) :=
    hsg.of_nonneg_of_le (fun m => mul_nonneg (Real.exp_pos _).le (hp_nonneg n m)) hle
  refine ⟨hsum, ?_⟩
  have htsum_le : ∑' m : ℤ × ℤ, Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * p n m ≤ ∑' m, g m :=
    hsum.tsum_le_tsum hle hsg
  have hg_eval : ∑' m, g m =
      (1 / 2 : ℝ) * (((∑' m, Real.exp (-(2 * lam₀) * (m.1 : ℝ)) * p n m) +
        (∑' m, Real.exp (-(-(2 * lam₀)) * (m.1 : ℝ)) * p n m)) +
        ((∑' m, Real.exp (-(2 * lam₀) * (m.2 : ℝ)) * p n m) +
        (∑' m, Real.exp (-(-(2 * lam₀)) * (m.2 : ℝ)) * p n m))) := by
    simp only [g]
    rw [tsum_mul_left, (hs1p.add hs1m).tsum_add (hs2p.add hs2m),
      hs1p.tsum_add hs1m, hs2p.tsum_add hs2m]
  have hb1p := (hmgf1 n (2 * lam₀)).2
  have hb1m : ∑' m : ℤ × ℤ, Real.exp (-(-(2 * lam₀)) * (m.1 : ℝ)) * p n m ≤ B n := by
    have h := (hmgf1 n (-(2 * lam₀))).2
    have hneg : Real.cosh (-(2 * lam₀) / (L₂ n : ℝ)) = Real.cosh (2 * lam₀ / (L₂ n : ℝ)) := by
      rw [neg_div, Real.cosh_neg]
    simpa only [B, hneg] using h
  have hb2p := (hmgf2 n (2 * lam₀)).2
  have hb2m : ∑' m : ℤ × ℤ, Real.exp (-(-(2 * lam₀)) * (m.2 : ℝ)) * p n m ≤ A n := by
    have h := (hmgf2 n (-(2 * lam₀))).2
    have hneg : Real.cosh (-(2 * lam₀) / (L₁ n : ℝ)) = Real.cosh (2 * lam₀ / (L₁ n : ℝ)) := by
      rw [neg_div, Real.cosh_neg]
    simpa only [A, hneg] using h
  have hAB_le : A n + B n ≤ C₀ := hC₀ ⟨n, rfl⟩
  have hbound : ∑' m, g m ≤ A n + B n := by
    rw [hg_eval]
    linarith [hb1p, hb1m, hb2p, hb2m]
  exact htsum_le.trans (hbound.trans (hAB_le.trans (le_max_left _ _)))

/-! ### Part 5: Constant-Flow Quadratic Optimization -/

private lemma constant_flow_clause (τ : ℝ) (m₁ m₂ : ℤ) (hτ : 0 < τ) :
    (∀ a : ℝ, 0 < a →
      (∀ w₁ w₂ : ℝ,
        -(2 * Real.pi ^ 2 / a) * (τ * (m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2 / τ) ≤
          -2 * Real.pi * (τ * w₁ * (m₁ : ℝ) + w₂ * (m₂ : ℝ)) + (a / 2) * τ * (w₁ ^ 2 + w₂ ^ 2)) ∧
      (∃ w₁ w₂ : ℝ,
        -2 * Real.pi * (τ * w₁ * (m₁ : ℝ) + w₂ * (m₂ : ℝ)) + (a / 2) * τ * (w₁ ^ 2 + w₂ ^ 2) =
          -(2 * Real.pi ^ 2 / a) * (τ * (m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2 / τ))) ∧
    ((m₁ ≠ 0 ∨ m₂ ≠ 0) → ∀ B : ℝ, ∃ w₁ w₂ : ℝ,
      -2 * Real.pi * (τ * w₁ * (m₁ : ℝ) + w₂ * (m₂ : ℝ)) ≤ B) := by
  constructor
  · intro a ha
    have hsq : ∀ w₁ w₂ : ℝ,
        -2 * Real.pi * (τ * w₁ * (m₁ : ℝ) + w₂ * (m₂ : ℝ)) + (a / 2) * τ * (w₁ ^ 2 + w₂ ^ 2) -
          (-(2 * Real.pi ^ 2 / a) * (τ * (m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2 / τ)) =
          (a / 2) * τ * (w₁ - 2 * Real.pi * (m₁ : ℝ) / a) ^ 2 +
            (a / 2) * τ * (w₂ - 2 * Real.pi * (m₂ : ℝ) / (τ * a)) ^ 2 := by
      intro w₁ w₂
      field_simp [ha.ne', hτ.ne']
      ring
    refine ⟨fun w₁ w₂ => ?_, ?_⟩
    · have hnonneg :
          0 ≤ (a / 2) * τ * (w₁ - 2 * Real.pi * (m₁ : ℝ) / a) ^ 2 +
            (a / 2) * τ * (w₂ - 2 * Real.pi * (m₂ : ℝ) / (τ * a)) ^ 2 := by
        positivity
      linarith [hsq w₁ w₂]
    · refine ⟨2 * Real.pi * (m₁ : ℝ) / a, 2 * Real.pi * (m₂ : ℝ) / (τ * a), ?_⟩
      have h0 := hsq (2 * Real.pi * (m₁ : ℝ) / a) (2 * Real.pi * (m₂ : ℝ) / (τ * a))
      simp only [sub_self, zero_pow two_ne_zero, mul_zero, add_zero] at h0
      linarith
  · intro hne B
    have hS : 0 < τ * (m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2 := by
      rcases hne with hm₁ | hm₂
      · have h1 : (m₁ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm₁
        have h1sq : 0 < (m₁ : ℝ) ^ 2 := sq_pos_of_ne_zero h1
        have h2sq : 0 ≤ (m₂ : ℝ) ^ 2 := sq_nonneg _
        nlinarith
      · have h2 : (m₂ : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm₂
        have h2sq : 0 < (m₂ : ℝ) ^ 2 := sq_pos_of_ne_zero h2
        have h1sq : 0 ≤ τ * (m₁ : ℝ) ^ 2 := mul_nonneg hτ.le (sq_nonneg _)
        linarith
    have hpi : 0 < Real.pi := Real.pi_pos
    let t : ℝ := (|B| + 1) / (2 * Real.pi * (τ * (m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2))
    refine ⟨t * (m₁ : ℝ), t * (m₂ : ℝ), ?_⟩
    have heval :
        -2 * Real.pi * (τ * (t * (m₁ : ℝ)) * (m₁ : ℝ) + (t * (m₂ : ℝ)) * (m₂ : ℝ)) =
          -(|B| + 1) := by
      simp only [t]
      field_simp [hpi.ne', hS.ne']
    rw [heval]
    linarith [neg_abs_le B]

/-! ### Main Theorem (`target6_bessel_contour_mgf_and_villain_mgf`) -/

/-- **Target 6 (Section 5 Lemma 5.1, Proposition 5.3 Eqs. 5.8--5.9, Section 7 Eq. 7.7 — Unconditional):**
Modified Bessel bounds, pointwise McBryan--Spencer cosine and Villain quadratic contour shifts,
XY cosh-MGF quadratic limits and uniform exponential-moment control from assumed Eq. (5.3),
and constant-flow optimization. -/
public theorem target6_bessel_contour_mgf_and_villain_mgf :
    (∀ (k : ℤ) (b : ℝ), 0 < b →
      Summable (fun r : ℕ => (b / 2) ^ (k.natAbs + 2 * r) /
        ((r.factorial : ℝ) * ((k.natAbs + r).factorial : ℝ))) ∧
      besselI (-k) b = besselI k b ∧
      0 < besselI k b ∧
      besselI k b ≤ besselI 0 b * ((b / 2) ^ k.natAbs / (k.natAbs.factorial : ℝ))) ∧
    (∀ θ x : ℝ,
      (Complex.cos ((θ : ℂ) + Complex.I * (x : ℂ))).re = Real.cos θ * Real.cosh x ∧
      Real.cos θ * Real.cosh x ≤ Real.cos θ + (Real.cosh x - 1)) ∧
    (∀ b θ x : ℝ,
      (-((b : ℂ) / 2) * ((θ : ℂ) + Complex.I * (x : ℂ)) ^ 2).re =
        -(b / 2) * θ ^ 2 + (b / 2) * x ^ 2) ∧
    (∀ (b τ lam₀ : ℝ) (L₁ L₂ : ℕ → ℕ),
      0 < b → 0 < τ → 0 < lam₀ →
      (∀ n, 2 ≤ L₁ n ∧ 2 ≤ L₂ n) →
      Filter.Tendsto L₁ Filter.atTop Filter.atTop →
      Filter.Tendsto (fun n => (L₂ n : ℝ) / (L₁ n : ℝ)) Filter.atTop (nhds τ) →
      Filter.Tendsto (fun n => b * (L₁ n : ℝ) * (L₂ n : ℝ) * (Real.cosh (2 * lam₀ / (L₁ n : ℝ)) - 1))
        Filter.atTop (nhds (2 * b * τ * lam₀ ^ 2)) ∧
      Filter.Tendsto (fun n => b * (L₁ n : ℝ) * (L₂ n : ℝ) * (Real.cosh (2 * lam₀ / (L₂ n : ℝ)) - 1))
        Filter.atTop (nhds (2 * b * lam₀ ^ 2 / τ)) ∧
      ∀ (p : ℕ → ℤ × ℤ → ℝ),
        (∀ n m, 0 ≤ p n m) →
        (∀ n (lam : ℝ),
          Summable (fun m : ℤ × ℤ => Real.exp (-lam * (m.2 : ℝ)) * p n m) ∧
          ∑' m : ℤ × ℤ, Real.exp (-lam * (m.2 : ℝ)) * p n m ≤
            Real.exp (b * (L₁ n : ℝ) * (L₂ n : ℝ) * (Real.cosh (lam / (L₁ n : ℝ)) - 1))) →
        (∀ n (lam : ℝ),
          Summable (fun m : ℤ × ℤ => Real.exp (-lam * (m.1 : ℝ)) * p n m) ∧
          ∑' m : ℤ × ℤ, Real.exp (-lam * (m.1 : ℝ)) * p n m ≤
            Real.exp (b * (L₁ n : ℝ) * (L₂ n : ℝ) * (Real.cosh (lam / (L₂ n : ℝ)) - 1))) →
        ∃ C_exp : ℝ, 0 ≤ C_exp ∧ ∀ n : ℕ,
          Summable (fun m : ℤ × ℤ => Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * p n m) ∧
          ∑' m : ℤ × ℤ, Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * p n m ≤ C_exp) ∧
    (∀ (τ : ℝ) (m₁ m₂ : ℤ), 0 < τ →
      (∀ a : ℝ, 0 < a →
        (∀ w₁ w₂ : ℝ,
          -(2 * Real.pi ^ 2 / a) * (τ * (m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2 / τ) ≤
            -2 * Real.pi * (τ * w₁ * (m₁ : ℝ) + w₂ * (m₂ : ℝ)) + (a / 2) * τ * (w₁ ^ 2 + w₂ ^ 2)) ∧
        (∃ w₁ w₂ : ℝ,
          -2 * Real.pi * (τ * w₁ * (m₁ : ℝ) + w₂ * (m₂ : ℝ)) + (a / 2) * τ * (w₁ ^ 2 + w₂ ^ 2) =
            -(2 * Real.pi ^ 2 / a) * (τ * (m₁ : ℝ) ^ 2 + (m₂ : ℝ) ^ 2 / τ))) ∧
      ((m₁ ≠ 0 ∨ m₂ ≠ 0) → ∀ B : ℝ, ∃ w₁ w₂ : ℝ,
        -2 * Real.pi * (τ * w₁ * (m₁ : ℝ) + w₂ * (m₂ : ℝ)) ≤ B)) :=
  ⟨fun k b hb => besselI_clause k b hb,
   fun θ x => mcbryan_spencer_shift θ x,
   fun b θ x => villain_quadratic_shift b θ x,
   fun _b _τ _lam₀ _L₁ _L₂ _hb hτ hlam₀ hL hL₁ hratio =>
     ⟨tendsto_mgf_exp1 hlam₀ hL hL₁ hratio,
      tendsto_mgf_exp2 hτ hlam₀ hL hL₁ hratio,
      fun p hp hmgf2 hmgf1 => uniform_exp_moment_clause hτ hlam₀ hL hL₁ hratio p hp hmgf2 hmgf1⟩,
   fun τ m₁ m₂ hτ => constant_flow_clause τ m₁ m₂ hτ⟩

end NelsonKosterlitzXY
