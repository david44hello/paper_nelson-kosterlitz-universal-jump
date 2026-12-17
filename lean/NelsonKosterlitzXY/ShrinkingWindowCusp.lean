-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NelsonKosterlitzXY.Core

/-!
# Target 3 — Shrinking-Window Contraction, Amplitude Product `A_XY * C_NK = 1`, and Exponent Cusp

Proves `target3_shrinking_window_and_cusp_amplitude`:
1. All-future-stops shrinking-window contraction `M(K₀) ≤ (11/8) η` (Theorem 3.4, Eq. 3.17);
2. Zero-`O(u²)` variance readout algebra `a'(1 + u/(1-u)) = a'/(1-u)` and lower bound
   `(a'/2) |u₁ - u₂| ≤ |a'/(1-u₁) - a'/(1-u₂)|` on `|u_i| ≤ 1/4` (Lemma 3.3(2), Eq. 3.11);
3. Exact cross-transition amplitude product `A_XY * C_NK = 1` and cusp expansion of
   `8π / (1 - (k₀ / (2 log L)) √ε)` (Theorem 1.2, Eq. 1.5, Theorem 3.4);
4. Spin-exponent cusp `(1/4 - η(b_c + ε)) / √ε → (π/8) C_NK` and universal ratio `π/8`
   (Theorem 1.4(3), Eqs. 1.13--1.14).
-/

@[expose] public section

namespace NelsonKosterlitzXY

open scoped Topology
open Filter

private lemma shrinking_window_contraction (M : ℕ → ℝ) (ρ η : ℝ) (K₀ : ℕ)
    (_hρ : 0 ≤ ρ) (hη : 0 ≤ η) (hM0 : M 0 ≤ ρ) (hK₀ : ((2 : ℝ) ^ K₀)⁻¹ * ρ ≤ η / 8)
    (hstep : ∀ r < K₀, M (r + 1) ≤ (1 / 2) * M r + (5 / 8) * η) :
    M K₀ ≤ (11 / 8) * η := by
  have hind : ∀ r ≤ K₀, M r ≤ ((2 : ℝ) ^ r)⁻¹ * M 0 + (5 / 4) * η * (1 - ((2 : ℝ) ^ r)⁻¹) := by
    intro r
    induction r with
    | zero =>
        intro _
        simp
    | succ r ih =>
        intro hr
        have h1 := hstep r (by omega)
        have h2 := ih (by omega)
        have hpow : ((2 : ℝ) ^ (r + 1))⁻¹ = (1 / 2) * ((2 : ℝ) ^ r)⁻¹ := by
          rw [pow_succ, mul_inv]
          ring
        rw [hpow]
        linarith
  have hfinal := hind K₀ le_rfl
  have hpow_nn : 0 ≤ ((2 : ℝ) ^ K₀)⁻¹ := by positivity
  have hM0_le : ((2 : ℝ) ^ K₀)⁻¹ * M 0 ≤ ((2 : ℝ) ^ K₀)⁻¹ * ρ :=
    mul_le_mul_of_nonneg_left hM0 hpow_nn
  have hdrop : (5 / 4) * η * (1 - ((2 : ℝ) ^ K₀)⁻¹) ≤ (5 / 4) * η := by
    nlinarith
  linarith

private lemma readout_perturbation_bounds (a' u₁ u₂ : ℝ) (ha' : 0 ≤ a')
    (hu₁ : |u₁| ≤ 1 / 4) (hu₂ : |u₂| ≤ 1 / 4) :
    a' * (1 + u₁ / (1 - u₁)) = a' / (1 - u₁) ∧
    (a' / 2) * |u₁ - u₂| ≤ |a' / (1 - u₁) - a' / (1 - u₂)| := by
  have h1_lo : 3 / 4 ≤ 1 - u₁ := by linarith [(abs_le.mp hu₁).2]
  have h1_hi : 1 - u₁ ≤ 5 / 4 := by linarith [(abs_le.mp hu₁).1]
  have h2_lo : 3 / 4 ≤ 1 - u₂ := by linarith [(abs_le.mp hu₂).2]
  have h2_hi : 1 - u₂ ≤ 5 / 4 := by linarith [(abs_le.mp hu₂).1]
  have h1_pos : 0 < 1 - u₁ := by linarith
  have h2_pos : 0 < 1 - u₂ := by linarith
  constructor
  · field_simp [h1_pos.ne']
    ring
  · have hdiff : a' / (1 - u₁) - a' / (1 - u₂) = a' * (u₁ - u₂) / ((1 - u₁) * (1 - u₂)) := by
      field_simp [h1_pos.ne', h2_pos.ne']
      ring
    rw [hdiff, abs_div, abs_mul, abs_of_nonneg ha', abs_of_pos (mul_pos h1_pos h2_pos)]
    have hprod_le : (1 - u₁) * (1 - u₂) ≤ 25 / 16 := by nlinarith
    have hprod_pos : 0 < (1 - u₁) * (1 - u₂) := mul_pos h1_pos h2_pos
    rw [le_div_iff₀ hprod_pos]
    have hnn : 0 ≤ a' * |u₁ - u₂| := mul_nonneg ha' (abs_nonneg _)
    nlinarith

private lemma amplitude_product_and_cusp_expansion (L k₀ : ℝ) (hL : 1 < L) (hk₀ : 0 < k₀) :
    massAmp L k₀ * cuspAmp L k₀ = 1 ∧
    Tendsto
      (fun ε : ℝ =>
        (8 * Real.pi / (1 - (k₀ / (2 * Real.log L)) * Real.sqrt ε) - 8 * Real.pi) /
          Real.sqrt ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * Real.pi * k₀ / Real.log L)) := by
  have hlog : 0 < Real.log L := Real.log_pos hL
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  constructor
  · unfold massAmp cuspAmp
    field_simp [hpi, hlog.ne', hk₀.ne']
  · let c : ℝ := k₀ / (2 * Real.log L)
    have hc_pos : 0 < c := by positivity
    have hsqrt_lim : Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hden_lim : Tendsto (fun ε : ℝ => 1 - c * Real.sqrt ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hsqrt_lim)
    have hratio : Tendsto (fun ε : ℝ => (8 * Real.pi * c) / (1 - c * Real.sqrt ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * Real.pi * k₀ / Real.log L)) := by
      have h1 := (tendsto_const_nhds (x := 8 * Real.pi * c)).div hden_lim one_ne_zero
      have hval : 8 * Real.pi * c / 1 = 4 * Real.pi * k₀ / Real.log L := by
        simp only [c]
        field_simp [hlog.ne']
        ring
      rwa [hval] at h1
    refine hratio.congr' ?_
    have hden_pos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < 1 - c * Real.sqrt ε :=
      hden_lim.eventually (Ioi_mem_nhds zero_lt_one)
    filter_upwards [self_mem_nhdsWithin, hden_pos] with ε hε h1c
    have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    change 8 * Real.pi * c / (1 - c * Real.sqrt ε) =
      (8 * Real.pi / (1 - c * Real.sqrt ε) - 8 * Real.pi) / Real.sqrt ε
    field_simp [h1c.ne', hsq_pos.ne']
    ring

private lemma exponent_cusp_and_ratio (b_c C_NK A_XY : ℝ) (Υ : ℝ → ℝ)
    (hΥ : Tendsto (fun ε : ℝ => (Υ (b_c + ε) - 2 / Real.pi) / Real.sqrt ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds C_NK)) :
    Tendsto (fun ε : ℝ => (1 / 4 - spinExponent (Υ (b_c + ε))) / Real.sqrt ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.pi / 8) * C_NK)) ∧
    (A_XY * C_NK = 1 → A_XY * ((Real.pi / 8) * C_NK) = Real.pi / 8) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · have hsqrt_lim : Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hΥ_lim : Tendsto (fun ε : ℝ => Υ (b_c + ε)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 / Real.pi)) := by
      have hmul : Tendsto (fun ε : ℝ => ((Υ (b_c + ε) - 2 / Real.pi) / Real.sqrt ε) * Real.sqrt ε)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (C_NK * 0)) := hΥ.mul hsqrt_lim
      rw [mul_zero] at hmul
      have hsub : Tendsto (fun ε : ℝ => Υ (b_c + ε) - 2 / Real.pi)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
        refine hmul.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        have hsq : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
        exact div_mul_cancel₀ _ hsq
      simpa using hsub.add (tendsto_const_nhds (x := 2 / Real.pi))
    have h4Υ : Tendsto (fun ε : ℝ => 4 * Υ (b_c + ε))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (8 / Real.pi)) := by
      have h := (tendsto_const_nhds (x := (4 : ℝ))).mul hΥ_lim
      convert h using 2
      ring
    have h8pi_ne : (8 / Real.pi : ℝ) ≠ 0 := by positivity
    have hdiv := hΥ.div h4Υ h8pi_ne
    have hval : C_NK / (8 / Real.pi) = (Real.pi / 8) * C_NK := by
      field_simp [hpi.ne']
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    have hΥ_pos : ∀ᶠ ε in nhdsWithin (0 : ℝ) (Set.Ioi 0), (0 : ℝ) < Υ (b_c + ε) :=
      hΥ_lim.eventually (Ioi_mem_nhds (by positivity))
    filter_upwards [self_mem_nhdsWithin, hΥ_pos] with ε hε hΥε
    have hsq : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    simp only [Pi.div_apply, spinExponent]
    field_simp [hpi.ne', hΥε.ne', hsq]
    ring
  · intro hAC
    calc
      A_XY * ((Real.pi / 8) * C_NK) = (Real.pi / 8) * (A_XY * C_NK) := by ring
      _ = Real.pi / 8 := by rw [hAC, mul_one]

/-- **Target 3 (Sections 1, 3, 6 Lemma 3.3, Theorem 3.4, Theorem 1.2, Theorem 1.4(3) — Unconditional):**
Assembles shrinking-window contraction, zero-`O(u²)` variance readout perturbation bounds,
exact cross-transition amplitude product `A_XY * C_NK = 1`, cusp expansion, and spin-exponent cusp. -/
public theorem target3_shrinking_window_and_cusp_amplitude :
    (∀ (M : ℕ → ℝ) (ρ η : ℝ) (K₀ : ℕ),
      0 ≤ ρ → 0 ≤ η → M 0 ≤ ρ → ((2 : ℝ) ^ K₀)⁻¹ * ρ ≤ η / 8 →
      (∀ r < K₀, M (r + 1) ≤ (1 / 2) * M r + (5 / 8) * η) →
      M K₀ ≤ (11 / 8) * η) ∧
    (∀ (a' u₁ u₂ : ℝ), 0 ≤ a' → |u₁| ≤ 1 / 4 → |u₂| ≤ 1 / 4 →
      a' * (1 + u₁ / (1 - u₁)) = a' / (1 - u₁) ∧
      (a' / 2) * |u₁ - u₂| ≤ |a' / (1 - u₁) - a' / (1 - u₂)|) ∧
    (∀ (L k₀ : ℝ), 1 < L → 0 < k₀ →
      massAmp L k₀ * cuspAmp L k₀ = 1 ∧
      Filter.Tendsto
        (fun ε : ℝ =>
          (8 * Real.pi / (1 - (k₀ / (2 * Real.log L)) * Real.sqrt ε) - 8 * Real.pi) /
            Real.sqrt ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (4 * Real.pi * k₀ / Real.log L))) ∧
    (∀ (b_c C_NK A_XY : ℝ) (Υ : ℝ → ℝ),
      Filter.Tendsto (fun ε : ℝ => (Υ (b_c + ε) - 2 / Real.pi) / Real.sqrt ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds C_NK) →
      Filter.Tendsto (fun ε : ℝ => (1 / 4 - spinExponent (Υ (b_c + ε))) / Real.sqrt ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.pi / 8) * C_NK)) ∧
      (A_XY * C_NK = 1 → A_XY * ((Real.pi / 8) * C_NK) = Real.pi / 8)) := by
  exact ⟨shrinking_window_contraction, readout_perturbation_bounds,
    amplitude_product_and_cusp_expansion, exponent_cusp_and_ratio⟩

end NelsonKosterlitzXY
