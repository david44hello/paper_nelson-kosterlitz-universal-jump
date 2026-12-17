-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NelsonKosterlitzXY.Core
import NelsonKosterlitzXY.ContourMGFBounds
import NelsonKosterlitzXY.JacobiThetaTorus
import NelsonKosterlitzXY.TorusRestoration
import NelsonKosterlitzXY.VillainMatrixAndLowTemp

/-!
# Target 10: Quantitative Reduction for Theorems 1.3, 1.4(1)--(4) Normalization, and 1.5(2)--(3)

End-to-end assembly of `target10_torus_jump_low_temp_and_villain_assembly` from
`TorusAndLowTempInput` via Targets 6--9.
-/

@[expose] public section

namespace NelsonKosterlitzXY

open scoped BigOperators Topology
open Filter

private lemma upsilon_pos_of_ge_crit (T : TorusAndLowTempInput) {b : ℝ} (hb : T.b_c ≤ b) :
    0 < T.Υ b := by
  have h2pi : 0 < 2 / Real.pi := by positivity
  rcases eq_or_lt_of_le hb with rfl | hlt
  · rw [T.hΥ_crit]; exact h2pi
  · exact lt_trans h2pi (T.hΥ_gt b hlt)

/-- **Target 10 (End-to-End Reduction for Theorems 1.3, 1.4(1)--(4) Normalization, and 1.5(2)--(3)):**
Assembles the Prokof'ev--Svistunov--Hasenbusch twisted-torus universal jump across all `b > 0, τ > 0`
(including certified square-torus critical jump and `τ → ∞` recovery), zero-log full-integer power laws
for `M_n(b)` and `C_b(r)`, and normalization ratio `κ_n(b) → 1` from `TorusAndLowTempInput`. -/
public theorem target10_torus_jump_low_temp_and_villain_assembly (T : TorusAndLowTempInput) :
    ((∀ (b τ : ℝ) (L₁ L₂ : ℕ → ℕ),
        0 < b → 0 < τ → (∀ n, 2 ≤ L₁ n ∧ 2 ≤ L₂ n) →
        Filter.Tendsto L₁ Filter.atTop Filter.atTop →
        Filter.Tendsto (fun n => (L₂ n : ℝ) / (L₁ n : ℝ)) Filter.atTop (nhds τ) →
        Filter.Tendsto (T.Υ_tw_seq b τ L₁ L₂) Filter.atTop
          (nhds (if b < T.b_c then 0 else twistedTorusDirect τ (T.Υ b))) ∧
        (T.b_c ≤ b → twistedTorusDirect τ (T.Υ b) = twistedTorusPoisson τ (T.Υ b))) ∧
      ((636508 : ℝ) / 1000000 < twistedTorusDirect 1 (T.Υ T.b_c) ∧
        twistedTorusDirect 1 (T.Υ T.b_c) < (636509 : ℝ) / 1000000) ∧
      (∀ b, T.b_c ≤ b →
        Filter.Tendsto (fun τ : ℝ => twistedTorusDirect τ (T.Υ b)) Filter.atTop (nhds (T.Υ b)))) ∧
    (∀ b, T.b_c < b →
      let ηb : ℝ := spinExponent (T.Υ b)
      ∃ A_mag B_corr : ℝ, 0 < A_mag ∧ 0 < B_corr ∧
        Filter.Tendsto (fun n : ℕ => T.M b n / (n : ℝ) ^ (-(ηb / 2))) Filter.atTop (nhds A_mag) ∧
        Filter.Tendsto (fun r : ℕ => T.C_corr b r / (r : ℝ) ^ (-ηb)) Filter.atTop (nhds B_corr) ∧
        Filter.Tendsto
          (fun n : ℕ =>
            (Real.exp (-T.c₀ / (2 * T.Υ b)) / A_mag) * T.M b n *
              Real.exp (T.G_diag n / (2 * T.Υ b)))
          Filter.atTop (nhds 1)) := by
  have hT6 := target6_bessel_contour_mgf_and_villain_mgf
  have hT7 := target7_jacobi_theta_poisson_and_square_torus_jump
  have hT8 := target8_two_stage_restoration_and_winding_limit.{0}
  have hT9 := target9_villain_critical_matrix_and_low_temp_asymptotics
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · -- Clause 1a & 1b: Twisted-torus universal jump across all b > 0, τ > 0
    intro b τ L₁ L₂ hb hτ hL hL₁ hratio
    refine ⟨?_, fun hge => hT7.2.1 τ (T.Υ b) hτ (upsilon_pos_of_ge_crit T hge)⟩
    have hexp_all := (hT6.2.2.2.1 b τ 1 L₁ L₂ hb hτ zero_lt_one hL hL₁ hratio).2.2
      (T.p_tor b τ L₁ L₂) (T.hp_nonneg b τ L₁ L₂)
      (T.hmgf_m2 b τ L₁ L₂ hb hτ hL) (T.hmgf_m1 b τ L₁ L₂ hb hτ hL)
    obtain ⟨C_exp, hC_exp, hC_bound⟩ := hexp_all
    let r_inf : ℤ × ℤ → ℝ := fun m =>
      if b < T.b_c then (if m = (0, 0) then 1 else 0)
      else Real.exp (-(τ * (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 / τ) / (2 * T.Υ b))
    have htight := hT8.2.2.1 (T.p_tor b τ L₁ L₂) (T.r_tor b τ L₁ L₂) r_inf 1 C_exp
      zero_lt_one hC_exp (T.hp_nonneg b τ L₁ L₂) (T.hp_sum_one b τ L₁ L₂ hb hτ hL)
      (T.hp_ratio b τ L₁ L₂) (T.hr_bounds b τ L₁ L₂)
      (T.hr_lim b τ L₁ L₂ hb hτ hL hL₁ hratio) hC_bound
    have hm2_lim :
        Tendsto (fun n => ∑' m : ℤ × ℤ, (m.2 : ℝ) ^ 2 * T.p_tor b τ L₁ L₂ n m) atTop
          (nhds ((∑' m : ℤ × ℤ, (m.2 : ℝ) ^ 2 * r_inf m) / ∑' m : ℤ × ℤ, r_inf m)) :=
      htight.2.2.2.2.2
    have hinv_ratio : Tendsto (fun n => (L₁ n : ℝ) / (L₂ n : ℝ)) atTop (nhds τ⁻¹) := by
      have h1 := hratio.inv₀ hτ.ne'
      refine h1.congr (fun n => ?_)
      rw [inv_div]
    have hprod := hinv_ratio.mul hm2_lim
    have hseq_eq : T.Υ_tw_seq b τ L₁ L₂ = fun n =>
        ((L₁ n : ℝ) / (L₂ n : ℝ)) * ∑' m : ℤ × ℤ, (m.2 : ℝ) ^ 2 * T.p_tor b τ L₁ L₂ n m :=
      funext (T.hΥ_tw_eq b τ L₁ L₂)
    rw [hseq_eq]
    have hlim_val :
        τ⁻¹ * ((∑' m : ℤ × ℤ, (m.2 : ℝ) ^ 2 * r_inf m) / ∑' m : ℤ × ℤ, r_inf m) =
          if b < T.b_c then 0 else twistedTorusDirect τ (T.Υ b) := by
      by_cases hlt : b < T.b_c
      · simp only [hlt, ↓reduceIte]
        have hzero : ∀ m : ℤ × ℤ, (m.2 : ℝ) ^ 2 * r_inf m = 0 := by
          intro m
          simp only [r_inf, hlt, ↓reduceIte]
          by_cases hm : m = (0, 0)
          · subst hm; simp
          · simp [hm]
        simp_rw [hzero, tsum_zero, zero_div, mul_zero]
      · simp only [hlt, ↓reduceIte]
        have hge : T.b_c ≤ b := le_of_not_gt hlt
        have hΥ_pos : 0 < T.Υ b := upsilon_pos_of_ge_crit T hge
        have hr_eq : ∀ m : ℤ × ℤ,
            r_inf m = Real.exp (-(τ * (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 / τ) / (2 * T.Υ b)) :=
          fun m => by simp only [r_inf, hlt, ↓reduceIte]
        simp_rw [hr_eq]
        rw [hT8.2.2.2 τ (T.Υ b) hτ hΥ_pos]
        field_simp [hτ.ne']
    rwa [hlim_val] at hprod
  · -- Clause 1c: Certified square-torus critical jump
    rw [T.hΥ_crit]
    exact ⟨hT7.2.2.2.2.1, hT7.2.2.2.2.2.1⟩
  · -- Clause 1d: Recovery lim_{τ → ∞} twistedTorusDirect τ (T.Υ b) = T.Υ b
    intro b hge
    exact hT7.2.2.1 (T.Υ b) (upsilon_pos_of_ge_crit T hge)
  · -- Clause 2: Full-integer zero-log power laws and normalization ratio κ_n → 1
    intro b hb
    have hΥ_pos : 0 < T.Υ b := upsilon_pos_of_ge_crit T hb.le
    obtain ⟨D_s, L_s, C_m, θ_m, hDs, hLs, hCm, hθ0, hθ1, hM_geom⟩ := T.hM_geom b hb
    obtain ⟨A_mag, hA_pos, hM_lim, hC_lim, hκ_lim⟩ :=
      hT9.2.2.1 (T.M b) (T.C_corr b) T.G_diag (T.Υ b) T.c₀ (T.c_shape b) C_m θ_m D_s L_s
        hΥ_pos (T.hc_shape_pos b hb) hCm hθ0 hθ1 hDs hLs (T.hM_pos b hb) hM_geom
        (T.hM_ratio b hb) (T.hC_shape b hb) T.hG_diag
    refine ⟨A_mag, T.c_shape b * A_mag ^ 2, hA_pos, mul_pos (T.hc_shape_pos b hb) (sq_pos_of_pos hA_pos),
      hM_lim, hC_lim, hκ_lim⟩

end NelsonKosterlitzXY
