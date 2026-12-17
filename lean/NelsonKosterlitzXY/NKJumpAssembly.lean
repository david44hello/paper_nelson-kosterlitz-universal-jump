-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NelsonKosterlitzXY.Core
import NelsonKosterlitzXY.DirichletDuality
import NelsonKosterlitzXY.GappedDecayAndC1
import NelsonKosterlitzXY.ShrinkingWindowCusp
import NelsonKosterlitzXY.VillainMatrixAndLowTemp
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Target 5 — Quantitative Reduction for Theorems 1.1, 1.2, 1.4(3), and 1.5(1)

Proves `target5_nk_jump_cusp_c1_reduction`: given `M : NKXYModelInput`, assembles
1. Theorem 1.1(1)--(2): vanishing below `b_c`, universal jump `Υ(b_c) = 2/π`, upper bound `Υ(b) ≤ b`,
   integrated strict-increase inequality `Υ(b₁)⁻¹ - Υ(b₂)⁻¹ ≥ b₁⁻¹ - b₂⁻¹`, upper semicontinuity
   and right-continuity on `(0, ∞)`, `C¹` regularity on `(b_c, ∞)` with `Υ'(b) ≥ Υ(b)² / b² > 0`,
   and large-`b` asymptotic `Υ(b) = b + O(1)`;
2. Theorem 1.1(3) & Theorem 1.2: cusp `(Υ(b_c + ε) - 2/π) / √ε → C_NK > 0` and `A_XY * C_NK = 1`;
3. Theorem 1.4(3): `C¹` strictly decreasing spin exponent `η(b) = (2π Υ(b))⁻¹`, cusp
   `(1/4 - η(b_c + ε)) / √ε → (π/8) C_NK`, and `A_XY * ((π/8) C_NK) = π/8`;
4. Theorem 1.5(1): Villain counterpart `Υ_Vil(b) = a_DG(4π² b) / (4π²)` with `Υ_Vil = 0` on
   `(0, b_c_Vil)`, `Υ_Vil(b_c_Vil) = 2/π`, `C¹` regularity with `Υ_Vil' ≥ Υ_Vil² / b² > 0`,
   exponentially small large-`b` deficit, and square-root cusp `2 √(3 P_DG) / log L > 0`.
-/

@[expose] public section

namespace NelsonKosterlitzXY

open scoped Topology
open Filter

/-- **Target 5 (End-to-End Reduction for Theorems 1.1, 1.2, 1.4(3), and 1.5(1)):**
Assembles the XY universal jump, strict increase, regularity, cusp, amplitude duality,
spin-exponent cusp, and Villain counterpart from `NKXYModelInput` via Targets 1, 3, 4, and 9. -/
theorem target5_nk_jump_cusp_c1_reduction (M : NKXYModelInput) :
    let Υ : ℝ → ℝ := fun b => M.a b / (4 * Real.pi ^ 2)
    let k₀ : ℝ := Real.sqrt (3 * M.P)
    let C_NK : ℝ := cuspAmp M.L k₀
    let A_XY : ℝ := massAmp M.L k₀
    let η : ℝ → ℝ := fun b => spinExponent (Υ b)
    let Υ_Vil : ℝ → ℝ := fun b => M.a_DG (4 * Real.pi ^ 2 * b) / (4 * Real.pi ^ 2)
    ((∀ b, 0 < b → b < M.b_c → Υ b = 0) ∧
      Υ M.b_c = 2 / Real.pi ∧
      (∀ b, 0 < b → Υ b ≤ b) ∧
      (∀ b₁ b₂, M.b_c ≤ b₁ → b₁ < b₂ → (Υ b₁)⁻¹ - (Υ b₂)⁻¹ ≥ b₁⁻¹ - b₂⁻¹) ∧
      UpperSemicontinuousOn Υ (Set.Ioi 0) ∧
      (∀ b, 0 < b → ContinuousWithinAt Υ (Set.Ici b) b) ∧
      (∃ Υ' : ℝ → ℝ, ContinuousOn Υ' (Set.Ioi M.b_c) ∧
        ∀ b, M.b_c < b → HasDerivAt Υ (Υ' b) b ∧ Υ' b ≥ (Υ b) ^ 2 / b ^ 2 ∧ 0 < Υ' b) ∧
      (∃ C_big : ℝ, 0 ≤ C_big ∧ ∀ b ≥ M.b₀, |Υ b - b| ≤ C_big)) ∧
    (0 < C_NK ∧ A_XY * C_NK = 1 ∧
      Filter.Tendsto (fun ε : ℝ => (Υ (M.b_c + ε) - 2 / Real.pi) / Real.sqrt ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds C_NK)) ∧
    (StrictMonoOn (fun b => -η b) (Set.Ioi M.b_c) ∧
      (∃ η' : ℝ → ℝ, ContinuousOn η' (Set.Ioi M.b_c) ∧
        ∀ b, M.b_c < b → HasDerivAt η (η' b) b) ∧
      Filter.Tendsto (fun ε : ℝ => (1 / 4 - η (M.b_c + ε)) / Real.sqrt ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((Real.pi / 8) * C_NK)) ∧
      A_XY * ((Real.pi / 8) * C_NK) = Real.pi / 8) ∧
    ((∀ b, 0 < b → b < M.b_c_Vil → Υ_Vil b = 0) ∧
      Υ_Vil M.b_c_Vil = 2 / Real.pi ∧
      (∃ Υ_Vil' : ℝ → ℝ, ContinuousOn Υ_Vil' (Set.Ioi M.b_c_Vil) ∧
        ∀ b, M.b_c_Vil < b →
          HasDerivAt Υ_Vil (Υ_Vil' b) b ∧ Υ_Vil' b ≥ (Υ_Vil b) ^ 2 / b ^ 2 ∧ 0 < Υ_Vil' b) ∧
      (∃ C_v c_v b_v : ℝ, 0 ≤ C_v ∧ 0 < c_v ∧ M.b_c_Vil < b_v ∧
        ∀ b ≥ b_v, |Υ_Vil b - b| ≤ C_v * Real.exp (-c_v * b)) ∧
      (0 < 2 * Real.sqrt (3 * M.P_DG) / Real.log M.L ∧
        Filter.Tendsto (fun ε : ℝ => (Υ_Vil (M.b_c_Vil + ε) - 2 / Real.pi) / Real.sqrt ε)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.sqrt (3 * M.P_DG) / Real.log M.L)))) := by
  intro Υ k₀ C_NK A_XY η Υ_Vil
  have h4pi : 0 < 4 * Real.pi ^ 2 := by positivity
  have hlogL : 0 < Real.log M.L := Real.log_pos M.hL
  have hk₀_pos : 0 < k₀ := Real.sqrt_pos.mpr (by linarith [M.hP])
  -- Basic properties of M.a and Υ
  have ha_nonneg : ∀ b, 0 < b → 0 ≤ M.a b := fun b hb =>
    ge_of_tendsto (M.ha_lim b hb) (Filter.Eventually.of_forall fun N => M.ha_N_nonneg N b hb)
  have ha_pos_ge : ∀ b, M.b_c ≤ b → 0 < M.a b := by
    intro b hb
    have hmono := M.ha_mono M.hb_c (lt_of_lt_of_le M.hb_c hb) hb
    rw [M.ha_crit] at hmono
    have h8pi : 0 < 8 * Real.pi := by positivity
    linarith
  have hΥ_pos_ge : ∀ b, M.b_c ≤ b → 0 < Υ b := fun b hb =>
    div_pos (ha_pos_ge b hb) h4pi
  have hΥ_zero : ∀ b, 0 < b → b < M.b_c → Υ b = 0 := by
    intro b hb hlt
    simp only [Υ, M.ha_zero b hb hlt, zero_div]
  have hΥ_crit : Υ M.b_c = 2 / Real.pi := by
    simp only [Υ, M.ha_crit]
    field_simp [ne_of_gt Real.pi_pos]
    ring
  have hΥ_upper : ∀ b, 0 < b → Υ b ≤ b := by
    intro b hb
    have ha_le : M.a b ≤ 4 * Real.pi ^ 2 * b := by
      refine le_of_tendsto (M.ha_lim b hb) ?_
      filter_upwards [eventually_ge_atTop 2] with N hN
      have h1 := M.ha_upper N hN b hb
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
      have hinv : 0 ≤ 1 / (N : ℝ) := by positivity
      have h4pib : 0 ≤ 4 * Real.pi ^ 2 * b := by positivity
      nlinarith
    simp only [Υ]
    exact (div_le_iff₀ h4pi).mpr (by linarith)
  -- Integrated strict-increase inequality via Target 1 Clause 3
  have hΥ_inv : ∀ b₁ b₂, M.b_c ≤ b₁ → b₁ < b₂ → (Υ b₁)⁻¹ - (Υ b₂)⁻¹ ≥ b₁⁻¹ - b₂⁻¹ :=
    target1_dirichlet_duality_and_basic_upsilon.2.2.1 M.b_c M.a_N M.a M.hb_c ha_pos_ge
      (M.ha_cont M.b_c le_rfl)
      (fun b hb => M.ha_lim b (lt_trans M.hb_c hb))
      M.ha_deriv
  -- Upper semicontinuity and right-continuity via Target 1 Clause 4
  have h_usc_rc_a :=
    target1_dirichlet_duality_and_basic_upsilon.2.2.2.1 (fun m => M.a_N (m + 2)) M.a
      ha_nonneg M.ha_mono
      (fun m b hb => M.ha_N_nonneg (m + 2) b hb)
      (fun m => M.ha_N_cont (m + 2) (Nat.le_add_left 2 m))
      M.ha_cut
  have hΥ_usc : UpperSemicontinuousOn Υ (Set.Ioi 0) := by
    intro b hb y hy
    have hy' : M.a b < y * (4 * Real.pi ^ 2) := (div_lt_iff₀ h4pi).mp hy
    filter_upwards [h_usc_rc_a.1 b hb (y * (4 * Real.pi ^ 2)) hy'] with x hx
    exact (div_lt_iff₀ h4pi).mpr hx
  have hΥ_rc : ∀ b, 0 < b → ContinuousWithinAt Υ (Set.Ici b) b := fun b hb =>
    (h_usc_rc_a.2 b hb).div_const (4 * Real.pi ^ 2)
  -- C¹ regularity on (b_c, ∞) via Target 4 Clauses 3 & 4
  have hΥ_c1_local : ∀ b, M.b_c < b →
      ∃ ψ : ℝ → ℝ, ∃ b₁ b₂ : ℝ, b₁ < b ∧ b < b₂ ∧
        ContinuousOn ψ (Set.Icc b₁ b₂) ∧
        ∀ x, b₁ ≤ x → x ≤ b₂ → HasDerivAt M.a (ψ x) x := by
    intro b hb
    let b₁ : ℝ := (M.b_c + b) / 2
    let b₂ : ℝ := b + 1
    let δ_nbhd : ℝ := (b₁ - M.b_c) / 2
    have hb₁_gt : M.b_c < b₁ := by simp only [b₁]; linarith
    have hb₁_lt : b₁ < b := by simp only [b₁]; linarith
    have hb₁₂ : b₁ < b₂ := by simp only [b₁, b₂]; linarith
    have hδ_pos : 0 < δ_nbhd := by simp only [δ_nbhd]; linarith
    obtain ⟨L_g, s₀, c_R₀, C₂, C_star, c_star, hLg, hs₀, hcR, hC₂, hCs, hcs, happrox⟩ :=
      M.ha_c1_approx b₁ b₂ hb₁_gt hb₁₂
    have ha_cont_Ioo : ContinuousOn M.a (Set.Ioo (b₁ - δ_nbhd) (b₂ + δ_nbhd)) := by
      refine M.ha_cont.mono fun x hx => ?_
      simp only [Set.mem_Ioo, Set.mem_Ici, δ_nbhd] at hx ⊢
      linarith
    obtain ⟨ψ, hψ_cont, hψ_deriv⟩ :=
      target4_gapped_decay_and_c1_regularity.2.2.1 b₁ b₂ δ_nbhd L_g s₀ c_R₀ C₂ C_star c_star M.a
        hb₁₂ hδ_pos hLg hs₀ hcR hC₂ hCs hcs ha_cont_Ioo happrox
    exact ⟨ψ, b₁, b₂, hb₁_lt, by simp only [b₂]; linarith, hψ_cont, hψ_deriv⟩
  have hΥ_c1 : ∃ Υ' : ℝ → ℝ, ContinuousOn Υ' (Set.Ioi M.b_c) ∧
      ∀ b, M.b_c < b → HasDerivAt Υ (Υ' b) b ∧ Υ' b ≥ (Υ b) ^ 2 / b ^ 2 ∧ 0 < Υ' b := by
    refine ⟨deriv Υ, ?_, ?_⟩
    · intro b hb
      obtain ⟨ψ, b₁, b₂, hb₁, hb₂, hψ_cont, hψ_deriv⟩ := hΥ_c1_local b hb
      refine ContinuousAt.continuousWithinAt ?_
      have hψ_at : ContinuousAt (fun x => ψ x / (4 * Real.pi ^ 2)) b :=
        (hψ_cont.continuousAt (Icc_mem_nhds hb₁ hb₂)).div_const (4 * Real.pi ^ 2)
      refine hψ_at.congr ?_
      filter_upwards [Icc_mem_nhds hb₁ hb₂] with x hx
      have hd : HasDerivAt Υ (ψ x / (4 * Real.pi ^ 2)) x :=
        (hψ_deriv x hx.1 hx.2).div_const (4 * Real.pi ^ 2)
      exact hd.deriv.symm
    · intro b hb
      obtain ⟨ψ, b₁, b₂, hb₁, hb₂, _hψ_cont, hψ_deriv⟩ := hΥ_c1_local b hb
      have hd : HasDerivAt Υ (ψ b / (4 * Real.pi ^ 2)) b :=
        (hψ_deriv b (le_of_lt hb₁) (le_of_lt hb₂)).div_const (4 * Real.pi ^ 2)
      rw [← hd.deriv] at hd
      have hdiff := target4_gapped_decay_and_c1_regularity.2.2.2 M.b_c b (deriv Υ b) Υ
        M.hb_c hb (hΥ_pos_ge b (le_of_lt hb)) hd
        (fun b₁ b₂ hb₁' h12 => ⟨hΥ_pos_ge b₁ (le_of_lt hb₁'),
          hΥ_pos_ge b₂ (le_of_lt (lt_trans hb₁' h12)), hΥ_inv b₁ b₂ (le_of_lt hb₁') h12⟩)
      exact ⟨hd, hdiff.1, lt_of_lt_of_le hdiff.2 hdiff.1⟩
  -- Large-b asymptotic Υ(b) = b + O(1) via one-point stiffness comparison
  have hΥ_large : ∃ C_big : ℝ, 0 ≤ C_big ∧ ∀ b ≥ M.b₀, |Υ b - b| ≤ C_big := by
    obtain ⟨C_asymp, hC_nonneg, hKasymp⟩ := M.hK_XY_asymp
    refine ⟨C_asymp, hC_nonneg, fun b hb => ?_⟩
    obtain ⟨Mseq, Gseq, c_b, C_fld, hcb, hCfld, hMpos, hGtop, h1, h2⟩ := M.h_one_point_cmp b hb
    have hKeq : M.K_XY b = Υ b :=
      target9_villain_critical_matrix_and_low_temp_asymptotics.2.2.2 Mseq Gseq c_b C_fld (M.K_XY b) (Υ b)
        hcb hCfld (M.hK_XY_pos b hb) (hΥ_pos_ge b (le_of_lt (lt_of_lt_of_le M.hb₀ hb)))
        hMpos hGtop h1 h2
    rw [← hKeq]
    exact hKasymp b hb
  -- Part 2: C_NK > 0, A_XY * C_NK = 1, and square-root cusp of Υ via Target 3
  have hCNK_pos : 0 < C_NK := div_pos hk₀_pos (mul_pos Real.pi_pos hlogL)
  have hT3_amp := target3_shrinking_window_and_cusp_amplitude.2.2.1 M.L k₀ M.hL hk₀_pos
  have hprod_one : A_XY * C_NK = 1 := hT3_amp.1
  have hΥ_cusp : Tendsto (fun ε : ℝ => (Υ (M.b_c + ε) - 2 / Real.pi) / Real.sqrt ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds C_NK) := by
    have hsum := M.ha_cusp_readout.add hT3_amp.2
    rw [zero_add] at hsum
    have hscaled := hsum.div_const (4 * Real.pi ^ 2)
    have hlim_eq : 4 * Real.pi * k₀ / Real.log M.L / (4 * Real.pi ^ 2) = C_NK := by
      simp only [C_NK, cuspAmp]
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hlogL]
    rw [hlim_eq] at hscaled
    refine hscaled.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hsq_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
    simp only [Υ, k₀]
    field_simp [ne_of_gt Real.pi_pos, ne_of_gt hsq_pos]
    ring
  -- Part 3: Spin exponent η(b) = (2π Υ(b))⁻¹
  have hη_strictMono : StrictMonoOn (fun b => -η b) (Set.Ioi M.b_c) := by
    intro b₁ hb₁ b₂ hb₂ h12
    have hinv := hΥ_inv b₁ b₂ (le_of_lt hb₁) h12
    have hb₁_pos : 0 < b₁ := lt_trans M.hb_c hb₁
    have hb₂_pos : 0 < b₂ := lt_trans hb₁_pos h12
    have hbinv_pos : 0 < b₁⁻¹ - b₂⁻¹ := sub_pos.mpr (inv_strictAnti₀ hb₁_pos h12)
    have hΥinv_lt : (Υ b₂)⁻¹ < (Υ b₁)⁻¹ := by linarith
    have h2pi_pos : 0 < 2⁻¹ * Real.pi⁻¹ := by positivity
    simp only [η, spinExponent, mul_inv]
    nlinarith
  have hη_c1 : ∃ η' : ℝ → ℝ, ContinuousOn η' (Set.Ioi M.b_c) ∧
      ∀ b, M.b_c < b → HasDerivAt η (η' b) b := by
    obtain ⟨Υ', hΥ'_cont, hΥ'_deriv⟩ := hΥ_c1
    refine ⟨fun b => -(2 * Real.pi * Υ' b) / (2 * Real.pi * Υ b) ^ 2, ?_, ?_⟩
    · have hΥ_cont_Ioi : ContinuousOn Υ (Set.Ioi M.b_c) :=
        fun b hb => (hΥ'_deriv b hb).1.continuousAt.continuousWithinAt
      have hnum : ContinuousOn (fun b => -(2 * Real.pi * Υ' b)) (Set.Ioi M.b_c) :=
        (hΥ'_cont.const_mul (2 * Real.pi)).neg
      have hden : ContinuousOn (fun b => (2 * Real.pi * Υ b) ^ 2) (Set.Ioi M.b_c) :=
        (hΥ_cont_Ioi.const_mul (2 * Real.pi)).pow 2
      refine hnum.div hden fun b hb => ?_
      have hΥp := hΥ_pos_ge b (le_of_lt hb)
      exact ne_of_gt (by positivity)
    · intro b hb
      have hΥp := hΥ_pos_ge b (le_of_lt hb)
      have hmul : HasDerivAt (fun x => 2 * Real.pi * Υ x) (2 * Real.pi * Υ' b) b :=
        (hΥ'_deriv b hb).1.const_mul (2 * Real.pi)
      exact hmul.inv (ne_of_gt (by positivity))
  have hT3_eta := target3_shrinking_window_and_cusp_amplitude.2.2.2 M.b_c C_NK A_XY Υ hΥ_cusp
  -- Part 4: Villain counterpart Υ_Vil(b) = a_DG(4π² b) / (4π²)
  have hΥVil_zero : ∀ b, 0 < b → b < M.b_c_Vil → Υ_Vil b = 0 := by
    intro b hb hlt
    simp only [Υ_Vil, M.ha_DG_zero (4 * Real.pi ^ 2 * b) (by positivity)
      (mul_lt_mul_of_pos_left hlt h4pi), zero_div]
  have hΥVil_crit : Υ_Vil M.b_c_Vil = 2 / Real.pi := by
    simp only [Υ_Vil, M.ha_DG_crit]
    field_simp [ne_of_gt Real.pi_pos]
    ring
  have hΥVil_inv : ∀ b₁ b₂, M.b_c_Vil ≤ b₁ → b₁ < b₂ →
      (Υ_Vil b₁)⁻¹ - (Υ_Vil b₂)⁻¹ ≥ b₁⁻¹ - b₂⁻¹ :=
    target1_dirichlet_duality_and_basic_upsilon.2.2.2.2 M.b_c_Vil M.a_DG M.hb_c_Vil M.ha_DG_strict_inv
  have hΥVil_pos : ∀ b, M.b_c_Vil < b → 0 < Υ_Vil b := by
    intro b hb
    have h1 := (M.ha_DG_strict_inv (4 * Real.pi ^ 2 * M.b_c_Vil) (4 * Real.pi ^ 2 * b) le_rfl
      (mul_lt_mul_of_pos_left hb h4pi)).2.1
    exact div_pos h1 h4pi
  have hΥVil_c1 : ∃ Υ_Vil' : ℝ → ℝ, ContinuousOn Υ_Vil' (Set.Ioi M.b_c_Vil) ∧
      ∀ b, M.b_c_Vil < b →
        HasDerivAt Υ_Vil (Υ_Vil' b) b ∧ Υ_Vil' b ≥ (Υ_Vil b) ^ 2 / b ^ 2 ∧ 0 < Υ_Vil' b := by
    obtain ⟨a_DG', haDG'_cont, haDG'_deriv⟩ := M.ha_DG_c1
    refine ⟨fun b => a_DG' (4 * Real.pi ^ 2 * b), ?_, ?_⟩
    · refine haDG'_cont.comp (continuousOn_const.mul continuousOn_id) ?_
      intro b hb
      exact Set.mem_Ioi.mpr (mul_lt_mul_of_pos_left hb h4pi)
    · intro b hb
      have hmul_d : HasDerivAt (fun x : ℝ => 4 * Real.pi ^ 2 * x) (4 * Real.pi ^ 2) b := by
        simpa [mul_one] using (hasDerivAt_id b).const_mul (4 * Real.pi ^ 2)
      have hcomp : HasDerivAt (fun x : ℝ => M.a_DG (4 * Real.pi ^ 2 * x))
          (a_DG' (4 * Real.pi ^ 2 * b) * (4 * Real.pi ^ 2)) b :=
        (haDG'_deriv (4 * Real.pi ^ 2 * b) (mul_lt_mul_of_pos_left hb h4pi)).comp b hmul_d
      have hdiv : HasDerivAt Υ_Vil (a_DG' (4 * Real.pi ^ 2 * b)) b := by
        have h1 := hcomp.div_const (4 * Real.pi ^ 2)
        convert h1 using 1
        field_simp [ne_of_gt h4pi]
      have hdiff := target4_gapped_decay_and_c1_regularity.2.2.2 M.b_c_Vil b
        (a_DG' (4 * Real.pi ^ 2 * b)) Υ_Vil M.hb_c_Vil hb (hΥVil_pos b hb) hdiv
        (fun b₁ b₂ hb₁' h12 => ⟨hΥVil_pos b₁ hb₁', hΥVil_pos b₂ (lt_trans hb₁' h12),
          hΥVil_inv b₁ b₂ (le_of_lt hb₁') h12⟩)
      exact ⟨hdiv, hdiff.1, lt_of_lt_of_le hdiff.2 hdiff.1⟩
  have hΥVil_large : ∃ C_v c_v b_v : ℝ, 0 ≤ C_v ∧ 0 < c_v ∧ M.b_c_Vil < b_v ∧
      ∀ b ≥ b_v, |Υ_Vil b - b| ≤ C_v * Real.exp (-c_v * b) := by
    obtain ⟨C_v, c_v, κ₀, hCv, hcv, hκ₀, hlarge⟩ := M.ha_DG_large
    refine ⟨C_v / (4 * Real.pi ^ 2), 4 * Real.pi ^ 2 * c_v, κ₀ / (4 * Real.pi ^ 2),
      by positivity, by positivity, (lt_div_iff₀' h4pi).mpr hκ₀, ?_⟩
    intro b hb
    have hκ : 4 * Real.pi ^ 2 * b ≥ κ₀ := (div_le_iff₀' h4pi).mp hb
    have h1 := hlarge (4 * Real.pi ^ 2 * b) hκ
    have hdiff_eq : |Υ_Vil b - b| = |M.a_DG (4 * Real.pi ^ 2 * b) - 4 * Real.pi ^ 2 * b| / (4 * Real.pi ^ 2) := by
      calc
        |Υ_Vil b - b| = |(M.a_DG (4 * Real.pi ^ 2 * b) - 4 * Real.pi ^ 2 * b) / (4 * Real.pi ^ 2)| := by
          simp only [Υ_Vil]
          congr 1
          field_simp [ne_of_gt h4pi]
        _ = |M.a_DG (4 * Real.pi ^ 2 * b) - 4 * Real.pi ^ 2 * b| / (4 * Real.pi ^ 2) := by
          rw [abs_div, abs_of_pos h4pi]
    rw [hdiff_eq]
    calc
      |M.a_DG (4 * Real.pi ^ 2 * b) - 4 * Real.pi ^ 2 * b| / (4 * Real.pi ^ 2)
        ≤ (C_v * Real.exp (-c_v * (4 * Real.pi ^ 2 * b))) / (4 * Real.pi ^ 2) :=
          div_le_div_of_nonneg_right h1 (le_of_lt h4pi)
      _ = C_v / (4 * Real.pi ^ 2) * Real.exp (-(4 * Real.pi ^ 2 * c_v) * b) := by
          rw [mul_div_right_comm]
          congr 2
          ring
  have hΥVil_cusp_pos : 0 < 2 * Real.sqrt (3 * M.P_DG) / Real.log M.L := by
    have hsq : 0 < Real.sqrt (3 * M.P_DG) := Real.sqrt_pos.mpr (by linarith [M.hP_DG])
    positivity
  have hΥVil_cusp : Tendsto (fun ε : ℝ => (Υ_Vil (M.b_c_Vil + ε) - 2 / Real.pi) / Real.sqrt ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.sqrt (3 * M.P_DG) / Real.log M.L)) := by
    have hmul_tend : Tendsto (fun ε : ℝ => 4 * Real.pi ^ 2 * ε)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hid : Tendsto (fun ε : ℝ => ε) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        simpa [mul_zero] using hid.const_mul (4 * Real.pi ^ 2)
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact Set.mem_Ioi.mpr (mul_pos h4pi hε)
    have hcomp := (M.ha_DG_cusp.comp hmul_tend).const_mul (1 / (2 * Real.pi))
    have hrhs : 1 / (2 * Real.pi) * (4 * Real.pi * Real.sqrt (3 * M.P_DG) / Real.log M.L) =
        2 * Real.sqrt (3 * M.P_DG) / Real.log M.L := by
      field_simp [ne_of_gt Real.pi_pos, ne_of_gt hlogL]
      ring
    rw [hrhs] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε_pos : 0 < ε := hε
    have hsq : Real.sqrt (4 * Real.pi ^ 2 * ε) = 2 * Real.pi * Real.sqrt ε := by
      rw [Real.sqrt_mul (le_of_lt h4pi), show 4 * Real.pi ^ 2 = (2 * Real.pi) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have harg : 4 * Real.pi ^ 2 * M.b_c_Vil + 4 * Real.pi ^ 2 * ε =
        4 * Real.pi ^ 2 * (M.b_c_Vil + ε) := by ring
    simp only [Function.comp_apply, Υ_Vil, harg, hsq]
    field_simp [ne_of_gt Real.pi_pos, ne_of_gt (Real.sqrt_pos.mpr hε_pos)]
    ring
  exact ⟨⟨hΥ_zero, hΥ_crit, hΥ_upper, hΥ_inv, hΥ_usc, hΥ_rc, hΥ_c1, hΥ_large⟩,
    ⟨hCNK_pos, hprod_one, hΥ_cusp⟩,
    ⟨hη_strictMono, hη_c1, hT3_eta.1, hT3_eta.2 hprod_one⟩,
    ⟨hΥVil_zero, hΥVil_crit, hΥVil_c1, hΥVil_large, hΥVil_cusp_pos, hΥVil_cusp⟩⟩

end NelsonKosterlitzXY
