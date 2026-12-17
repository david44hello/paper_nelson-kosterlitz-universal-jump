-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NelsonKosterlitzXY.Core
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Target 8: Two-Stage Confined Restoration and Tightness-Ratio Winding Limit

Unconditional proof of `target8_two_stage_restoration_and_winding_limit` covering
Section 5 Proposition 5.3 Stage 2 and Proof of Theorem 1.3.
-/

@[expose] public section

namespace NelsonKosterlitzXY

open scoped BigOperators Topology
open Filter

/-! ### Part 1: Exact Algebraic Patch-Loss and Confined Restoration Identities -/

private lemma patch_loss_restoration_clause
    {ι : Type*} (S : Finset ι) (Z_cut_s Z_cut_0 K_s K_0 : ι → ℝ) (d₀ : ℝ)
    (hd₀ : 0 < d₀) (hZ0_ne : (∑ u ∈ S, Z_cut_0 u) ≠ 0)
    (hbounds : ∀ u ∈ S, 0 ≤ Z_cut_s u ∧ 0 ≤ Z_cut_0 u ∧ K_s u ≤ d₀ ∧ K_0 u ≤ d₀) :
    let Z0 : ℝ := ∑ u ∈ S, Z_cut_0 u
    let F_cut : ℝ := (∑ u ∈ S, Z_cut_s u) / Z0
    let E_K0 : ℝ := (∑ u ∈ S, Z_cut_0 u * (K_0 u / d₀)) / Z0
    let L_s : ℝ := ∑ u ∈ S, (Z_cut_s u / Z0) * (1 - K_s u / d₀)
    let L_0 : ℝ := ∑ u ∈ S, (Z_cut_0 u / Z0) * (1 - K_0 u / d₀)
    0 ≤ L_s ∧ 0 ≤ L_0 ∧
    (∑ u ∈ S, Z_cut_s u * K_s u) / (d₀ * Z0) = F_cut - L_s ∧
    E_K0 = 1 - L_0 ∧
    (E_K0 ≠ 0 →
      ((∑ u ∈ S, Z_cut_s u * K_s u) / (∑ u ∈ S, Z_cut_0 u * K_0 u)) =
        (F_cut - L_s) / (1 - L_0)) := by
  intro Z0 F_cut E_K0 L_s L_0
  have hZ0_nonneg : 0 ≤ Z0 := Finset.sum_nonneg (fun u hu => (hbounds u hu).2.1)
  have hZ0_pos : 0 < Z0 := lt_of_le_of_ne hZ0_nonneg (Ne.symm hZ0_ne)
  have hLs_nonneg : 0 ≤ L_s := by
    refine Finset.sum_nonneg (fun u hu => ?_)
    have hb := hbounds u hu
    have h1 : 0 ≤ Z_cut_s u / Z0 := div_nonneg hb.1 hZ0_pos.le
    have h2 : 0 ≤ 1 - K_s u / d₀ := sub_nonneg.mpr ((div_le_one hd₀).mpr hb.2.2.1)
    exact mul_nonneg h1 h2
  have hL0_nonneg : 0 ≤ L_0 := by
    refine Finset.sum_nonneg (fun u hu => ?_)
    have hb := hbounds u hu
    have h1 : 0 ≤ Z_cut_0 u / Z0 := div_nonneg hb.2.1 hZ0_pos.le
    have h2 : 0 ≤ 1 - K_0 u / d₀ := sub_nonneg.mpr ((div_le_one hd₀).mpr hb.2.2.2)
    exact mul_nonneg h1 h2
  have hFL : (∑ u ∈ S, Z_cut_s u * K_s u) / (d₀ * Z0) = F_cut - L_s := by
    simp only [F_cut, L_s]
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    field_simp [hd₀.ne', hZ0_pos.ne']
    ring
  have hE0 : E_K0 = 1 - L_0 := by
    simp only [E_K0, L_0]
    have h1 : 1 - ∑ u ∈ S, (Z_cut_0 u / Z0) * (1 - K_0 u / d₀) =
        (∑ u ∈ S, Z_cut_0 u / Z0) - ∑ u ∈ S, (Z_cut_0 u / Z0) * (1 - K_0 u / d₀) := by
      rw [← Finset.sum_div, div_self hZ0_pos.ne']
    rw [h1, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    field_simp [hd₀.ne', hZ0_pos.ne']
    ring
  refine ⟨hLs_nonneg, hL0_nonneg, hFL, hE0, fun _hE_ne => ?_⟩
  rw [← hFL, ← hE0]
  have hE0_rewrite : E_K0 = (∑ u ∈ S, Z_cut_0 u * K_0 u) / (d₀ * Z0) := by
    simp only [E_K0]
    rw [Finset.sum_div, Finset.sum_div]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    field_simp [hd₀.ne', hZ0_pos.ne']
  rw [hE0_rewrite, div_div_div_cancel_right₀ (mul_pos hd₀ hZ0_pos).ne']

/-! ### Part 2: Iterated-Limsup Confined Restoration Transfer -/

private lemma iterated_limsup_transfer_clause
    (F_G1 L_s L_0 : ℕ → ℕ → ℝ) (E : ℝ)
    (h : ∀ ε > 0, ∃ D : ℕ, ∀ d ≥ D, ∃ L₀ : ℕ, ∀ n ≥ L₀,
      |F_G1 d n - E| ≤ ε ∧ 0 ≤ L_s d n ∧ L_s d n ≤ ε ∧ 0 ≤ L_0 d n ∧ L_0 d n ≤ ε) :
    ∀ ε > 0, ∃ D : ℕ, ∀ d ≥ D, ∃ L₀ : ℕ, ∀ n ≥ L₀,
      |(F_G1 d n - L_s d n) / (1 - L_0 d n) - E| ≤ ε := by
  intro ε hε
  have hden_pos : 0 < 2 * (2 + |E|) := by positivity
  let η : ℝ := min (1 / 2) (ε / (2 * (2 + |E|)))
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos hε hden_pos)
  obtain ⟨D, hD⟩ := h η hη_pos
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨L₀, hL₀⟩ := hD d hd
  refine ⟨L₀, fun n hn => ?_⟩
  obtain ⟨hF, hLs0, hLs_le, hL00, hL0_le⟩ := hL₀ n hn
  have hη_half : η ≤ 1 / 2 := min_le_left _ _
  have hη_eps : η ≤ ε / (2 * (2 + |E|)) := min_le_right _ _
  have h1mL0 : (1 / 2 : ℝ) ≤ 1 - L_0 d n := by linarith
  have h1mL0_pos : 0 < 1 - L_0 d n := by linarith
  have hdiff : (F_G1 d n - L_s d n) / (1 - L_0 d n) - E =
      ((F_G1 d n - E) - L_s d n + E * L_0 d n) / (1 - L_0 d n) := by
    field_simp [h1mL0_pos.ne']
    ring
  rw [hdiff, abs_div, abs_of_pos h1mL0_pos]
  have hnum : |(F_G1 d n - E) - L_s d n + E * L_0 d n| ≤ (2 + |E|) * η := by
    calc
      |(F_G1 d n - E) - L_s d n + E * L_0 d n|
          ≤ |(F_G1 d n - E) - L_s d n| + |E * L_0 d n| := abs_add_le _ _
      _ ≤ (|F_G1 d n - E| + |L_s d n|) + |E| * |L_0 d n| := by
            rw [abs_mul]; linarith [abs_sub (F_G1 d n - E) (L_s d n)]
      _ = |F_G1 d n - E| + L_s d n + |E| * L_0 d n := by
            rw [abs_of_nonneg hLs0, abs_of_nonneg hL00]
      _ ≤ η + η + |E| * η := by
            have hE : |E| * L_0 d n ≤ |E| * η :=
              mul_le_mul_of_nonneg_left hL0_le (abs_nonneg E)
            linarith
      _ = (2 + |E|) * η := by ring
  rw [div_le_iff₀ h1mL0_pos]
  have hmul : (2 + |E|) * η ≤ (1 / 2 : ℝ) * ε := by
    have h1 := mul_le_mul_of_nonneg_left hη_eps (show 0 ≤ 2 + |E| by positivity)
    have h2 : (2 + |E|) * (ε / (2 * (2 + |E|))) = (1 / 2 : ℝ) * ε := by
      field_simp [(show (2 + |E|) ≠ 0 by positivity)]
    linarith
  nlinarith

/-! ### Part 3: Tightness + Pointwise Ratio Convergence to Unique Winding Law and Second Moment -/

private def zBox (M : ℕ) : Finset (ℤ × ℤ) :=
  (Finset.Icc (-(M : ℤ)) (M : ℤ)) ×ˢ (Finset.Icc (-(M : ℤ)) (M : ℤ))

private lemma mem_zBox_zero (M : ℕ) : ((0 : ℤ), (0 : ℤ)) ∈ zBox M := by
  simp [zBox]

private lemma abs_sum_ge_of_not_mem_zBox {M : ℕ} {m : ℤ × ℤ} (hm : m ∉ zBox M) :
    (M : ℝ) ≤ |(m.1 : ℝ)| + |(m.2 : ℝ)| := by
  simp only [zBox, Finset.mem_product, Finset.mem_Icc, not_and_or, not_le] at hm
  rcases hm with (h | h) | (h | h)
  · have h1 : (M : ℝ) < -(m.1 : ℝ) := by
      have : (M : ℝ) < -(m.1 : ℝ) := by exact_mod_cast (show (M : ℤ) < -m.1 by omega)
      exact this
    have h2 : -(m.1 : ℝ) ≤ |(m.1 : ℝ)| := neg_le_abs _
    linarith [abs_nonneg (m.2 : ℝ)]
  · have h1 : (M : ℝ) < (m.1 : ℝ) := by exact_mod_cast h
    have h2 : (m.1 : ℝ) ≤ |(m.1 : ℝ)| := le_abs_self _
    linarith [abs_nonneg (m.2 : ℝ)]
  · have h1 : (M : ℝ) < -(m.2 : ℝ) := by exact_mod_cast (show (M : ℤ) < -m.2 by omega)
    have h2 : -(m.2 : ℝ) ≤ |(m.2 : ℝ)| := neg_le_abs _
    linarith [abs_nonneg (m.1 : ℝ)]
  · have h1 : (M : ℝ) < (m.2 : ℝ) := by exact_mod_cast h
    have h2 : (m.2 : ℝ) ≤ |(m.2 : ℝ)| := le_abs_self _
    linarith [abs_nonneg (m.1 : ℝ)]

private lemma summable_of_exp_bound {f : ℤ × ℤ → ℝ} {c : ℝ} (hc : 0 < c)
    (hf_nonneg : ∀ m, 0 ≤ f m)
    (hexp : Summable (fun m : ℤ × ℤ => Real.exp (c * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * f m)) :
    Summable f := by
  refine hexp.of_nonneg_of_le hf_nonneg (fun m => ?_)
  have hge1 : (1 : ℝ) ≤ Real.exp (c * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) :=
    Real.one_le_exp (by positivity)
  nlinarith [hf_nonneg m]

private lemma tail_sub_zBox_le {f : ℤ × ℤ → ℝ} {c B : ℝ} (hc : 0 < c)
    (hf_nonneg : ∀ m, 0 ≤ f m)
    (hexp : Summable (fun m : ℤ × ℤ => Real.exp (c * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * f m))
    (hB : ∑' m : ℤ × ℤ, Real.exp (c * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * f m ≤ B)
    (M : ℕ) :
    0 ≤ (∑' m : ℤ × ℤ, f m) - ∑ m ∈ zBox M, f m ∧
    (∑' m : ℤ × ℤ, f m) - ∑ m ∈ zBox M, f m ≤ Real.exp (-c * (M : ℝ)) * B := by
  have hf_sum : Summable f := summable_of_exp_bound hc hf_nonneg hexp
  have hsplit := hf_sum.sum_add_tsum_subtype_compl (zBox M)
  have hdiff : (∑' m : ℤ × ℤ, f m) - ∑ m ∈ zBox M, f m =
      ∑' m : {m : ℤ × ℤ // m ∉ zBox M}, f m.1 := by
    linarith
  rw [hdiff]
  constructor
  · exact tsum_nonneg (fun m => hf_nonneg m.1)
  · have hsub_f : Summable (fun m : {m : ℤ × ℤ // m ∉ zBox M} => f m.1) :=
      hf_sum.subtype _
    have hsub_exp : Summable (fun m : {m : ℤ × ℤ // m ∉ zBox M} =>
        Real.exp (c * (|(m.1.1 : ℝ)| + |(m.1.2 : ℝ)|)) * f m.1) :=
      hexp.subtype _
    have hmul_le :
        Real.exp (c * (M : ℝ)) * (∑' m : {m : ℤ × ℤ // m ∉ zBox M}, f m.1) ≤
          ∑' m : {m : ℤ × ℤ // m ∉ zBox M},
            Real.exp (c * (|(m.1.1 : ℝ)| + |(m.1.2 : ℝ)|)) * f m.1 := by
      rw [← tsum_mul_left]
      refine (hsub_f.mul_left _).tsum_le_tsum (fun m => ?_) hsub_exp
      have hge := abs_sum_ge_of_not_mem_zBox m.2
      have hexp_le : Real.exp (c * (M : ℝ)) ≤
          Real.exp (c * (|(m.1.1 : ℝ)| + |(m.1.2 : ℝ)|)) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hge hc.le)
      exact mul_le_mul_of_nonneg_right hexp_le (hf_nonneg m.1)
    have hsub_le_all :
        (∑' m : {m : ℤ × ℤ // m ∉ zBox M},
          Real.exp (c * (|(m.1.1 : ℝ)| + |(m.1.2 : ℝ)|)) * f m.1) ≤
          ∑' m : ℤ × ℤ, Real.exp (c * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * f m := by
      have hsp := hexp.sum_add_tsum_subtype_compl (zBox M)
      have hfin : 0 ≤ ∑ m ∈ zBox M, Real.exp (c * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * f m :=
        Finset.sum_nonneg (fun m _ => mul_nonneg (Real.exp_pos _).le (hf_nonneg m))
      linarith
    have hstep : Real.exp (c * (M : ℝ)) * (∑' m : {m : ℤ × ℤ // m ∉ zBox M}, f m.1) ≤ B :=
      hmul_le.trans (hsub_le_all.trans hB)
    have hpos : 0 < Real.exp (c * (M : ℝ)) := Real.exp_pos _
    calc
      ∑' m : {m : ℤ × ℤ // m ∉ zBox M}, f m.1
          = Real.exp (-c * (M : ℝ)) * (Real.exp (c * (M : ℝ)) *
              ∑' m : {m : ℤ × ℤ // m ∉ zBox M}, f m.1) := by
            rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (-c * (M : ℝ)) * B :=
            mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le

private lemma exists_nat_exp_neg_mul_lt {c B ε : ℝ} (hc : 0 < c) (_hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ M : ℕ, Real.exp (-c * (M : ℝ)) * B < ε := by
  have hlim : Tendsto (fun M : ℕ => Real.exp (-c * (M : ℝ)) * B) atTop (nhds 0) := by
    have h1 : Tendsto (fun M : ℕ => Real.exp (-(c * (M : ℝ)))) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hc))
    have h2 : Tendsto (fun M : ℕ => Real.exp (-c * (M : ℝ)) * B) atTop (nhds (0 * B)) := by
      simpa only [neg_mul] using h1.mul_const B
    simpa using h2
  have hev : ∀ᶠ M : ℕ in atTop, Real.exp (-c * (M : ℝ)) * B < ε :=
    hlim.eventually (gt_mem_nhds hε)
  exact hev.exists

private lemma tendsto_tsum_of_uniform_exp_bound
    (f : ℕ → ℤ × ℤ → ℝ) (f_inf : ℤ × ℤ → ℝ) {c B : ℝ}
    (hc : 0 < c) (hB : 0 ≤ B)
    (hf_nonneg : ∀ n m, 0 ≤ f n m)
    (hfinf_nonneg : ∀ m, 0 ≤ f_inf m)
    (hpt : ∀ m, Tendsto (fun n => f n m) atTop (nhds (f_inf m)))
    (hexp : ∀ n, Summable (fun m : ℤ × ℤ => Real.exp (c * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * f n m) ∧
      ∑' m : ℤ × ℤ, Real.exp (c * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * f n m ≤ B)
    (hexp_inf : Summable (fun m : ℤ × ℤ => Real.exp (c * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * f_inf m) ∧
      ∑' m : ℤ × ℤ, Real.exp (c * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * f_inf m ≤ B) :
    Tendsto (fun n => ∑' m : ℤ × ℤ, f n m) atTop (nhds (∑' m : ℤ × ℤ, f_inf m)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_exp_neg_mul_lt hc hB (show 0 < ε / 3 by linarith)
  have hfin_lim :
      Tendsto (fun n => ∑ m ∈ zBox M, f n m) atTop (nhds (∑ m ∈ zBox M, f_inf m)) :=
    tendsto_finsetSum (zBox M) (fun m _ => hpt m)
  rw [Metric.tendsto_atTop] at hfin_lim
  obtain ⟨N, hN⟩ := hfin_lim (ε / 3) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  have hfin_close : |(∑ m ∈ zBox M, f n m) - ∑ m ∈ zBox M, f_inf m| < ε / 3 := by
    simpa only [Real.dist_eq] using hN n hn
  have ht_n := tail_sub_zBox_le hc (hf_nonneg n) (hexp n).1 (hexp n).2 M
  have ht_inf := tail_sub_zBox_le hc hfinf_nonneg hexp_inf.1 hexp_inf.2 M
  have hsplit :
      (∑' m : ℤ × ℤ, f n m) - ∑' m : ℤ × ℤ, f_inf m =
        ((∑' m : ℤ × ℤ, f n m) - ∑ m ∈ zBox M, f n m) +
          ((∑ m ∈ zBox M, f n m) - ∑ m ∈ zBox M, f_inf m) -
          ((∑' m : ℤ × ℤ, f_inf m) - ∑ m ∈ zBox M, f_inf m) := by ring
  rw [hsplit]
  have habs_n : |(∑' m : ℤ × ℤ, f n m) - ∑ m ∈ zBox M, f n m| ≤ Real.exp (-c * (M : ℝ)) * B := by
    rw [abs_of_nonneg ht_n.1]; exact ht_n.2
  have habs_inf : |(∑' m : ℤ × ℤ, f_inf m) - ∑ m ∈ zBox M, f_inf m| ≤ Real.exp (-c * (M : ℝ)) * B := by
    rw [abs_of_nonneg ht_inf.1]; exact ht_inf.2
  have htri :
      |((∑' m : ℤ × ℤ, f n m) - ∑ m ∈ zBox M, f n m) +
          ((∑ m ∈ zBox M, f n m) - ∑ m ∈ zBox M, f_inf m) -
          ((∑' m : ℤ × ℤ, f_inf m) - ∑ m ∈ zBox M, f_inf m)| ≤
        |(∑' m : ℤ × ℤ, f n m) - ∑ m ∈ zBox M, f n m| +
          |(∑ m ∈ zBox M, f n m) - ∑ m ∈ zBox M, f_inf m| +
          |(∑' m : ℤ × ℤ, f_inf m) - ∑ m ∈ zBox M, f_inf m| := by
    calc
      _ ≤ |((∑' m : ℤ × ℤ, f n m) - ∑ m ∈ zBox M, f n m) +
            ((∑ m ∈ zBox M, f n m) - ∑ m ∈ zBox M, f_inf m)| +
            |(∑' m : ℤ × ℤ, f_inf m) - ∑ m ∈ zBox M, f_inf m| := abs_sub _ _
      _ ≤ |(∑' m : ℤ × ℤ, f n m) - ∑ m ∈ zBox M, f n m| +
            |(∑ m ∈ zBox M, f n m) - ∑ m ∈ zBox M, f_inf m| +
            |(∑' m : ℤ × ℤ, f_inf m) - ∑ m ∈ zBox M, f_inf m| := by
            linarith [abs_add_le ((∑' m : ℤ × ℤ, f n m) - ∑ m ∈ zBox M, f n m)
              ((∑ m ∈ zBox M, f n m) - ∑ m ∈ zBox M, f_inf m)]
  linarith

private lemma sq_le_const_mul_exp {a : ℝ} (ha : 0 < a) (u : ℝ) (hu : 0 ≤ u) :
    u ^ 2 ≤ (2 / a ^ 2) * Real.exp (a * u) := by
  have htau : 0 ≤ a * u := mul_nonneg ha.le hu
  have hsum := Real.sum_le_exp_of_nonneg htau 3
  have heval : ∑ k ∈ Finset.range 3, (a * u) ^ k / (k.factorial : ℝ) =
      1 + a * u + (a * u) ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [heval] at hsum
  have hquad : (a * u) ^ 2 / 2 ≤ Real.exp (a * u) := by linarith
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  calc
    u ^ 2 = (2 / a ^ 2) * ((a * u) ^ 2 / 2) := by field_simp [ha.ne']
    _ ≤ (2 / a ^ 2) * Real.exp (a * u) := mul_le_mul_of_nonneg_left hquad (by positivity)

private lemma tightness_ratio_limit_clause
    (p r : ℕ → ℤ × ℤ → ℝ) (r_inf : ℤ × ℤ → ℝ) (lam₀ C_exp : ℝ)
    (hlam₀ : 0 < lam₀) (hC_exp : 0 ≤ C_exp)
    (hp_nonneg : ∀ n m, 0 ≤ p n m)
    (hp_sum : ∀ n, Summable (p n) ∧ ∑' m : ℤ × ℤ, p n m = 1)
    (hp_ratio : ∀ n m, p n m = p n (0, 0) * r n m)
    (hr_bounds : ∀ n m, 0 ≤ r n m ∧ r n m ≤ 1 ∧ r n (0, 0) = 1)
    (hr_lim : ∀ m, Tendsto (fun n => r n m) atTop (nhds (r_inf m)))
    (hexp : ∀ n, Summable (fun m : ℤ × ℤ => Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * p n m) ∧
      ∑' m : ℤ × ℤ, Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * p n m ≤ C_exp) :
    Summable r_inf ∧ 0 < ∑' m : ℤ × ℤ, r_inf m ∧
    Tendsto (fun n => p n (0, 0)) atTop (nhds ((∑' m : ℤ × ℤ, r_inf m)⁻¹)) ∧
    (∀ m : ℤ × ℤ, Tendsto (fun n => p n m) atTop (nhds (r_inf m / ∑' m' : ℤ × ℤ, r_inf m'))) ∧
    Summable (fun m : ℤ × ℤ => (m.2 : ℝ) ^ 2 * r_inf m) ∧
    Tendsto (fun n => ∑' m : ℤ × ℤ, (m.2 : ℝ) ^ 2 * p n m) atTop
      (nhds ((∑' m : ℤ × ℤ, (m.2 : ℝ) ^ 2 * r_inf m) / (∑' m : ℤ × ℤ, r_inf m))) := by
  -- Step 1: Uniform positive lower bound on p n (0, 0)
  obtain ⟨M₀, hM₀⟩ := exists_nat_exp_neg_mul_lt hlam₀ hC_exp (show (0 : ℝ) < 1 / 2 by norm_num)
  have hcard_pos : 0 < ((zBox M₀).card : ℝ) := by
    have hmem : ((0 : ℤ), (0 : ℤ)) ∈ zBox M₀ := mem_zBox_zero M₀
    exact_mod_cast Finset.card_pos.mpr ⟨(0, 0), hmem⟩
  let c₀ : ℝ := (2 * ((zBox M₀).card : ℝ))⁻¹
  have h2card_pos : 0 < 2 * ((zBox M₀).card : ℝ) := mul_pos two_pos hcard_pos
  have hc₀_pos : 0 < c₀ := inv_pos.mpr h2card_pos
  have hp0_ge : ∀ n, c₀ ≤ p n (0, 0) := by
    intro n
    have htail := (tail_sub_zBox_le hlam₀ (hp_nonneg n) (hexp n).1 (hexp n).2 M₀).2
    rw [(hp_sum n).2] at htail
    have hbox_ge : (1 / 2 : ℝ) ≤ ∑ m ∈ zBox M₀, p n m := by linarith
    have hbox_le : ∑ m ∈ zBox M₀, p n m ≤ ((zBox M₀).card : ℝ) * p n (0, 0) := by
      have h1 : ∑ m ∈ zBox M₀, p n m ≤ ∑ _m ∈ zBox M₀, p n (0, 0) := by
        refine Finset.sum_le_sum (fun m _ => ?_)
        rw [hp_ratio n m]
        have hr1 : r n m ≤ 1 := (hr_bounds n m).2.1
        nlinarith [hp_nonneg n (0, 0)]
      simpa [Finset.sum_const, nsmul_eq_mul] using h1
    have hpos : 0 < p n (0, 0) := by
      by_contra hle
      push Not at hle
      have hmul : ((zBox M₀).card : ℝ) * p n (0, 0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hcard_pos.le hle
      linarith
    simp only [c₀]
    rw [inv_le_comm₀ h2card_pos hpos]
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  have hp0_pos : ∀ n, 0 < p n (0, 0) := fun n => lt_of_lt_of_le hc₀_pos (hp0_ge n)
  -- Step 2: Uniform exponential bound on r n and r_inf
  let B_r : ℝ := c₀⁻¹ * C_exp
  have hBr_nonneg : 0 ≤ B_r := mul_nonneg (inv_nonneg.mpr hc₀_pos.le) hC_exp
  have hr_exp : ∀ n,
      Summable (fun m : ℤ × ℤ => Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * r n m) ∧
      ∑' m : ℤ × ℤ, Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * r n m ≤ B_r := by
    intro n
    have hpt : ∀ m, Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * r n m =
        (p n (0, 0))⁻¹ * (Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * p n m) := by
      intro m
      rw [hp_ratio n m]
      have hne : p n (0, 0) ≠ 0 := (hp0_pos n).ne'
      field_simp [hne]
    have hsum : Summable (fun m : ℤ × ℤ => Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * r n m) :=
      ((hexp n).1.mul_left (p n (0, 0))⁻¹).congr (fun m => (hpt m).symm)
    refine ⟨hsum, ?_⟩
    simp_rw [hpt, tsum_mul_left]
    have hinv_le : (p n (0, 0))⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀_pos (hp0_ge n)
    have htsum_nonneg : 0 ≤ ∑' m : ℤ × ℤ, Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * p n m :=
      tsum_nonneg (fun m => mul_nonneg (Real.exp_pos _).le (hp_nonneg n m))
    exact (mul_le_mul_of_nonneg_right hinv_le htsum_nonneg).trans
      (mul_le_mul_of_nonneg_left (hexp n).2 (inv_nonneg.mpr hc₀_pos.le))
  have hr_inf_nonneg : ∀ m, 0 ≤ r_inf m := fun m =>
    ge_of_tendsto' (hr_lim m) (fun n => (hr_bounds n m).1)
  have hr_inf_zero : r_inf (0, 0) = 1 := by
    have h1 : Tendsto (fun n => r n (0, 0)) atTop (nhds 1) := by
      have heq : (fun n => r n (0, 0)) = fun _ => 1 := funext (fun n => (hr_bounds n (0, 0)).2.2)
      rw [heq]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (hr_lim (0, 0)) h1
  have hr_inf_exp :
      Summable (fun m : ℤ × ℤ => Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * r_inf m) ∧
      ∑' m : ℤ × ℤ, Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * r_inf m ≤ B_r := by
    have hfin : ∀ s : Finset (ℤ × ℤ),
        ∑ m ∈ s, Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * r_inf m ≤ B_r := by
      intro s
      have hlim : Tendsto (fun n => ∑ m ∈ s, Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * r n m)
          atTop (nhds (∑ m ∈ s, Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * r_inf m)) :=
        tendsto_finsetSum s (fun m _ => (hr_lim m).const_mul _)
      refine le_of_tendsto hlim (Eventually.of_forall (fun n => ?_))
      exact ((hr_exp n).1.sum_le_tsum s (fun m _ =>
        mul_nonneg (Real.exp_pos _).le (hr_bounds n m).1)).trans (hr_exp n).2
    have hsum : Summable (fun m : ℤ × ℤ => Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * r_inf m) :=
      summable_of_sum_le (fun m => mul_nonneg (Real.exp_pos _).le (hr_inf_nonneg m)) hfin
    exact ⟨hsum, hsum.tsum_le_of_sum_le hfin⟩
  have hsum_r_inf : Summable r_inf := summable_of_exp_bound hlam₀ hr_inf_nonneg hr_inf_exp.1
  have htsum_r_inf_pos : 0 < ∑' m : ℤ × ℤ, r_inf m := by
    have hge1 : (1 : ℝ) ≤ ∑' m : ℤ × ℤ, r_inf m := by
      rw [← hr_inf_zero]
      exact hsum_r_inf.le_tsum (0, 0) (fun m _ => hr_inf_nonneg m)
    linarith
  -- Step 3: Convergence of ∑' r n, p n (0, 0), and p n m
  have hr_tsum_lim :
      Tendsto (fun n => ∑' m : ℤ × ℤ, r n m) atTop (nhds (∑' m : ℤ × ℤ, r_inf m)) :=
    tendsto_tsum_of_uniform_exp_bound r r_inf hlam₀ hBr_nonneg
      (fun n m => (hr_bounds n m).1) hr_inf_nonneg hr_lim hr_exp hr_inf_exp
  have hp0_eq : ∀ n, p n (0, 0) = (∑' m : ℤ × ℤ, r n m)⁻¹ := by
    intro n
    have h1 : (1 : ℝ) = p n (0, 0) * ∑' m : ℤ × ℤ, r n m := by
      rw [← tsum_mul_left]
      simpa only [← hp_ratio n] using (hp_sum n).2.symm
    have hne : ∑' m : ℤ × ℤ, r n m ≠ 0 := by
      intro hz; rw [hz, mul_zero] at h1; norm_num at h1
    field_simp [hne]
    linarith
  have hp0_lim : Tendsto (fun n => p n (0, 0)) atTop (nhds ((∑' m : ℤ × ℤ, r_inf m)⁻¹)) := by
    simpa only [← hp0_eq] using hr_tsum_lim.inv₀ htsum_r_inf_pos.ne'
  have hp_pt_lim : ∀ m : ℤ × ℤ,
      Tendsto (fun n => p n m) atTop (nhds (r_inf m / ∑' m' : ℤ × ℤ, r_inf m')) := by
    intro m
    have hmul := hp0_lim.mul (hr_lim m)
    have htarget : (∑' m' : ℤ × ℤ, r_inf m')⁻¹ * r_inf m = r_inf m / ∑' m' : ℤ × ℤ, r_inf m' := by
      ring
    rw [htarget] at hmul
    exact hmul.congr (fun n => (hp_ratio n m).symm)
  -- Step 4: Convergence of second moment ∑' m₂^2 * p n m
  let c2 : ℝ := lam₀ / 2
  have hc2 : 0 < c2 := half_pos hlam₀
  let Cq : ℝ := 2 / c2 ^ 2
  have hCq_nonneg : 0 ≤ Cq := by positivity
  have hm2_dom : ∀ m : ℤ × ℤ,
      Real.exp (c2 * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * (m.2 : ℝ) ^ 2 ≤
        Cq * Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) := by
    intro m
    have hu : 0 ≤ |(m.1 : ℝ)| + |(m.2 : ℝ)| := by positivity
    have hsq1 : (m.2 : ℝ) ^ 2 ≤ (|(m.1 : ℝ)| + |(m.2 : ℝ)|) ^ 2 := by
      have h1 : |(m.2 : ℝ)| ≤ |(m.1 : ℝ)| + |(m.2 : ℝ)| := by linarith [abs_nonneg (m.1 : ℝ)]
      have h2 : (m.2 : ℝ) ^ 2 = |(m.2 : ℝ)| ^ 2 := (sq_abs _).symm
      rw [h2]; nlinarith [abs_nonneg (m.2 : ℝ)]
    have hsq2 : (|(m.1 : ℝ)| + |(m.2 : ℝ)|) ^ 2 ≤ Cq * Real.exp (c2 * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) :=
      sq_le_const_mul_exp hc2 _ hu
    have hmul := mul_le_mul_of_nonneg_left (hsq1.trans hsq2)
      (Real.exp_pos (c2 * (|(m.1 : ℝ)| + |(m.2 : ℝ)|))).le
    refine hmul.trans_eq ?_
    have hexp_add :
        Real.exp (c2 * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * Real.exp (c2 * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) =
          Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) := by
      rw [← Real.exp_add]; congr 1; simp only [c2]; ring
    calc
      Real.exp (c2 * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * (Cq * Real.exp (c2 * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)))
          = Cq * (Real.exp (c2 * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) *
              Real.exp (c2 * (|(m.1 : ℝ)| + |(m.2 : ℝ)|))) := by ring
      _ = Cq * Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) := by rw [hexp_add]
  have hsum_m2_rinf_exp :
      Summable (fun m : ℤ × ℤ =>
        Real.exp (c2 * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * ((m.2 : ℝ) ^ 2 * r_inf m)) := by
    refine (hr_inf_exp.1.mul_left Cq).of_nonneg_of_le
      (fun m => by positivity [hr_inf_nonneg m]) (fun m => ?_)
    have h := mul_le_mul_of_nonneg_right (hm2_dom m) (hr_inf_nonneg m)
    simpa only [mul_assoc] using h
  have hsum_m2_rinf : Summable (fun m : ℤ × ℤ => (m.2 : ℝ) ^ 2 * r_inf m) :=
    summable_of_exp_bound hc2 (fun m => mul_nonneg (sq_nonneg _) (hr_inf_nonneg m)) hsum_m2_rinf_exp
  let B2 : ℝ := max (Cq * C_exp) (Cq * (B_r / ∑' m : ℤ × ℤ, r_inf m))
  have hB2_nonneg : 0 ≤ B2 := le_trans (by positivity) (le_max_left _ _)
  have hm2_p_exp : ∀ n,
      Summable (fun m : ℤ × ℤ =>
        Real.exp (c2 * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * ((m.2 : ℝ) ^ 2 * p n m)) ∧
      ∑' m : ℤ × ℤ,
        Real.exp (c2 * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * ((m.2 : ℝ) ^ 2 * p n m) ≤ B2 := by
    intro n
    have hle : ∀ m : ℤ × ℤ,
        Real.exp (c2 * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * ((m.2 : ℝ) ^ 2 * p n m) ≤
          Cq * (Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * p n m) := by
      intro m
      have h := mul_le_mul_of_nonneg_right (hm2_dom m) (hp_nonneg n m)
      simpa only [mul_assoc] using h
    have hsum : Summable (fun m : ℤ × ℤ =>
        Real.exp (c2 * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * ((m.2 : ℝ) ^ 2 * p n m)) :=
      ((hexp n).1.mul_left Cq).of_nonneg_of_le
        (fun m => by positivity [hp_nonneg n m]) hle
    refine ⟨hsum, ?_⟩
    have htsum := hsum.tsum_le_tsum hle ((hexp n).1.mul_left Cq)
    rw [tsum_mul_left] at htsum
    exact htsum.trans ((mul_le_mul_of_nonneg_left (hexp n).2 hCq_nonneg).trans (le_max_left _ _))
  have hm2_pinf_exp :
      Summable (fun m : ℤ × ℤ =>
        Real.exp (c2 * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) *
          ((m.2 : ℝ) ^ 2 * (r_inf m / ∑' m' : ℤ × ℤ, r_inf m'))) ∧
      ∑' m : ℤ × ℤ,
        Real.exp (c2 * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) *
          ((m.2 : ℝ) ^ 2 * (r_inf m / ∑' m' : ℤ × ℤ, r_inf m')) ≤ B2 := by
    have hscale : ∀ m : ℤ × ℤ,
        Real.exp (c2 * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) *
          ((m.2 : ℝ) ^ 2 * (r_inf m / ∑' m' : ℤ × ℤ, r_inf m')) =
        (∑' m' : ℤ × ℤ, r_inf m')⁻¹ *
          (Real.exp (c2 * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * ((m.2 : ℝ) ^ 2 * r_inf m)) := by
      intro m; ring
    have hsum : Summable (fun m : ℤ × ℤ =>
        Real.exp (c2 * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) *
          ((m.2 : ℝ) ^ 2 * (r_inf m / ∑' m' : ℤ × ℤ, r_inf m'))) :=
      (hsum_m2_rinf_exp.mul_left (∑' m' : ℤ × ℤ, r_inf m')⁻¹).congr (fun m => (hscale m).symm)
    refine ⟨hsum, ?_⟩
    simp_rw [hscale, tsum_mul_left]
    have hle1 : ∑' m : ℤ × ℤ,
        Real.exp (c2 * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * ((m.2 : ℝ) ^ 2 * r_inf m) ≤ Cq * B_r := by
      have h := hsum_m2_rinf_exp.tsum_le_tsum (fun m => by
        have h1 := mul_le_mul_of_nonneg_right (hm2_dom m) (hr_inf_nonneg m)
        simpa only [mul_assoc] using h1) (hr_inf_exp.1.mul_left Cq)
      rw [tsum_mul_left] at h
      exact h.trans (mul_le_mul_of_nonneg_left hr_inf_exp.2 hCq_nonneg)
    have hstep := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr htsum_r_inf_pos.le)
    have heq : (∑' m' : ℤ × ℤ, r_inf m')⁻¹ * (Cq * B_r) = Cq * (B_r / ∑' m : ℤ × ℤ, r_inf m) := by
      ring
    rw [heq] at hstep
    exact hstep.trans (le_max_right _ _)
  have hm2_lim :=
    tendsto_tsum_of_uniform_exp_bound
      (fun n m => (m.2 : ℝ) ^ 2 * p n m)
      (fun m => (m.2 : ℝ) ^ 2 * (r_inf m / ∑' m' : ℤ × ℤ, r_inf m'))
      hc2 hB2_nonneg
      (fun n m => mul_nonneg (sq_nonneg _) (hp_nonneg n m))
      (fun m => mul_nonneg (sq_nonneg _) (div_nonneg (hr_inf_nonneg m) htsum_r_inf_pos.le))
      (fun m => (hp_pt_lim m).const_mul ((m.2 : ℝ) ^ 2))
      hm2_p_exp hm2_pinf_exp
  have hm2_rhs :
      (∑' m : ℤ × ℤ, (m.2 : ℝ) ^ 2 * (r_inf m / ∑' m' : ℤ × ℤ, r_inf m')) =
        (∑' m : ℤ × ℤ, (m.2 : ℝ) ^ 2 * r_inf m) / ∑' m : ℤ × ℤ, r_inf m := by
    have h1 : ∀ m : ℤ × ℤ, (m.2 : ℝ) ^ 2 * (r_inf m / ∑' m' : ℤ × ℤ, r_inf m') =
        ((m.2 : ℝ) ^ 2 * r_inf m) / ∑' m' : ℤ × ℤ, r_inf m' := fun m => by ring
    simp_rw [h1, div_eq_mul_inv, tsum_mul_right]
  rw [hm2_rhs] at hm2_lim
  exact ⟨hsum_r_inf, htsum_r_inf_pos, hp0_lim, hp_pt_lim, hsum_m2_rinf, hm2_lim⟩

/-! ### Part 4: Gaussian Factorization of the `m₁`-Sum -/

private lemma gaussian_m1_factorization (τ K : ℝ) (hτ : 0 < τ) (hK : 0 < K) :
    ((∑' m : ℤ × ℤ, (m.2 : ℝ) ^ 2 *
        Real.exp (-(τ * (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 / τ) / (2 * K))) /
      (∑' m : ℤ × ℤ,
        Real.exp (-(τ * (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 / τ) / (2 * K)))) =
      τ * twistedTorusDirect τ K := by
  let f₁ : ℤ → ℝ := fun m₁ => Real.exp (-(τ * (m₁ : ℝ) ^ 2) / (2 * K))
  let f₂ : ℤ → ℝ := fun m₂ => Real.exp (-(m₂ : ℝ) ^ 2 / (2 * τ * K))
  let g₂ : ℤ → ℝ := fun m₂ => (m₂ : ℝ) ^ 2 * f₂ m₂
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha1 : 0 < τ / (2 * Real.pi * K) := by positivity
  have ha2 : 0 < (2 * Real.pi * τ * K)⁻¹ := by positivity
  have hsf₁ : Summable f₁ := by
    have h := summable_pow_mul_jacobiTheta₂_term_bound 0 ha1 0
    refine h.congr (fun m₁ => ?_)
    simp only [f₁, pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
    congr 1; field_simp [hpi.ne', hK.ne']
  have hsf₂ : Summable f₂ := by
    have h := summable_pow_mul_jacobiTheta₂_term_bound 0 ha2 0
    refine h.congr (fun m₂ => ?_)
    simp only [f₂, pow_zero, one_mul, mul_zero, zero_mul, sub_zero]
    congr 1; field_simp [hpi.ne', hτ.ne', hK.ne']
  have hsg₂ : Summable g₂ := by
    have h := summable_pow_mul_jacobiTheta₂_term_bound 0 ha2 2
    refine h.congr (fun m₂ => ?_)
    simp only [g₂, f₂, mul_zero, zero_mul, sub_zero]
    rw [Int.cast_abs, sq_abs]
    congr 2; field_simp [hpi.ne', hτ.ne', hK.ne']
  have hsplit : ∀ m : ℤ × ℤ,
      Real.exp (-(τ * (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 / τ) / (2 * K)) = f₁ m.1 * f₂ m.2 := by
    intro m
    simp only [f₁, f₂, ← Real.exp_add]
    congr 1
    field_simp [hτ.ne', hK.ne']
    ring
  have hprod_den :
      (∑' m : ℤ × ℤ, Real.exp (-(τ * (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 / τ) / (2 * K))) =
        (∑' m₁ : ℤ, f₁ m₁) * (∑' m₂ : ℤ, f₂ m₂) := by
    simp_rw [hsplit]
    have hsp : Summable (fun m : ℤ × ℤ => f₁ m.1 * f₂ m.2) :=
      hsf₁.mul_of_nonneg hsf₂ (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    rw [hsp.tsum_prod]
    simp_rw [tsum_mul_left, tsum_mul_right]
  have hprod_num :
      (∑' m : ℤ × ℤ, (m.2 : ℝ) ^ 2 *
          Real.exp (-(τ * (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 / τ) / (2 * K))) =
        (∑' m₁ : ℤ, f₁ m₁) * (∑' m₂ : ℤ, g₂ m₂) := by
    have hrew : ∀ m : ℤ × ℤ,
        (m.2 : ℝ) ^ 2 * Real.exp (-(τ * (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 / τ) / (2 * K)) =
          f₁ m.1 * g₂ m.2 := by
      intro m; rw [hsplit m]; simp only [g₂]; ring
    simp_rw [hrew]
    have hsp : Summable (fun m : ℤ × ℤ => f₁ m.1 * g₂ m.2) :=
      hsf₁.mul_of_nonneg hsg₂ (fun _ => (Real.exp_pos _).le)
        (fun _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
    rw [hsp.tsum_prod]
    simp_rw [tsum_mul_left, tsum_mul_right]
  have hf1_pos : 0 < ∑' m₁ : ℤ, f₁ m₁ := by
    have h0 : (1 : ℝ) = f₁ 0 := by simp [f₁]
    have hle : (1 : ℝ) ≤ ∑' m₁ : ℤ, f₁ m₁ := by
      rw [h0]; exact hsf₁.le_tsum 0 (fun _ _ => (Real.exp_pos _).le)
    linarith
  rw [hprod_num, hprod_den, mul_div_mul_left _ _ hf1_pos.ne']
  unfold twistedTorusDirect
  simp only [f₂, g₂]
  field_simp [hτ.ne']

/-! ### Main Theorem (`target8_two_stage_restoration_and_winding_limit`) -/

/-- **Target 8 (Section 5 Proposition 5.3 Stage 2 & Proof of Theorem 1.3 — Unconditional):**
Exact algebraic patch-loss and confined restoration identities, iterated-limsup transfer,
uniform exponential moment + pointwise ratio convergence to the unique limiting winding law
and second moment, and Gaussian factorization of the `m₁`-sum. -/
public theorem target8_two_stage_restoration_and_winding_limit :
    (∀ {ι : Type*} (S : Finset ι) (Z_cut_s Z_cut_0 K_s K_0 : ι → ℝ) (d₀ : ℝ),
      0 < d₀ → (∑ u ∈ S, Z_cut_0 u) ≠ 0 →
      (∀ u ∈ S, 0 ≤ Z_cut_s u ∧ 0 ≤ Z_cut_0 u ∧ K_s u ≤ d₀ ∧ K_0 u ≤ d₀) →
      let Z0 : ℝ := ∑ u ∈ S, Z_cut_0 u
      let F_cut : ℝ := (∑ u ∈ S, Z_cut_s u) / Z0
      let E_K0 : ℝ := (∑ u ∈ S, Z_cut_0 u * (K_0 u / d₀)) / Z0
      let L_s : ℝ := ∑ u ∈ S, (Z_cut_s u / Z0) * (1 - K_s u / d₀)
      let L_0 : ℝ := ∑ u ∈ S, (Z_cut_0 u / Z0) * (1 - K_0 u / d₀)
      0 ≤ L_s ∧ 0 ≤ L_0 ∧
      (∑ u ∈ S, Z_cut_s u * K_s u) / (d₀ * Z0) = F_cut - L_s ∧
      E_K0 = 1 - L_0 ∧
      (E_K0 ≠ 0 →
        ((∑ u ∈ S, Z_cut_s u * K_s u) / (∑ u ∈ S, Z_cut_0 u * K_0 u)) =
          (F_cut - L_s) / (1 - L_0))) ∧
    (∀ (F_G1 L_s L_0 : ℕ → ℕ → ℝ) (E : ℝ),
      (∀ ε > 0, ∃ D : ℕ, ∀ d ≥ D, ∃ L₀ : ℕ, ∀ n ≥ L₀,
        |F_G1 d n - E| ≤ ε ∧ 0 ≤ L_s d n ∧ L_s d n ≤ ε ∧ 0 ≤ L_0 d n ∧ L_0 d n ≤ ε) →
      ∀ ε > 0, ∃ D : ℕ, ∀ d ≥ D, ∃ L₀ : ℕ, ∀ n ≥ L₀,
        |(F_G1 d n - L_s d n) / (1 - L_0 d n) - E| ≤ ε) ∧
    (∀ (p r : ℕ → ℤ × ℤ → ℝ) (r_inf : ℤ × ℤ → ℝ) (lam₀ C_exp : ℝ),
      0 < lam₀ → 0 ≤ C_exp →
      (∀ n m, 0 ≤ p n m) →
      (∀ n, Summable (p n) ∧ ∑' m : ℤ × ℤ, p n m = 1) →
      (∀ n m, p n m = p n (0, 0) * r n m) →
      (∀ n m, 0 ≤ r n m ∧ r n m ≤ 1 ∧ r n (0, 0) = 1) →
      (∀ m, Filter.Tendsto (fun n => r n m) Filter.atTop (nhds (r_inf m))) →
      (∀ n, Summable (fun m : ℤ × ℤ => Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * p n m) ∧
        ∑' m : ℤ × ℤ, Real.exp (lam₀ * (|(m.1 : ℝ)| + |(m.2 : ℝ)|)) * p n m ≤ C_exp) →
      Summable r_inf ∧ 0 < ∑' m : ℤ × ℤ, r_inf m ∧
      Filter.Tendsto (fun n => p n (0, 0)) Filter.atTop (nhds ((∑' m : ℤ × ℤ, r_inf m)⁻¹)) ∧
      (∀ m : ℤ × ℤ, Filter.Tendsto (fun n => p n m) Filter.atTop
        (nhds (r_inf m / ∑' m' : ℤ × ℤ, r_inf m'))) ∧
      Summable (fun m : ℤ × ℤ => (m.2 : ℝ) ^ 2 * r_inf m) ∧
      Filter.Tendsto (fun n => ∑' m : ℤ × ℤ, (m.2 : ℝ) ^ 2 * p n m) Filter.atTop
        (nhds ((∑' m : ℤ × ℤ, (m.2 : ℝ) ^ 2 * r_inf m) / (∑' m : ℤ × ℤ, r_inf m)))) ∧
    (∀ τ K : ℝ, 0 < τ → 0 < K →
      ((∑' m : ℤ × ℤ, (m.2 : ℝ) ^ 2 *
          Real.exp (-(τ * (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 / τ) / (2 * K))) /
        (∑' m : ℤ × ℤ,
          Real.exp (-(τ * (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 / τ) / (2 * K)))) =
        τ * twistedTorusDirect τ K) :=
  ⟨fun S Z_cut_s Z_cut_0 K_s K_0 d₀ hd₀ hZ0_ne hbounds =>
     patch_loss_restoration_clause S Z_cut_s Z_cut_0 K_s K_0 d₀ hd₀ hZ0_ne hbounds,
   fun F_G1 L_s L_0 E h => iterated_limsup_transfer_clause F_G1 L_s L_0 E h,
   fun p r r_inf lam₀ C_exp hlam₀ hC_exp hp_nonneg hp_sum hp_ratio hr_bounds hr_lim hexp =>
     tightness_ratio_limit_clause p r r_inf lam₀ C_exp hlam₀ hC_exp hp_nonneg hp_sum
       hp_ratio hr_bounds hr_lim hexp,
   fun τ K hτ hK => gaussian_m1_factorization τ K hτ hK⟩

end NelsonKosterlitzXY
