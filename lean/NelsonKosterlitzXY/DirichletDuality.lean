-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NelsonKosterlitzXY.Core
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Target 1 — Finite-Volume Dirichlet Duality, Integrated Strict Increase, and Right-Continuity

Proves `target1_dirichlet_duality_and_basic_upsilon`:
1. Exact discrete Neumann Laplacian telescoping and Green energy `1 - 1/N` on `B_N` (Lemma 2.1, Cor. 2.2(3));
2. Finite-volume Fourier second-derivative duality for symmetric finite weights (Lemma 2.1);
3. Integrated strict-increase inequality `Υ(b₁)⁻¹ - Υ(b₂)⁻¹ ≥ b₁⁻¹ - b₂⁻¹` (Cor. 2.2(3), Eq. 2.3);
4. Cutting-comparison upper semicontinuity and right-continuity on `(0, ∞)` (Cor. 2.2(4), Eq. 2.4);
5. Villain coupling rescaling preserving integrated strict increase (Section 7, Eq. 7.2).
-/

@[expose] public section

namespace NelsonKosterlitzXY

open scoped BigOperators Topology
open Filter

/-! ### 1. Discrete Neumann Laplacian Telescoping and Green Energy on `B_{N+2}` -/

private lemma neumannLaplacian_affineTest2_eval (N : ℕ) (u v : Fin (N + 2)) :
    neumannLaplacian (affineTest2 (N + 2)) (u, v) =
      if v = 0 then -(1 / ((N + 2 : ℕ) : ℝ))
      else if v = Fin.last (N + 1) then 1 / ((N + 2 : ℕ) : ℝ)
      else 0 := by
  unfold neumannLaplacian
  have hzero_hor : ∀ q : Fin (N + 2) × Fin (N + 2),
      q.2 = v → affineTest2 (N + 2) (u, v) - affineTest2 (N + 2) q = 0 := by
    intro q hq
    simp [affineTest2, hq]
  -- Restrict the neighbor sum to vertical neighbors (`q.1 = u ∧ q.2 ≠ v`).
  let S_all : Finset (Fin (N + 2) × Fin (N + 2)) :=
    Finset.univ.filter (fun q => gridAdjBool (u, v) q = true)
  let S_ver : Finset (Fin (N + 2) × Fin (N + 2)) :=
    Finset.univ.filter (fun q => q.1 = u ∧ (q.2.val + 1 = v.val ∨ v.val + 1 = q.2.val))
  have hsum_eq :
      ∑ q ∈ S_all, (affineTest2 (N + 2) (u, v) - affineTest2 (N + 2) q) =
        ∑ q ∈ S_ver, (affineTest2 (N + 2) (u, v) - affineTest2 (N + 2) q) := by
    refine (Finset.sum_subset_zero_on_sdiff ?_ ?_ (fun _ _ => rfl)).symm
    · intro q hq
      simp only [S_ver, S_all, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      unfold gridAdjBool
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact Or.inr ⟨hq.1.symm, Or.symm hq.2⟩
    · intro q hq
      simp only [Finset.mem_sdiff, S_all, S_ver, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      rcases hq with ⟨hadj, hnotv⟩
      unfold gridAdjBool at hadj
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hadj
      rcases hadj with ⟨_, hq2⟩ | ⟨hq1, hq2⟩
      · exact hzero_hor q hq2.symm
      · exfalso; exact hnotv ⟨hq1.symm, Or.symm hq2⟩
  rw [hsum_eq]
  have hNpos : ((N + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  by_cases hv0 : v = 0
  · subst hv0
    simp only [↓reduceIte]
    have hS : S_ver = {(u, ⟨1, by omega⟩)} := by
      ext ⟨q1, q2⟩
      simp only [S_ver, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Prod.mk.injEq, Fin.ext_iff, Fin.val_zero]
      constructor
      · rintro ⟨hq1, h | h⟩
        · omega
        · exact ⟨hq1, by omega⟩
      · rintro ⟨hq1, h⟩
        exact ⟨hq1, Or.inr (by omega)⟩
    rw [hS, Finset.sum_singleton]
    simp [affineTest2]
  · simp only [hv0, ↓reduceIte]
    by_cases hvL : v = Fin.last (N + 1)
    · subst hvL
      simp only [↓reduceIte]
      have hS : S_ver = {(u, ⟨N, by omega⟩)} := by
        ext ⟨q1, q2⟩
        simp only [S_ver, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Prod.mk.injEq, Fin.ext_iff, Fin.val_last]
        constructor
        · rintro ⟨hq1, h | h⟩
          · exact ⟨hq1, by omega⟩
          · have := q2.isLt; omega
        · rintro ⟨hq1, h⟩
          exact ⟨hq1, Or.inl (by omega)⟩
      rw [hS, Finset.sum_singleton]
      simp only [affineTest2, Fin.val_last]
      push_cast
      field_simp [hNpos]
      ring
    · simp only [hvL, ↓reduceIte]
      have hv_pos : 0 < v.val := Nat.pos_of_ne_zero (fun h => hv0 (Fin.ext h))
      have hv_lt : v.val < N + 1 := by
        have := v.isLt
        by_contra h
        push Not at h
        exact hvL (Fin.ext (by simp [Fin.val_last]; omega))
      let p_lo : Fin (N + 2) × Fin (N + 2) := (u, ⟨v.val - 1, by omega⟩)
      let p_hi : Fin (N + 2) × Fin (N + 2) := (u, ⟨v.val + 1, by omega⟩)
      have hne : p_lo ≠ p_hi := by
        intro h
        have := congrArg (fun p => p.2.val) h
        dsimp [p_lo, p_hi] at this
        omega
      have hS : S_ver = {p_lo, p_hi} := by
        ext ⟨q1, q2⟩
        simp only [S_ver, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Prod.mk.injEq, Fin.ext_iff, p_lo, p_hi]
        constructor
        · rintro ⟨hq1, h | h⟩
          · exact Or.inl ⟨hq1, by omega⟩
          · exact Or.inr ⟨hq1, by omega⟩
        · rintro (⟨hq1, h⟩ | ⟨hq1, h⟩)
          · exact ⟨hq1, Or.inl (by omega)⟩
          · exact ⟨hq1, Or.inr (by omega)⟩
      rw [hS, Finset.sum_pair hne]
      simp only [affineTest2, p_lo, p_hi]
      have hsub : ((v.val - 1 : ℕ) : ℝ) = (v.val : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hsub]
      push_cast
      field_simp [hNpos]
      ring

private lemma neumannLaplacian_affineTest1_eval (N : ℕ) (u v : Fin (N + 2)) :
    neumannLaplacian (affineTest1 (N + 2)) (u, v) =
      if u = 0 then -(1 / ((N + 2 : ℕ) : ℝ))
      else if u = Fin.last (N + 1) then 1 / ((N + 2 : ℕ) : ℝ)
      else 0 := by
  have hswap : neumannLaplacian (affineTest1 (N + 2)) (u, v) =
      neumannLaplacian (affineTest2 (N + 2)) (v, u) := by
    unfold neumannLaplacian
    refine Finset.sum_bij (fun q _ => (q.2, q.1)) ?_ ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gridAdjBool,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq ⊢
      rcases hq with h | h
      · exact Or.inr ⟨h.2, h.1⟩
      · exact Or.inl ⟨h.2, h.1⟩
    · intro q₁ _ q₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      refine ⟨(q.2, q.1), ?_, by simp⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, gridAdjBool,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq ⊢
      rcases hq with h | h
      · exact Or.inr ⟨h.2, h.1⟩
      · exact Or.inl ⟨h.2, h.1⟩
    · intro q _
      simp [affineTest1, affineTest2]
  rw [hswap]
  exact neumannLaplacian_affineTest2_eval N v u

private lemma laplacian_telescoping_and_energy (N : ℕ) (h : Fin (N + 2) × Fin (N + 2) → ℝ) :
    ((N + 2 : ℕ) : ℝ) * gridInner h (neumannLaplacian (affineTest2 (N + 2))) =
      ∑ u : Fin (N + 2), (h (u, Fin.last (N + 1)) - h (u, 0)) ∧
    gridInner (neumannLaplacian (affineTest1 (N + 2))) (affineTest1 (N + 2)) =
      1 - 1 / ((N + 2 : ℕ) : ℝ) := by
  have hNpos : ((N + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h0neL : (0 : Fin (N + 2)) ≠ Fin.last (N + 1) := by
    intro h0
    have := congrArg Fin.val h0
    simp [Fin.val_last] at this
  constructor
  · unfold gridInner
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have hrow : ∑ v : Fin (N + 2), h (u, v) * neumannLaplacian (affineTest2 (N + 2)) (u, v) =
        (h (u, Fin.last (N + 1)) - h (u, 0)) / ((N + 2 : ℕ) : ℝ) := by
      have hterm : ∀ v : Fin (N + 2),
          h (u, v) * neumannLaplacian (affineTest2 (N + 2)) (u, v) =
            (if v = 0 then -(h (u, 0) / ((N + 2 : ℕ) : ℝ)) else 0) +
            (if v = Fin.last (N + 1) then h (u, Fin.last (N + 1)) / ((N + 2 : ℕ) : ℝ) else 0) := by
        intro v
        rw [neumannLaplacian_affineTest2_eval]
        by_cases hv0 : v = 0
        · subst hv0
          simp [h0neL, div_eq_mul_inv]
        · by_cases hvL : v = Fin.last (N + 1)
          · subst hvL
            simp [hv0, div_eq_mul_inv]
          · simp [hv0, hvL]
      simp_rw [hterm]
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      ring
    rw [hrow]
    field_simp [hNpos]
  · unfold gridInner
    rw [Fintype.sum_prod_type]
    have hinner : ∀ u : Fin (N + 2),
        ∑ v : Fin (N + 2),
          neumannLaplacian (affineTest1 (N + 2)) (u, v) * affineTest1 (N + 2) (u, v) =
          if u = Fin.last (N + 1) then ((N + 1 : ℕ) : ℝ) / ((N + 2 : ℕ) : ℝ) else 0 := by
      intro u
      have hterm : ∀ v : Fin (N + 2),
          neumannLaplacian (affineTest1 (N + 2)) (u, v) * affineTest1 (N + 2) (u, v) =
            if u = Fin.last (N + 1) then ((N + 1 : ℕ) : ℝ) / (((N + 2 : ℕ) : ℝ) ^ 2) else 0 := by
        intro v
        rw [neumannLaplacian_affineTest1_eval]
        by_cases hu0 : u = 0
        · subst hu0
          simp [h0neL, affineTest1]
        · by_cases huL : u = Fin.last (N + 1)
          · subst huL
            simp only [hu0, ↓reduceIte, affineTest1, Fin.val_last]
            field_simp [hNpos]
          · simp [hu0, huL]
      simp_rw [hterm]
      by_cases huL : u = Fin.last (N + 1)
      · subst huL
        simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hNpos]
      · simp [huL]
    simp_rw [hinner]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    push_cast
    field_simp [hNpos]
    ring

/-! ### 2. Finite-Volume Fourier Second-Derivative Duality -/

private lemma fourier_second_deriv_duality (N : ℕ) (S : Finset ℤ) (w : ℤ → ℝ) (hN : 1 ≤ N)
    (hsum : ∑ k ∈ S, w k = 1) :
    let Z : ℝ → ℝ := fun α => ∑ k ∈ S, w k * Real.cos (α * (k : ℝ))
    HasDerivAt (fun α => deriv (fun t => -((N : ℝ) ^ 2)⁻¹ * Real.log (Z t)) α)
      (∑ k ∈ S, w k * ((k : ℝ) / (N : ℝ)) ^ 2) 0 := by
  intro Z
  let Z' : ℝ → ℝ := fun α => ∑ k ∈ S, w k * (-Real.sin (α * (k : ℝ)) * (k : ℝ))
  let Z'' : ℝ → ℝ := fun α => ∑ k ∈ S, w k * (-Real.cos (α * (k : ℝ)) * (k : ℝ) ^ 2)
  have hZ_deriv : ∀ α : ℝ, HasDerivAt Z (Z' α) α := by
    intro α
    have hterm : ∀ k ∈ S,
        HasDerivAt (fun t : ℝ => w k * Real.cos (t * (k : ℝ)))
          (w k * (-Real.sin (α * (k : ℝ)) * (k : ℝ))) α := by
      intro k _
      have hlin : HasDerivAt (fun t : ℝ => t * (k : ℝ)) (k : ℝ) α := by
        simpa using (hasDerivAt_id α).mul_const (k : ℝ)
      exact (Real.hasDerivAt_cos (α * (k : ℝ)) |>.comp α hlin).const_mul (w k)
    simpa [Z, Z'] using HasDerivAt.fun_sum hterm
  have hZ'_deriv : ∀ α : ℝ, HasDerivAt Z' (Z'' α) α := by
    intro α
    have hterm : ∀ k ∈ S,
        HasDerivAt (fun t : ℝ => w k * (-Real.sin (t * (k : ℝ)) * (k : ℝ)))
          (w k * (-Real.cos (α * (k : ℝ)) * (k : ℝ) ^ 2)) α := by
      intro k _
      have hlin : HasDerivAt (fun t : ℝ => t * (k : ℝ)) (k : ℝ) α := by
        simpa using (hasDerivAt_id α).mul_const (k : ℝ)
      have hsin : HasDerivAt (fun t : ℝ => Real.sin (t * (k : ℝ)))
          (Real.cos (α * (k : ℝ)) * (k : ℝ)) α := by
        simpa [Function.comp_def] using (Real.hasDerivAt_sin (α * (k : ℝ))).comp α hlin
      have h1 := ((hsin.neg).mul_const (k : ℝ)).const_mul (w k)
      convert h1 using 1
      ring
    simpa [Z', Z''] using HasDerivAt.fun_sum hterm
  have hZ0 : Z 0 = 1 := by
    simp [Z, hsum]
  have hZ'0 : Z' 0 = 0 := by
    simp [Z']
  have hZ''0 : Z'' 0 = -(∑ k ∈ S, w k * (k : ℝ) ^ 2) := by
    simp only [Z'', zero_mul, Real.cos_zero, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  have hZ_cont : Continuous Z := continuous_iff_continuousAt.mpr (fun α => (hZ_deriv α).continuousAt)
  have hZ_ne_nhds : ∀ᶠ α in nhds (0 : ℝ), Z α ≠ 0 := by
    have hpos : ∀ᶠ α in nhds (0 : ℝ), (0 : ℝ) < Z α :=
      hZ_cont.continuousAt.eventually (Ioi_mem_nhds (by linarith : (0 : ℝ) < Z 0))
    exact hpos.mono (fun α hα => hα.ne')
  have hderiv_eq : (fun α => deriv (fun t => -((N : ℝ) ^ 2)⁻¹ * Real.log (Z t)) α) =ᶠ[nhds 0]
      (fun α => -((N : ℝ) ^ 2)⁻¹ * (Z' α / Z α)) := by
    filter_upwards [hZ_ne_nhds] with α hα
    have hlog : HasDerivAt (fun t => Real.log (Z t)) (Z' α / Z α) α :=
      (hZ_deriv α).log hα
    exact (hlog.const_mul (-((N : ℝ) ^ 2)⁻¹)).deriv
  have hdiv : HasDerivAt (fun α => -((N : ℝ) ^ 2)⁻¹ * (Z' α / Z α))
      (-((N : ℝ) ^ 2)⁻¹ * ((Z'' 0 * Z 0 - Z' 0 * Z' 0) / (Z 0) ^ 2)) 0 :=
    ((hZ'_deriv 0).div (hZ_deriv 0) (by rw [hZ0]; norm_num)).const_mul (-((N : ℝ) ^ 2)⁻¹)
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval : -((N : ℝ) ^ 2)⁻¹ * ((Z'' 0 * Z 0 - Z' 0 * Z' 0) / (Z 0) ^ 2) =
      ∑ k ∈ S, w k * ((k : ℝ) / (N : ℝ)) ^ 2 := by
    rw [hZ0, hZ'0, hZ''0]
    have h1 : -((N : ℝ) ^ 2)⁻¹ * ((-(∑ k ∈ S, w k * (k : ℝ) ^ 2) * 1 - 0 * 0) / 1 ^ 2) =
        ((N : ℝ) ^ 2)⁻¹ * ∑ k ∈ S, w k * (k : ℝ) ^ 2 := by ring
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    field_simp [hN_ne]
  rw [hval] at hdiv
  exact hdiv.congr_of_eventuallyEq hderiv_eq

/-! ### 3. Integrated Strict-Increase Inequality -/

private lemma integrated_strict_increase (b_c : ℝ) (a_N : ℕ → ℝ → ℝ) (a : ℝ → ℝ)
    (hb_c : 0 < b_c) (ha_pos : ∀ b, b_c ≤ b → 0 < a b)
    (ha_cont : ContinuousWithinAt a (Set.Ici b_c) b_c)
    (ha_lim : ∀ b, b_c < b → Tendsto (fun N : ℕ => a_N N b) atTop (nhds (a b)))
    (ha_deriv : ∀ N, 2 ≤ N → ∀ b, b_c < b →
      ∃ d : ℝ, HasDerivAt (a_N N) d b ∧ 0 < a_N N b ∧
        a_N N b ^ 2 / (4 * Real.pi ^ 2 * b ^ 2 * (1 - 1 / (N : ℝ))) ≤ d)
    (b₁ b₂ : ℝ) (hb₁ : b_c ≤ b₁) (hb₁₂ : b₁ < b₂) :
    (a b₁ / (4 * Real.pi ^ 2))⁻¹ - (a b₂ / (4 * Real.pi ^ 2))⁻¹ ≥ b₁⁻¹ - b₂⁻¹ := by
  have hpi_pos : 0 < 4 * Real.pi ^ 2 := by positivity
  -- First prove the inequality for any `b_c < x < y`.
  have hstrict : ∀ x y, b_c < x → x < y →
      (a x / (4 * Real.pi ^ 2))⁻¹ - (a y / (4 * Real.pi ^ 2))⁻¹ ≥ x⁻¹ - y⁻¹ := by
    intro x y hx hxy
    have hN_ineq : ∀ N : ℕ, 2 ≤ N →
        (a_N N x / (4 * Real.pi ^ 2))⁻¹ - (a_N N y / (4 * Real.pi ^ 2))⁻¹ ≥
          (x⁻¹ - y⁻¹) / (1 - 1 / (N : ℝ)) := by
      intro N hN
      have h1N_pos : 0 < 1 - 1 / (N : ℝ) := by
        have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
        have hinv : 1 / (N : ℝ) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
        linarith
      let f : ℝ → ℝ := fun b =>
        -((a_N N b / (4 * Real.pi ^ 2))⁻¹) + b⁻¹ / (1 - 1 / (N : ℝ))
      have hf_deriv : ∀ b ∈ Set.Icc x y, ∃ df : ℝ, HasDerivWithinAt f df (Set.Icc x y) b ∧ 0 ≤ df := by
        intro b hb
        have hb_gt : b_c < b := lt_of_lt_of_le hx hb.1
        have hb_pos : 0 < b := lt_trans hb_c hb_gt
        rcases ha_deriv N hN b hb_gt with ⟨d, hd, haN_pos, hd_ge⟩
        have h1 : HasDerivAt (fun t => a_N N t / (4 * Real.pi ^ 2)) (d / (4 * Real.pi ^ 2)) b :=
          hd.div_const (4 * Real.pi ^ 2)
        have h2 : HasDerivAt (fun t => -((a_N N t / (4 * Real.pi ^ 2))⁻¹))
            ((d / (4 * Real.pi ^ 2)) / (a_N N b / (4 * Real.pi ^ 2)) ^ 2) b := by
          have hinv := (h1.inv (div_pos haN_pos hpi_pos).ne').neg
          convert hinv using 1
          ring
        have h3 : HasDerivAt (fun t => t⁻¹ / (1 - 1 / (N : ℝ)))
            (-(b ^ 2)⁻¹ / (1 - 1 / (N : ℝ))) b :=
          (hasDerivAt_inv hb_pos.ne').div_const (1 - 1 / (N : ℝ))
        refine ⟨(d / (4 * Real.pi ^ 2)) / (a_N N b / (4 * Real.pi ^ 2)) ^ 2 +
            (-(b ^ 2)⁻¹ / (1 - 1 / (N : ℝ))), (h2.add h3).hasDerivWithinAt, ?_⟩
        have hsimp : (d / (4 * Real.pi ^ 2)) / (a_N N b / (4 * Real.pi ^ 2)) ^ 2 =
            4 * Real.pi ^ 2 * d / (a_N N b) ^ 2 := by
          field_simp [hpi_pos.ne', haN_pos.ne']
        rw [hsimp]
        have hbound : 1 / (b ^ 2 * (1 - 1 / (N : ℝ))) ≤ 4 * Real.pi ^ 2 * d / (a_N N b) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hmul := mul_le_mul_of_nonneg_left hd_ge (show 0 ≤ 4 * Real.pi ^ 2 * b ^ 2 * (1 - 1 / (N : ℝ)) by positivity)
          have hcancel : 4 * Real.pi ^ 2 * b ^ 2 * (1 - 1 / (N : ℝ)) *
              (a_N N b ^ 2 / (4 * Real.pi ^ 2 * b ^ 2 * (1 - 1 / (N : ℝ)))) = a_N N b ^ 2 :=
            mul_div_cancel₀ _ (by positivity)
          rw [hcancel] at hmul
          linarith
        have hneg : -(b ^ 2)⁻¹ / (1 - 1 / (N : ℝ)) = -(1 / (b ^ 2 * (1 - 1 / (N : ℝ)))) := by
          field_simp [hb_pos.ne', h1N_pos.ne']
        linarith
      have hcont : ContinuousOn f (Set.Icc x y) := by
        intro b hb
        rcases hf_deriv b hb with ⟨df, hdf, _⟩
        exact hdf.continuousWithinAt
      have hmono : MonotoneOn f (Set.Icc x y) :=
        monotoneOn_of_deriv_nonneg (convex_Icc x y) hcont
          (fun b hb => by
            rcases hf_deriv b (interior_subset hb) with ⟨df, hdf, _⟩
            exact (hdf.differentiableWithinAt).mono interior_subset)
          (fun b hb => by
            rcases hf_deriv b (interior_subset hb) with ⟨df, hdf, hdf_nn⟩
            have hopen : Set.Icc x y ∈ nhds b := by
              rw [interior_Icc] at hb
              exact Icc_mem_nhds hb.1 hb.2
            have hda : HasDerivAt f df b := hdf.hasDerivAt hopen
            rw [hda.deriv]
            exact hdf_nn)
      have hle := hmono (Set.left_mem_Icc.mpr hxy.le) (Set.right_mem_Icc.mpr hxy.le) hxy.le
      simp only [f] at hle
      have : (x⁻¹ - y⁻¹) / (1 - 1 / (N : ℝ)) = x⁻¹ / (1 - 1 / (N : ℝ)) - y⁻¹ / (1 - 1 / (N : ℝ)) := by
        ring
      linarith
    have hax_pos : 0 < a x / (4 * Real.pi ^ 2) := div_pos (ha_pos x hx.le) hpi_pos
    have hay_pos : 0 < a y / (4 * Real.pi ^ 2) := div_pos (ha_pos y (le_trans hx.le hxy.le)) hpi_pos
    have hL : Tendsto (fun N : ℕ => (a_N N x / (4 * Real.pi ^ 2))⁻¹ - (a_N N y / (4 * Real.pi ^ 2))⁻¹)
        atTop (nhds ((a x / (4 * Real.pi ^ 2))⁻¹ - (a y / (4 * Real.pi ^ 2))⁻¹)) :=
      (((ha_lim x hx).div_const (4 * Real.pi ^ 2)).inv₀ hax_pos.ne').sub
        (((ha_lim y (lt_trans hx hxy)).div_const (4 * Real.pi ^ 2)).inv₀ hay_pos.ne')
    have hR : Tendsto (fun N : ℕ => (x⁻¹ - y⁻¹) / (1 - 1 / (N : ℝ)))
        atTop (nhds (x⁻¹ - y⁻¹)) := by
      have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (nhds 0) := by
        simpa [one_div, Function.comp_def] using
          tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h1N : Tendsto (fun N : ℕ => (1 : ℝ) - 1 / (N : ℝ)) atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      have hdiv := (tendsto_const_nhds (x := x⁻¹ - y⁻¹)).div h1N one_ne_zero
      rw [div_one] at hdiv
      exact hdiv.congr (fun _ => rfl)
    exact le_of_tendsto_of_tendsto hR hL ((eventually_ge_atTop 2).mono fun N hN => hN_ineq N hN)
  by_cases hlt : b_c < b₁
  · exact hstrict b₁ b₂ hlt hb₁₂
  · have hb1_eq : b₁ = b_c := le_antisymm (not_lt.mp hlt) hb₁
    subst b₁
    have hseq : ∀ n : ℕ, b_c < b_c + (b₂ - b_c) / ((n + 2 : ℕ) : ℝ) ∧
        b_c + (b₂ - b_c) / ((n + 2 : ℕ) : ℝ) < b₂ := by
      intro n
      have hden : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ n + 2 by omega)
      have hpos : 0 < b₂ - b_c := sub_pos.mpr hb₁₂
      constructor
      · linarith [div_pos hpos (show (0 : ℝ) < ((n + 2 : ℕ) : ℝ) by linarith)]
      · have : (b₂ - b_c) / ((n + 2 : ℕ) : ℝ) < b₂ - b_c := by
          rw [div_lt_iff₀ (by linarith)]
          nlinarith
        linarith
    let x : ℕ → ℝ := fun n => b_c + (b₂ - b_c) / ((n + 2 : ℕ) : ℝ)
    have hx_lim : Tendsto x atTop (nhdsWithin b_c (Set.Ici b_c)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall (fun n => (hseq n).1.le)⟩
      have h0 : Tendsto (fun n : ℕ => (b₂ - b_c) / ((n + 2 : ℕ) : ℝ)) atTop (nhds 0) := by
        simpa [div_eq_mul_inv, mul_zero] using
          (tendsto_const_nhds (x := b₂ - b_c)).mul
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)))
      simpa [x] using tendsto_const_nhds.add h0
    have hax : Tendsto (fun n => a (x n)) atTop (nhds (a b_c)) := ha_cont.tendsto.comp hx_lim
    have hL : Tendsto (fun n => (a (x n) / (4 * Real.pi ^ 2))⁻¹ - (a b₂ / (4 * Real.pi ^ 2))⁻¹)
        atTop (nhds ((a b_c / (4 * Real.pi ^ 2))⁻¹ - (a b₂ / (4 * Real.pi ^ 2))⁻¹)) :=
      ((hax.div_const (4 * Real.pi ^ 2)).inv₀ (div_pos (ha_pos b_c le_rfl) hpi_pos).ne').sub
        tendsto_const_nhds
    have hR : Tendsto (fun n => (x n)⁻¹ - b₂⁻¹) atTop (nhds (b_c⁻¹ - b₂⁻¹)) :=
      ((hx_lim.mono_right nhdsWithin_le_nhds).inv₀ hb_c.ne').sub tendsto_const_nhds
    exact le_of_tendsto_of_tendsto' hR hL (fun n => hstrict (x n) b₂ (hseq n).1 (hseq n).2)

/-! ### 4. Cutting-Comparison Upper Semicontinuity and Right-Continuity -/

private lemma cutting_upper_semicontinuous_and_right_cont (a_m : ℕ → ℝ → ℝ) (a : ℝ → ℝ)
    (ha_nn : ∀ b, 0 < b → 0 ≤ a b) (ha_mono : MonotoneOn a (Set.Ioi 0))
    (_ham_nn : ∀ m b, 0 < b → 0 ≤ a_m m b)
    (ham_cont : ∀ m, ContinuousOn (a_m m) (Set.Ioi 0))
    (ha_cut : ∀ B, 0 < B → ∃ C_cut : ℝ, 0 ≤ C_cut ∧
      ∀ b, 0 < b → b ≤ B →
        Real.sqrt (a b) = ⨅ m : ℕ, (Real.sqrt (a_m m b) + C_cut / Real.sqrt ((m + 2 : ℕ) : ℝ))) :
    UpperSemicontinuousOn a (Set.Ioi 0) ∧
    ∀ b, 0 < b → ContinuousWithinAt a (Set.Ici b) b := by
  have husc : UpperSemicontinuousOn a (Set.Ioi 0) := by
    intro b₀ hb₀ y hy
    have hb₀_pos : 0 < b₀ := hb₀
    rcases ha_cut (b₀ + 1) (by linarith) with ⟨C_cut, hC_nn, hcut⟩
    have hy_pos : 0 < y := lt_of_le_of_lt (ha_nn b₀ hb₀_pos) hy
    have hsq_lt : Real.sqrt (a b₀) < Real.sqrt y := Real.sqrt_lt_sqrt (ha_nn b₀ hb₀_pos) hy
    rw [hcut b₀ hb₀_pos (by linarith)] at hsq_lt
    have hbdd : BddBelow (Set.range (fun m : ℕ =>
        Real.sqrt (a_m m b₀) + C_cut / Real.sqrt ((m + 2 : ℕ) : ℝ))) :=
      ⟨0, by rintro _ ⟨m, rfl⟩; positivity⟩
    rcases (ciInf_lt_iff hbdd).mp hsq_lt with ⟨m, hm⟩
    let fm : ℝ → ℝ := fun b => Real.sqrt (a_m m b) + C_cut / Real.sqrt ((m + 2 : ℕ) : ℝ)
    have hfm_cont : ContinuousAt fm b₀ := by
      have hcm : ContinuousAt (a_m m) b₀ :=
        (ham_cont m b₀ hb₀_pos).continuousAt (Ioi_mem_nhds hb₀_pos)
      exact (Real.continuous_sqrt.continuousAt.comp hcm).add continuousAt_const
    have hfm_lt : ∀ᶠ b in nhds b₀, fm b < Real.sqrt y :=
      hfm_cont.eventually (Iio_mem_nhds hm)
    have hbox : ∀ᶠ b in nhds b₀, 0 < b ∧ b ≤ b₀ + 1 :=
      Filter.Eventually.and (Ioi_mem_nhds hb₀_pos) (Iic_mem_nhds (by linarith))
    filter_upwards [nhdsWithin_le_nhds hfm_lt, nhdsWithin_le_nhds hbox] with b hfb ⟨hb_pos, hb_le⟩
    have hbdd_b : BddBelow (Set.range (fun k : ℕ =>
        Real.sqrt (a_m k b) + C_cut / Real.sqrt ((k + 2 : ℕ) : ℝ))) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩
    have hsq_le : Real.sqrt (a b) ≤ fm b := by
      rw [hcut b hb_pos hb_le]
      exact ciInf_le hbdd_b m
    have hsq_b_lt : Real.sqrt (a b) < Real.sqrt y := lt_of_le_of_lt hsq_le hfb
    have hsq_sq : Real.sqrt (a b) ^ 2 < Real.sqrt y ^ 2 :=
      sq_lt_sq' (by linarith [Real.sqrt_nonneg (a b), Real.sqrt_nonneg y]) hsq_b_lt
    rwa [Real.sq_sqrt (ha_nn b hb_pos), Real.sq_sqrt hy_pos.le] at hsq_sq
  refine ⟨husc, fun b₀ hb₀ => ?_⟩
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hlt : a b₀ < a b₀ + ε := by linarith
  have hev := husc b₀ hb₀ (a b₀ + ε) hlt
  rw [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds hb₀), Metric.eventually_nhds_iff] at hev
  rcases hev with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun b hb hdist => ?_⟩
  have hb_pos : 0 < b := lt_of_lt_of_le hb₀ hb
  have hle : a b₀ ≤ a b := ha_mono hb₀ hb_pos hb
  have hup : a b < a b₀ + ε := hball hdist
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-! ### 5. Target 1 Headline Assembly -/

/-- **Target 1 (Section 2 Lemma 2.1, Corollary 2.2, Section 7 Eq. 7.2 — Unconditional):**
Assembles discrete Neumann Laplacian telescoping and Green energy on `B_N`, finite-volume Fourier
second-derivative duality, integrated strict increase `Υ(b₁)⁻¹ - Υ(b₂)⁻¹ ≥ b₁⁻¹ - b₂⁻¹`,
cutting-comparison upper semicontinuity & right-continuity, and Villain coupling rescaling. -/
public theorem target1_dirichlet_duality_and_basic_upsilon :
    (∀ (N : ℕ) (h : Fin (N + 2) × Fin (N + 2) → ℝ),
      ((N + 2 : ℕ) : ℝ) * gridInner h (neumannLaplacian (affineTest2 (N + 2))) =
        ∑ u : Fin (N + 2), (h (u, Fin.last (N + 1)) - h (u, 0)) ∧
      gridInner (neumannLaplacian (affineTest1 (N + 2))) (affineTest1 (N + 2)) =
        1 - 1 / ((N + 2 : ℕ) : ℝ)) ∧
    (∀ (N : ℕ) (S : Finset ℤ) (w : ℤ → ℝ), 1 ≤ N →
      (∀ k ∈ S, -k ∈ S ∧ w (-k) = w k) →
      ∑ k ∈ S, w k = 1 →
      let Z : ℝ → ℝ := fun α => ∑ k ∈ S, w k * Real.cos (α * (k : ℝ))
      HasDerivAt (fun α => deriv (fun t => -((N : ℝ) ^ 2)⁻¹ * Real.log (Z t)) α)
        (∑ k ∈ S, w k * ((k : ℝ) / (N : ℝ)) ^ 2) 0) ∧
    (∀ (b_c : ℝ) (a_N : ℕ → ℝ → ℝ) (a : ℝ → ℝ), 0 < b_c →
      (∀ b, b_c ≤ b → 0 < a b) →
      ContinuousWithinAt a (Set.Ici b_c) b_c →
      (∀ b, b_c < b → Filter.Tendsto (fun N : ℕ => a_N N b) Filter.atTop (nhds (a b))) →
      (∀ N, 2 ≤ N → ∀ b, b_c < b →
        ∃ d : ℝ, HasDerivAt (a_N N) d b ∧ 0 < a_N N b ∧
          a_N N b ^ 2 / (4 * Real.pi ^ 2 * b ^ 2 * (1 - 1 / (N : ℝ))) ≤ d) →
      ∀ b₁ b₂, b_c ≤ b₁ → b₁ < b₂ →
        (a b₁ / (4 * Real.pi ^ 2))⁻¹ - (a b₂ / (4 * Real.pi ^ 2))⁻¹ ≥ b₁⁻¹ - b₂⁻¹) ∧
    (∀ (a_m : ℕ → ℝ → ℝ) (a : ℝ → ℝ),
      (∀ b, 0 < b → 0 ≤ a b) →
      MonotoneOn a (Set.Ioi 0) →
      (∀ m b, 0 < b → 0 ≤ a_m m b) →
      (∀ m, ContinuousOn (a_m m) (Set.Ioi 0)) →
      (∀ B, 0 < B → ∃ C_cut : ℝ, 0 ≤ C_cut ∧
        ∀ b, 0 < b → b ≤ B →
          Real.sqrt (a b) = ⨅ m : ℕ, (Real.sqrt (a_m m b) + C_cut / Real.sqrt ((m + 2 : ℕ) : ℝ))) →
      UpperSemicontinuousOn a (Set.Ioi 0) ∧
      ∀ b, 0 < b → ContinuousWithinAt a (Set.Ici b) b) ∧
    (∀ (b_c_Vil : ℝ) (a_DG : ℝ → ℝ), 0 < b_c_Vil →
      (∀ κ₁ κ₂, 4 * Real.pi ^ 2 * b_c_Vil ≤ κ₁ → κ₁ < κ₂ →
        0 < a_DG κ₁ ∧ 0 < a_DG κ₂ ∧ (a_DG κ₁)⁻¹ - (a_DG κ₂)⁻¹ ≥ κ₁⁻¹ - κ₂⁻¹) →
      ∀ b₁ b₂, b_c_Vil ≤ b₁ → b₁ < b₂ →
        (a_DG (4 * Real.pi ^ 2 * b₁) / (4 * Real.pi ^ 2))⁻¹ -
          (a_DG (4 * Real.pi ^ 2 * b₂) / (4 * Real.pi ^ 2))⁻¹ ≥ b₁⁻¹ - b₂⁻¹) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact laplacian_telescoping_and_energy
  · intro N S w hN _ hsum
    exact fourier_second_deriv_duality N S w hN hsum
  · exact integrated_strict_increase
  · exact cutting_upper_semicontinuous_and_right_cont
  · intro b_c_Vil a_DG hb_c hDG b₁ b₂ hb₁ hb₁₂
    have hpi : 0 < 4 * Real.pi ^ 2 := by positivity
    have hκ₁ : 4 * Real.pi ^ 2 * b_c_Vil ≤ 4 * Real.pi ^ 2 * b₁ :=
      mul_le_mul_of_nonneg_left hb₁ hpi.le
    have hκ₁₂ : 4 * Real.pi ^ 2 * b₁ < 4 * Real.pi ^ 2 * b₂ :=
      mul_lt_mul_of_pos_left hb₁₂ hpi
    have hinv := (hDG (4 * Real.pi ^ 2 * b₁) (4 * Real.pi ^ 2 * b₂) hκ₁ hκ₁₂).2.2
    have hmul := mul_le_mul_of_nonneg_left hinv hpi.le
    have hb₁_pos : 0 < b₁ := lt_of_lt_of_le hb_c hb₁
    have hb₂_pos : 0 < b₂ := lt_trans hb₁_pos hb₁₂
    have ha₁_pos : 0 < a_DG (4 * Real.pi ^ 2 * b₁) :=
      (hDG (4 * Real.pi ^ 2 * b₁) (4 * Real.pi ^ 2 * b₂) hκ₁ hκ₁₂).1
    have ha₂_pos : 0 < a_DG (4 * Real.pi ^ 2 * b₂) :=
      (hDG (4 * Real.pi ^ 2 * b₁) (4 * Real.pi ^ 2 * b₂) hκ₁ hκ₁₂).2.1
    have hL : 4 * Real.pi ^ 2 * ((a_DG (4 * Real.pi ^ 2 * b₁))⁻¹ - (a_DG (4 * Real.pi ^ 2 * b₂))⁻¹) =
        (a_DG (4 * Real.pi ^ 2 * b₁) / (4 * Real.pi ^ 2))⁻¹ -
          (a_DG (4 * Real.pi ^ 2 * b₂) / (4 * Real.pi ^ 2))⁻¹ := by
      field_simp [hpi.ne', ha₁_pos.ne', ha₂_pos.ne']
    have hR : 4 * Real.pi ^ 2 * ((4 * Real.pi ^ 2 * b₁)⁻¹ - (4 * Real.pi ^ 2 * b₂)⁻¹) =
        b₁⁻¹ - b₂⁻¹ := by
      field_simp [hpi.ne', hb₁_pos.ne', hb₂_pos.ne']
    linarith

end NelsonKosterlitzXY
