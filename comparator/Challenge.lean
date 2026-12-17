-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import NelsonKosterlitzXY.Core

/-!
# Frozen Statement Challenge for `NelsonKosterlitzXY`

Exact theorem statements (`theorem ... := by sorry`) for all 10 headline targets
checked by Lake Comparator (`comparator.json`) for
*The Nelson--Kosterlitz (1977) Universal Jump Equals $2/\pi$ in Two-Dimensional XY and Villain Models*.

- **Targets 1--4 and 6--9** are standalone unconditional Lean 4 + Mathlib theorems proving the
  paper's structural mechanisms across Sections 2--7 (discrete Neumann Laplacian telescoping and
  Green energy, finite-volume Fourier second-derivative duality, integrated strict increase and
  right-continuity, exact hyperbolic RG ODE and small-weighted Lyapunov tail contraction,
  shrinking-window contraction, zero-`O(u²)` variance readout, `A_XY * C_NK = 1`, spin-exponent
  cusp, one-row gapped decay, balanced Cauchy-window `C¹` regularity, modified Bessel power-series
  bounds, McBryan--Spencer and Villain contour-shift MGF bounds, constant-flow optimization, exact
  Jacobi theta Poisson summation and Prokof'ev--Svistunov--Hasenbusch formula with certified square-torus
  jump `0.636508 < Υ_1^tw(2/π) < 0.636509`, two-stage patch-loss and confined restoration identities,
  tightness-plus-ratio winding-law convergence, Villain critical `2 × 2` matrix proof of
  `P_DG ∈ (0, ∞)`, and full-integer power-law / normalization / stiffness-uniqueness asymptotics).
- **Targets 5 and 10** prove end-to-end quantitative reductions for Theorems 1.1--1.5 from
  structured intermediate paper interfaces (`NKXYModelInput` and `TorusAndLowTempInput`, both
  witnessed as inhabited in `NelsonKosterlitzXY/ConsistencyWitnesses.lean`).
-/

@[expose] public section

namespace NelsonKosterlitzXY

open scoped BigOperators Topology

/-! ### Target 1 — Finite-Volume Dirichlet Duality, Integrated Strict Increase, and Right-Continuity (Unconditional) -/

/-- **Target 1 (Section 2 Lemma 2.1, Corollary 2.2, Section 7 Eq. 7.2 — Unconditional):**
1. Exact discrete Neumann Laplacian telescoping on `B_N` (`N ≥ 2`):
   `N * ⟨h, A_{B_N} g̃_N⟩ = ∑_{u₁ < N} (h(u₁, N - 1) - h(u₁, 0))` and Green energy
   `⟨A_{B_N} g_N, g_N⟩ = 1 - 1 / N` (Lemma 2.1, Corollary 2.2(3));
2. Finite-volume Fourier second-derivative duality: for any finite symmetric normalized weight
   `w : ℤ → ℝ` on `S : Finset ℤ` (`w(-k) = w(k)`, `∑_{k ∈ S} w(k) = 1`), the second derivative of
   `-N⁻² log(∑_{k ∈ S} w(k) cos(α k))` at `α = 0` equals `∑_{k ∈ S} w(k) (k / N)²` (Lemma 2.1);
3. Integrated strict-increase inequality: from positive differentiable `a_N(b) → a(b) = 4π² Υ(b) > 0`
   satisfying `a_N'(b) ≥ a_N(b)² / (4π² b² (1 - 1/N))` on `(b_c, ∞)` and right-continuity at `b_c`,
   derives `Υ(b₁)⁻¹ - Υ(b₂)⁻¹ ≥ b₁⁻¹ - b₂⁻¹ > 0` for all `b_c ≤ b₁ < b₂` (Corollary 2.2(3), Eq. 2.3);
4. Cutting-comparison upper semicontinuity & right-continuity: if `a ≥ 0` is monotone on `(0, ∞)`
   and on every `(0, B]` satisfies `√(a b) = ⨅ m, (√(a_m b) + C / √(m+2))` with continuous `a_m ≥ 0`,
   then `a` is upper semicontinuous and right-continuous at every `b > 0` (Corollary 2.2(4), Eq. 2.4);
5. Villain coupling rescaling (`κ = 4π² b`, `Υ_Vil(b) = a_DG(4π² b) / (4π²)`): preserves the
   integrated strict-increase inequality `Υ_Vil(b₁)⁻¹ - Υ_Vil(b₂)⁻¹ ≥ b₁⁻¹ - b₂⁻¹` (Section 7). -/
theorem target1_dirichlet_duality_and_basic_upsilon :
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
  sorry

/-! ### Target 2 — Hyperbolic RG Flow and Small-Weighted Lyapunov Tail Contraction (Unconditional) -/

/-- **Target 2 (Section 3 Proposition 3.2(2)--(3), Eqs. 3.5--3.9 — Unconditional):**
1. Exact hyperbolic RG ODE: for every `k₀ > 0` and `w > 0`, `X(w) = k₀ coth(k₀ w)` and
   `Y(w) = k₀ csch(k₀ w)` satisfy `X'(w) = -Y(w)²`, `Y'(w) = -X(w) Y(w)`, exact invariant
   `X(w)² - Y(w)² = k₀²`, small-`w` limits `(X(w) - 1/w) / w → k₀²/3` and
   `(Y(w) - 1/w) / w → -k₀²/6` as `w → 0⁺`, and large-`w` limits `X(w) → k₀` and `Y(w) → 0`;
2. Small-weighted Lyapunov tail contraction & `x`-drift lock (Eqs. 3.6--3.9): given `k₀ > 0`,
   `ϑ₁ ∈ (0, 1)`, `C, C₁' > 0`, `ζ₀ ∈ (0, 1/16)`, with `λ₀ := min 1 (k₀ / (80 * C₁'))`,
   any discrete trajectory `(x_j, y_j, q_j)` obeying Eqs. (3.7)--(3.8) from `j_*` with sufficiently
   small `δ > 0` and small `|y_{j_*}| / δ` preserves `M_{j+1} ≤ (1 - (3/4) k₀ δ) M_j`,
   `q_j ≤ δ^(3/2)`, and `|x_j - k₀ δ| ≤ ζ₀ k₀ δ` across `[j_*, j_1]`, and forces
   `|y_j| + q_j ≤ δ^12` whenever `(3/4) k₀ δ (j - j_*) ≥ 13 log(1/δ)`. -/
theorem target2_hyperbolic_ode_and_lyapunov_tail :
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
  sorry

/-! ### Target 3 — Shrinking-Window Contraction, Amplitude Product `A_XY * C_NK = 1`, and Exponent Cusp (Unconditional) -/

/-- **Target 3 (Sections 1, 3, 6 Lemma 3.3, Theorem 3.4, Theorem 1.2, Theorem 1.4(3) — Unconditional):**
1. All-future-stops shrinking-window contraction: if `M(r) ≥ 0`, `M(0) ≤ ρ`, `2^{-K₀} ρ ≤ η / 8`,
   and `M(r + 1) ≤ (1/2) M(r) + (5/8) η` for `r < K₀`, then `M(K₀) ≤ (11/8) η` (Eq. 3.17);
2. Zero-`O(u²)` variance readout algebra: `a' * (1 + u / (1 - u)) = a' / (1 - u)`,
   `(a' / 2) * |u₁ - u₂| ≤ |a' / (1 - u₁) - a' / (1 - u₂)|` for `|u_i| ≤ 1/4`, and
   `((8π / (1 - (k₀ / (2 log L)) √ε) - 8π) / √ε) → 4π k₀ / log L` as `ε → 0⁺`;
3. Exact cross-transition amplitude product: for `L > 1, k₀ > 0`, `massAmp L k₀ * cuspAmp L k₀ = 1`
   (Theorem 1.2, Eq. 1.5);
4. Spin-exponent cusp & universal ratio `π/8`: if `(Υ(b_c + ε) - 2/π) / √ε → C_NK` as `ε → 0⁺`,
   then `(1/4 - spinExponent (Υ (b_c + ε))) / √ε → (π / 8) * C_NK`, and if `A_XY * C_NK = 1`
   then `A_XY * ((π / 8) * C_NK) = π / 8` (Theorem 1.4(3), Eqs. 1.13--1.14). -/
theorem target3_shrinking_window_and_cusp_amplitude :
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
  sorry

/-! ### Target 4 — Gapped Exponential Decay and Balanced Cauchy-Window `C¹` Regularity (Unconditional) -/

/-- **Target 4 (Section 4 Theorem 4.2, Theorem 4.3, Eqs. 4.1--4.6 — Unconditional):**
1. One-row gapped exponential decay and torus convolution (Eqs. 4.1, 4.3): if `0 ≤ θ' < θ'' < 1`,
   `B_{j+1} ≤ θ' B_j`, `|u_{j+1} - u_j| ≤ C_g (|u_j| + B_j) B_j`, and
   `B_tor_{j+1} ≤ θ' B_tor_j + C_g (|u_j| + B_j) B_j` with small initial `|u_0|, B_0, B_tor_0`,
   then `u_∞ = lim u_j` exists and `|u_j - u_∞| + B_j + B_tor_j ≤ C_K (θ'')^j`;
2. Super-exponential telescoping of `|u_∞^(k)|`: from `|u_inf (k+1) - u_inf k| ≤ C_4 exp(-c_2 (L^k s_0)^(3/2))`
   (`L ≥ 2, s_0 ≥ 1, c_2 > 0`) and `u_inf k → 0`, proves `|u_inf k| ≤ C_K exp(-c_2 (L^k s_0)^(3/2))`;
3. Balanced Cauchy-window `C¹` regularity theorem (Theorem 4.3, Eqs. 4.5--4.6): given continuous
   `a` on `(b₁ - δ_nbhd, b₂ + δ_nbhd)` and twice-differentiable real approximants `Φ_s(·; b)` with
   `|Φ_s''| ≤ C₂ s⁴` and `|a(b') - Φ_s(b'; b)| ≤ C_* exp(-c_* s^(3/2))` on `|b' - b| ≤ (1/2) c_{R₀} s⁻²`
   along `s = L_g^k s_0` (`L_g ≥ 2, s_0 ≥ 1`), proves `∃ ψ, ContinuousOn ψ [b₁, b₂]` and
   `∀ b ∈ [b₁, b₂], HasDerivAt a (ψ b) b`;
4. Differentiating integrated strict increase (Eq. 4.4): if `Υ > 0` has derivative `Υ'` at `b > 0`
   and satisfies `Υ(b₁)⁻¹ - Υ(b₂)⁻¹ ≥ b₁⁻¹ - b₂⁻¹` on `(b_c, ∞)`, then `Υ' ≥ Υ(b)² / b² > 0`. -/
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
      d ≥ (Υ b) ^ 2 / b ^ 2 ∧ 0 < (Υ b) ^ 2 / b ^ 2) := by
  sorry

/-! ### Target 5 — Quantitative Reduction for Theorems 1.1, 1.2, 1.4(3), and 1.5(1) -/

/-- **Target 5 (End-to-End Reduction for Theorems 1.1, 1.2, 1.4(3), and 1.5(1)):**
Given `M : NKXYModelInput`, sets `Υ(b) := M.a(b) / (4π²)`, `k₀ := √(3 M.P)`,
`C_NK := cuspAmp M.L k₀`, `A_XY := massAmp M.L k₀`, `η(b) := spinExponent (Υ b)`, and
`Υ_Vil(b) := M.a_DG(4π² b) / (4π²)`, and derives via Targets 1--4 and Target 9:
1. **Theorem 1.1(1)--(2):** `Υ(b) = 0` on `(0, b_c)`, `Υ(b_c) = 2/π`, `Υ(b) ≤ b` for all `b > 0`,
   `Υ(b₁)⁻¹ - Υ(b₂)⁻¹ ≥ b₁⁻¹ - b₂⁻¹` for `b_c ≤ b₁ < b₂`, `Υ` is upper semicontinuous & right-continuous
   on `(0, ∞)`, `Υ` is `C¹` on `(b_c, ∞)` with `Υ'(b) ≥ Υ(b)² / b² > 0`, and `Υ(b) = b + O(1)` as `b → ∞`;
2. **Theorem 1.1(3) & Theorem 1.2:** `(Υ(b_c + ε) - 2/π) / √ε → C_NK > 0` as `ε → 0⁺` and `A_XY * C_NK = 1`;
3. **Theorem 1.4(3):** `η` is `C¹` and strictly decreasing on `(b_c, ∞)`, `(1/4 - η(b_c + ε)) / √ε → (π/8) C_NK`,
   and `A_XY * ((π/8) C_NK) = π/8`;
4. **Theorem 1.5(1):** `Υ_Vil = 0` on `(0, b_c_Vil)`, `Υ_Vil(b_c_Vil) = 2/π`, `Υ_Vil` is `C¹` on
   `(b_c_Vil, ∞)` with `Υ_Vil'(b) ≥ Υ_Vil(b)² / b² > 0`, `Υ_Vil(b) = b + O(e^{-c b})`, and
   `(Υ_Vil(b_c_Vil + ε) - 2/π) / √ε → 2 √(3 M.P_DG) / log M.L > 0`. -/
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
  sorry

/-! ### Target 6 — Bessel Power-Series Bound, Complex Contour-Shift MGF, and Constant-Flow Optimization (Unconditional) -/

/-- **Target 6 (Section 5 Lemma 5.1, Proposition 5.3 Eqs. 5.8--5.9, Section 7 Eq. 7.7 — Unconditional):**
1. Modified Bessel `I_k(b)`: summability, evenness `I_{-k}(b) = I_k(b)`, positivity `I_k(b) > 0`
   for `b > 0`, and `I_k(b) ≤ I_0(b) * (b/2)^|k| / |k|!` for all `k ∈ ℤ, b > 0` (Lemma 5.1);
2. McBryan--Spencer cosine contour-shift inequality:
   `(Complex.cos (θ + i x)).re = cos θ * cosh x ≤ cos θ + (cosh x - 1)` for all `θ, x ∈ ℝ`;
3. Villain quadratic contour-shift identity:
   `(-(b / 2) * (θ + i x)²).re = -(b / 2) * θ² + (b / 2) * x²` for all `θ, x, b ∈ ℝ` (Eq. 7.7);
4. XY cosh-MGF quadratic limits & uniform exponential-moment bound: along `L₁, L₂ → ∞`,
   `L₂ / L₁ → τ > 0`, `b L₁ L₂ (cosh(2 λ₀ / L₁) - 1) → 2 b τ λ₀²`,
   `b L₁ L₂ (cosh(2 λ₀ / L₂) - 1) → 2 b λ₀² / τ`, and assuming the finite-volume cosh bounds
   Eq. (5.3) yields a uniform exponential-moment bound `sup_n ∑_m exp(λ₀ (|m₁| + |m₂|)) p_n(m) ≤ C`;
5. Constant-flow optimization (Eqs. 5.8--5.9): for `a > 0, τ > 0`, the quadratic
   `-2π(τ w₁ m₁ + w₂ m₂) + (a/2) τ (w₁² + w₂²)` attains its minimum `-(2π²/a)(τ m₁² + m₂²/τ)`;
   for `a = 0` and `(m₁, m₂) ≠ (0, 0)`, it is unbounded below. -/
theorem target6_bessel_contour_mgf_and_villain_mgf :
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
        -2 * Real.pi * (τ * w₁ * (m₁ : ℝ) + w₂ * (m₂ : ℝ)) ≤ B)) := by
  sorry

/-! ### Target 7 — Exact Jacobi Theta Poisson Summation and Prokof'ev--Svistunov--Hasenbusch Jump (Unconditional) -/

/-- **Target 7 (Section 1 Theorem 1.3 Eqs. 1.8--1.10, Section 5.3 — Unconditional):**
1. Exact Jacobi theta Poisson summation: for every `σ > 0`,
   `jacobiTheta (σ²) = √(2π) * σ * ∑'_{k ∈ ℤ} exp(-2π² σ² k²)`;
2. Exact Prokof'ev--Svistunov--Hasenbusch identity (Eq. 1.9): for every `τ > 0, K > 0`,
   `twistedTorusDirect τ K = twistedTorusPoisson τ K`;
3. Recovery of Dirichlet stiffness as `τ → ∞`: for every `K > 0`,
   `Filter.Tendsto (fun τ => twistedTorusDirect τ K) Filter.atTop (nhds K)`;
4. Certified square-torus critical jump (Eq. 1.10): at `τ = 1, K = 2 / π`,
   `twistedTorusDirect 1 (2 / π) = twistedTorusPoisson 1 (2 / π)` and
   `0.636508 < twistedTorusDirect 1 (2 / π) ∧ twistedTorusDirect 1 (2 / π) < 0.636509`
   (and strictly `< 2 / π`). -/
theorem target7_jacobi_theta_poisson_and_square_torus_jump :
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
      twistedTorusDirect 1 (2 / Real.pi) < 2 / Real.pi) := by
  sorry

/-! ### Target 8 — Two-Stage Confined Restoration and Tightness-Ratio Winding Limit (Unconditional) -/

/-- **Target 8 (Section 5 Proposition 5.3 Stage 2 & Proof of Theorem 1.3 — Unconditional):**
1. Exact algebraic patch-loss and confined restoration identities (Prop. 5.3 Stage 2):
   given finite weights `Z_cut_s, Z_G1_s, Z_G1_0, K_s, K_0` with `0 < K_s ≤ d₀`, `0 < K_0 ≤ d₀`,
   verifies `L_W_s = F_cut_W_s - F_W_s * E_0[K_0 / d₀] ≥ 0` and
   `F_T_s = (F_G1_s - L_G1_s) / (1 - L_G1_0)`;
2. Iterated-limsup confined restoration transfer: if `F_G1(d, L) → E` and `L_s(d, L), L_0(d, L) → 0`
   in the iterated `lim_{d ↓ 0} limsup_{L → ∞}` sense, then `F_T(d, L) = (F_G1 - L_s) / (1 - L_0)`
   also satisfies `lim_{d ↓ 0} limsup_{L → ∞} |F_T(d, L) - E| = 0`;
3. Tightness + pointwise ratio convergence implies unique limiting law and second moment (Proof of
   Theorem 1.3): given probability laws `p_n : ℤ × ℤ → ℝ` (`p_n(m) = p_n(0,0) * r_n(m)`,
   `0 ≤ r_n(m) ≤ 1`, `r_n(0,0) = 1`), pointwise convergence `r_n(m) → r_∞(m)` (`Summable r_∞`),
   and uniform exponential moment `∑_m exp(λ₀ (|m₁| + |m₂|)) p_n(m) ≤ C_exp` (`λ₀ > 0`), proves
   `p_n(0, 0) → (∑'_m r_∞(m))⁻¹`, `p_n(m) → r_∞(m) / ∑'_m' r_∞(m')`, and
   `∑'_m m₂² p_n(m) → (∑'_m m₂² r_∞(m)) / (∑'_m r_∞(m))`;
4. Gaussian factorization of the `m₁`-sum: for `τ > 0, K > 0`,
   `(∑'_{m ∈ ℤ × ℤ} m₂² exp(-(τ m₁² + m₂²/τ) / (2 K))) / (∑'_{m ∈ ℤ × ℤ} exp(-(τ m₁² + m₂²/τ) / (2 K)))`
   equals `τ * twistedTorusDirect τ K`. -/
theorem target8_two_stage_restoration_and_winding_limit :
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
        τ * twistedTorusDirect τ K) := by
  sorry

/-! ### Target 9 — Villain Critical `2 × 2` Matrix Proof of `P_DG ∈ (0, ∞)` and Low-Temperature Asymptotics (Unconditional) -/

/-- **Target 9 (Section 6 Proposition 6.3, Section 6.3, Section 7 Eqs. 7.4--7.6 — Unconditional):**
1. Critical trajectory `1/j + O(log(2+j) / j²)` (Eq. 7.4): from `x_{j+1} = x_j - y_j² + O(j⁻³)`,
   `y_{j+1} = y_j - x_j y_j + O(j⁻³)` with `x_j, y_j > 0`, `x_j - y_j → 0`, and `y_j ≍ j⁻¹`,
   proves `|x_j - y_j| = O(j⁻²)` and `|y_j - 1/j| = O(log(2+j) / j²)`;
2. `2 × 2` matrix components for `P_DG ∈ (0, ∞)` (Eqs. 7.5--7.6):
   - Eigen-identities `A q_u = q_u`, `A q_s = -2 q_s`, `ℓ(q_u) = 1`, `ℓ(q_s) = 0`, and
     `ℓ(v + t A v) = (1 + t) ℓ(v)` for all `v ∈ ℝ²`;
   - Split-sum remainder bound: from `r_{i+1} ≤ θ₂ r_i + C i⁻¹ V_i` and `V_i ≤ α^{-(j-i)} V_j`
     (`0 ≤ θ₂ < α < 1`, `V_j → ∞`), proves `r_j = O(V_j / j)`;
   - Convergent infinite product via `∑ j⁻² log j < ∞`: from `ξ_{j+1} = (1 + 1/j + e_j) ξ_j` with
     `ξ_j > 0` and `|e_j| ≤ C log(j + 2) / j²`, proves `∃ P_DG > 0, ξ_j / j → P_DG`;
3. Full-integer power-law assembly & normalization ratio (Prop. 6.3, Eq. 6.15): from geometrically
   summable enlargement ratios along `D_s * L_s^j` (`1 ≤ D_s, 2 ≤ L_s`) and subsequence ratios along
   `n'/n → d`, proves `∃ A_mag > 0, M(n) / n^(-η/2) → A_mag` along all integers `n → ∞`,
   `C(r) / r^(-η) → c_shape A_mag²`, and `κ_n = (exp(-c₀ / (2 K)) / A_mag) * M(n) * exp(G(n) / (2 K)) → 1`;
4. One-point stiffness uniqueness (Section 6.3): if `c_b⁻¹ M(n) exp(G(n) / (2 K₁)) → 1` and
   `C_fld M(n) exp(G(n) / (2 K₂)) → 1` with `c_b, C_fld, K₁, K₂ > 0` and `G(n) → +∞`, then `K₁ = K₂`. -/
theorem target9_villain_critical_matrix_and_low_temp_asymptotics :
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
      K₁ = K₂) := by
  sorry

/-! ### Target 10 — Quantitative Reduction for Theorems 1.3, 1.4(1)--(4), and 1.5(2)--(3) -/

/-- **Target 10 (End-to-End Reduction for Theorems 1.3, 1.4(1)--(4) Normalization, and 1.5(2)--(3)):**
Given `T : TorusAndLowTempInput`, derives via Targets 6--9:
1. **Theorem 1.3 (Prokof'ev--Svistunov--Hasenbusch twisted-torus universal jump):**
   For every `b > 0, τ > 0`, and every sequence `L₁, L₂ → ∞` with `L₂ / L₁ → τ`:
   - `Υ_tw_seq → 0` when `0 < b < T.b_c`;
   - `Υ_tw_seq → twistedTorusDirect τ (T.Υ b) = twistedTorusPoisson τ (T.Υ b)` when `T.b_c ≤ b`;
   - At `b = T.b_c, τ = 1`: `0.636508 < twistedTorusDirect 1 (T.Υ T.b_c) < 0.636509`;
   - As `τ → ∞`: `twistedTorusDirect τ (T.Υ b) → T.Υ b` for every `b ≥ T.b_c`;
2. **Theorem 1.4(1), (2), (4) normalization (and Theorem 1.5(3) Villain counterpart):**
   For every `b > T.b_c`, there exist `A_mag > 0` and `B_corr > 0` such that along all integers
   `n, r → ∞`:
   - `T.M b n / n^(-η(b)/2) → A_mag`,
   - `T.C_corr b r / r^(-η(b)) → B_corr`, and
   - `κ_n(b) := (exp(-T.c₀ / (2 T.Υ b)) / A_mag) * T.M b n * exp(T.G_diag n / (2 T.Υ b)) → 1`. -/
theorem target10_torus_jump_low_temp_and_villain_assembly (T : TorusAndLowTempInput) :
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
  sorry

end NelsonKosterlitzXY
