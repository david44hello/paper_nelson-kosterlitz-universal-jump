-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Core Definitions and Structured Interfaces for `NelsonKosterlitzXY`

Shared vocabulary for
*The Nelson--Kosterlitz (1977) Universal Jump Equals $2/\pi$ in Two-Dimensional XY and Villain Models*.

## Scope Discipline
- **Targets 1--4 and 6--9** are standalone unconditional Lean 4 + Mathlib theorems proving the
  paper's structural mechanisms across Sections 2--7:
  - Target 1 (Section 2): discrete Neumann Laplacian telescoping and Green energy on `B_N`,
    finite-volume Fourier second-derivative duality, integrated strict-increase inequality
    `Υ(b₁)⁻¹ - Υ(b₂)⁻¹ ≥ b₁⁻¹ - b₂⁻¹`, cutting-comparison upper semicontinuity and
    right-continuity, and Villain coupling rescaling.
  - Target 2 (Section 3): exact hyperbolic RG ODE `(k₀ coth(k₀ w), k₀ csch(k₀ w))` with
    first integral `X² - Y² = k₀²` and small-`w` and large-`w` asymptotics, plus the small-weighted
    Lyapunov tail contraction `M_j = |y_j| + λ₀ q_j` and `x`-drift lock.
  - Target 3 (Sections 1, 3, 6): all-future-stops shrinking-window contraction, zero-`O(u²)`
    variance-readout perturbation algebra, cross-transition product `A_XY * C_NK = 1`, and the
    spin-exponent cusp `η(b) = 1/4 - (π/8) C_NK √(b - b_c) + o(√(b - b_c))` with ratio `π/8`.
  - Target 4 (Section 4): one-row gapped exponential decay and torus convolution, super-exponential
    telescoping of `|u_∞^(k)|`, and the balanced Cauchy-window `C¹` regularity theorem yielding
    `Υ'(b) ≥ Υ(b)² / b² > 0`.
  - Target 6 (Sections 5, 7): modified Bessel power-series bound `I_k(b) ≤ I_0(b) (b/2)^|k| / |k|!`,
    McBryan--Spencer cosine and Villain quadratic contour-shift inequalities, XY cosh-MGF
    quadratic limits and uniform exponential-moment tail control, and constant-flow optimization.
  - Target 7 (Sections 1, 5): exact Jacobi theta Poisson summation, the Prokof'ev--Svistunov--Hasenbusch
    twisted-torus formula, recovery `lim_{τ → ∞} Υ_τ^tw(K) = K`, and certified square-torus critical
    jump bounds `0.636508 < Υ_1^tw(2/π) < 0.636509`.
  - Target 8 (Section 5): two-stage algebraic patch-loss and confined restoration identities,
    iterated-limsup convergence, and tightness + pointwise ratio convergence to the unique
    limiting winding law and second moment.
  - Target 9 (Sections 6, 7): Villain critical `1/j + O(log j / j²)` asymptotic, `2 × 2` matrix
    components for `P_DG ∈ (0, ∞)` (eigen-identities, split-sum remainder bound, and convergent
    infinite product via `∑ j⁻² log j < ∞`), full-integer power-law assembly, normalization ratio
    `κ_n → 1`, and stiffness uniqueness `Υ = K_XY`.
- **Targets 5 and 10** are conditional quantitative reductions assembling Theorems 1.1--1.5 from
  structured thermodynamic/RG interfaces (`NKXYModelInput` and `TorusAndLowTempInput`, both
  witnessed as inhabited in `NelsonKosterlitzXY/ConsistencyWitnesses.lean`).
-/

@[expose] public section

namespace NelsonKosterlitzXY

open scoped BigOperators Topology

/-! ### 1. Section 2 Discrete Dual Square `B_N` and Combinatorial Neumann Laplacian -/

/-- Boolean nearest-neighbor adjacency on the dual square `B_N = Fin N × Fin N`. -/
public def gridAdjBool {N : ℕ} (p q : Fin N × Fin N) : Bool :=
  ((decide (p.1.val + 1 = q.1.val) || decide (q.1.val + 1 = p.1.val)) && decide (p.2 = q.2)) ||
  (decide (p.1 = q.1) && (decide (p.2.val + 1 = q.2.val) || decide (q.2.val + 1 = p.2.val)))

/-- Combinatorial Neumann graph Laplacian `(A_{B_N} f)(u) = ∑_{v ~ u} (f u - f v)` on `B_N`. -/
public def neumannLaplacian {N : ℕ} (f : Fin N × Fin N → ℝ) (p : Fin N × Fin N) : ℝ :=
  ∑ q ∈ Finset.univ.filter (fun q => gridAdjBool p q = true), (f p - f q)

/-- Standard inner product `⟨f, g⟩ = ∑_{u ∈ B_N} f(u) g(u)` on `B_N`. -/
public def gridInner {N : ℕ} (f g : Fin N × Fin N → ℝ) : ℝ :=
  ∑ p : Fin N × Fin N, f p * g p

/-- First-coordinate affine test function `g_N(u_1, u_2) = u_1 / N` on `B_N`. -/
public noncomputable def affineTest1 (N : ℕ) (p : Fin N × Fin N) : ℝ :=
  (p.1.val : ℝ) / (N : ℝ)

/-- Second-coordinate affine test function `g̃_N(u_1, u_2) = u_2 / N` on `B_N`. -/
public noncomputable def affineTest2 (N : ℕ) (p : Fin N × Fin N) : ℝ :=
  (p.2.val : ℝ) / (N : ℝ)

/-! ### 2. Sections 1, 3, 6 Hyperbolic RG Flow and Universal Amplitude Formulas -/

/-- Hyperbolic RG trajectory `X(w) = k₀ coth(k₀ w)` (Eq. 3.5). -/
public noncomputable def hypX (k₀ w : ℝ) : ℝ :=
  k₀ * (Real.cosh (k₀ * w) / Real.sinh (k₀ * w))

/-- Hyperbolic RG trajectory `Y(w) = k₀ csch(k₀ w)` (Eq. 3.5). -/
public noncomputable def hypY (k₀ w : ℝ) : ℝ :=
  k₀ / Real.sinh (k₀ * w)

/-- Low-temperature cusp amplitude `C_NK = k₀ / (π log L)` (Theorem 3.4). -/
public noncomputable def cuspAmp (L k₀ : ℝ) : ℝ :=
  k₀ / (Real.pi * Real.log L)

/-- Massive-side essential-singularity amplitude `A_XY = π log L / k₀` (Eq. 3.3). -/
public noncomputable def massAmp (L k₀ : ℝ) : ℝ :=
  (Real.pi * Real.log L) / k₀

/-- Spin correlation decay exponent `η(Υ) = (2 π Υ)⁻¹` (Theorem 1.4). -/
public noncomputable def spinExponent (Υ : ℝ) : ℝ :=
  (2 * Real.pi * Υ)⁻¹

/-! ### 3. Section 5 Modified Bessel Function and Prokof'ev--Svistunov--Hasenbusch Formulas -/

/-- Modified Bessel function of the first kind `I_k(b) = ∑_{r=0}^∞ (b/2)^{|k|+2r} / (r! (|k|+r)!)`. -/
public noncomputable def besselI (k : ℤ) (b : ℝ) : ℝ :=
  ∑' r : ℕ, (b / 2) ^ (k.natAbs + 2 * r) /
    ((r.factorial : ℝ) * ((k.natAbs + r).factorial : ℝ))

/-- Jacobi theta sum `Θ(σ²) = ∑_{m ∈ ℤ} exp(-m² / (2 σ²))` (Section 5.3). -/
public noncomputable def jacobiTheta (σSq : ℝ) : ℝ :=
  ∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2 / (2 * σSq))

/-- Direct integer-winding twisted-torus stiffness `Υ_τ^tw(K)` (Eq. 1.8). -/
public noncomputable def twistedTorusDirect (τ K : ℝ) : ℝ :=
  (1 / τ) *
    ((∑' m : ℤ, (m : ℝ) ^ 2 * Real.exp (-(m : ℝ) ^ 2 / (2 * τ * K))) /
      (∑' m : ℤ, Real.exp (-(m : ℝ) ^ 2 / (2 * τ * K))))

/-- Poisson-resummed Prokof'ev--Svistunov--Hasenbusch twisted-torus stiffness (Eq. 1.9). -/
public noncomputable def twistedTorusPoisson (τ K : ℝ) : ℝ :=
  K * (1 - 4 * Real.pi ^ 2 * τ * K *
    ((∑' k : ℤ, (k : ℝ) ^ 2 * Real.exp (-2 * Real.pi ^ 2 * τ * K * (k : ℝ) ^ 2)) /
      (∑' k : ℤ, Real.exp (-2 * Real.pi ^ 2 * τ * K * (k : ℝ) ^ 2))))

/-! ### 4. Section 7 Villain Critical Linearization Matrix -/

/-- Linear action of the critical matrix `A = [[0, -2], [-1, -1]]` on `ℝ²` (Eq. 7.5). -/
public def critStepMatrix (v : ℝ × ℝ) : ℝ × ℝ :=
  (-2 * v.2, -v.1 - v.2)

/-- Unstable eigenvector `q_u = (1, -1/2)` with eigenvalue `+1` (Eq. 7.6). -/
public noncomputable def critUnstableVec : ℝ × ℝ := (1, -1 / 2)

/-- Stable eigenvector `q_s = (1, 1)` with eigenvalue `-2` (Section 7). -/
public def critStableVec : ℝ × ℝ := (1, 1)

/-- Left projection functional `ℓ(v) = (2/3) v₁ - (2/3) v₂` annihilating `q_s` with `ℓ(q_u) = 1`. -/
public noncomputable def critProj (v : ℝ × ℝ) : ℝ :=
  (2 / 3) * v.1 - (2 / 3) * v.2

/-! ### 5. Structured Intermediate Paper Interfaces for Targets 5 and 10 -/

/-- Structured XY and Villain stiffness/RG interface for Target 5 (Theorems 1.1, 1.2, 1.4(3), 1.5(1)).
Packages the paper's finite-volume duality variances `a_N`, thermodynamic limit `a`, cutting
comparison, shrinking-window cusp readout at `b_c`, twice-differentiable real approximants with
bounded second derivative on compact `[b₁, b₂] ⊂ (b_c, ∞)`, large-`b` one-point comparison, and
the discrete Gaussian Villain counterpart. -/
public structure NKXYModelInput where
  /-- Critical inverse temperature `b_c > 0` for cosine XY. -/
  b_c : ℝ
  hb_c : 0 < b_c
  /-- Fixed dyadic RG step factor `L > 1` and critical temperature-response slope `P > 0`. -/
  L : ℝ
  hL : 1 < L
  P : ℝ
  hP : 0 < P
  /-- Finite-volume dual affine variances `a_N(b)` and thermodynamic limit `a(b) = 4π² Υ(b)`. -/
  a_N : ℕ → ℝ → ℝ
  a : ℝ → ℝ
  ha_N_nonneg : ∀ N b, 0 < b → 0 ≤ a_N N b
  ha_N_cont : ∀ N, 2 ≤ N → ContinuousOn (a_N N) (Set.Ioi 0)
  ha_lim : ∀ b, 0 < b → Filter.Tendsto (fun N : ℕ => a_N N b) Filter.atTop (nhds (a b))
  ha_mono : MonotoneOn a (Set.Ioi 0)
  ha_zero : ∀ b, 0 < b → b < b_c → a b = 0
  ha_crit : a b_c = 8 * Real.pi
  ha_upper : ∀ N, 2 ≤ N → ∀ b, 0 < b → a_N N b ≤ 4 * Real.pi ^ 2 * b * (1 - 1 / (N : ℝ))
  /-- Finite-volume strict-increase differential inequality on `(b_c, ∞)` (Corollary 2.2(3)). -/
  ha_deriv :
    ∀ N, 2 ≤ N → ∀ b, b_c < b →
      ∃ d : ℝ, HasDerivAt (a_N N) d b ∧
        0 < a_N N b ∧
        a_N N b ^ 2 / (4 * Real.pi ^ 2 * b ^ 2 * (1 - 1 / (N : ℝ))) ≤ d
  /-- Cutting-comparison upper-envelope representation on `(0, B]` (Eq. 2.4). -/
  ha_cut :
    ∀ B : ℝ, 0 < B → ∃ C_cut : ℝ, 0 ≤ C_cut ∧
      ∀ b, 0 < b → b ≤ B →
        Real.sqrt (a b) = ⨅ m : ℕ, (Real.sqrt (a_N (m + 2) b) + C_cut / Real.sqrt ((m + 2 : ℕ) : ℝ))
  /-- Global continuity of `a` on `[b_c, ∞)` (Lemma 2.3(2)). -/
  ha_cont : ContinuousOn a (Set.Ici b_c)
  /-- Shrinking-window zero-`O(u²)` cusp readout at `b = b_c + ε` (Theorem 3.4). -/
  ha_cusp_readout :
    Filter.Tendsto
      (fun ε : ℝ =>
        (a (b_c + ε) - 8 * Real.pi / (1 - (Real.sqrt (3 * P) / (2 * Real.log L)) * Real.sqrt ε)) /
          Real.sqrt ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)
  /-- Balanced Cauchy-window twice-differentiable approximants on `[b₁, b₂] ⊂ (b_c, ∞)` (Theorem 4.3). -/
  ha_c1_approx :
    ∀ b₁ b₂ : ℝ, b_c < b₁ → b₁ < b₂ →
      ∃ (L_g : ℝ) (s₀ c_R₀ C₂ C_star c_star : ℝ),
        2 ≤ L_g ∧ 1 ≤ s₀ ∧ 0 < c_R₀ ∧ 0 ≤ C₂ ∧ 0 ≤ C_star ∧ 0 < c_star ∧
        ∀ (k : ℕ) (b : ℝ), b₁ ≤ b → b ≤ b₂ →
          let s : ℝ := L_g ^ k * s₀
          ∃ Φ : ℝ → ℝ, ∃ ψ : ℝ → ℝ,
            (∀ b', |b' - b| ≤ (1 / 2) * c_R₀ * s ^ (-2 : ℤ) → HasDerivAt Φ (ψ b') b') ∧
            (∀ b', |b' - b| ≤ (1 / 2) * c_R₀ * s ^ (-2 : ℤ) →
              ∃ d₂ : ℝ, HasDerivAt ψ d₂ b' ∧ |d₂| ≤ C₂ * s ^ 4) ∧
            (∀ b', |b' - b| ≤ (1 / 2) * c_R₀ * s ^ (-2 : ℤ) →
              |a b' - Φ b'| ≤ C_star * Real.exp (-c_star * s ^ ((3 : ℝ) / 2)))
  /-- Large-`b` one-point stiffness comparison (Section 6.3). -/
  b₀ : ℝ
  hb₀ : b_c < b₀
  K_XY : ℝ → ℝ
  hK_XY_pos : ∀ b ≥ b₀, 0 < K_XY b
  hK_XY_asymp : ∃ C_asymp : ℝ, 0 ≤ C_asymp ∧ ∀ b ≥ b₀, |K_XY b - b| ≤ C_asymp
  h_one_point_cmp :
    ∀ b ≥ b₀, ∃ (M G : ℕ → ℝ) (c_b C_fld : ℝ),
      0 < c_b ∧ 0 < C_fld ∧ (∀ n, 0 < M n) ∧
      Filter.Tendsto G Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun n => c_b⁻¹ * M n * Real.exp (G n / (2 * K_XY b))) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun n => C_fld * M n * Real.exp (G n / (2 * (a b / (4 * Real.pi ^ 2))))) Filter.atTop (nhds 1)
  /-- Villain discrete Gaussian dual inputs (Section 7, Theorem 1.5(1)). -/
  b_c_Vil : ℝ
  hb_c_Vil : 0 < b_c_Vil
  P_DG : ℝ
  hP_DG : 0 < P_DG
  a_DG : ℝ → ℝ
  ha_DG_zero : ∀ κ, 0 < κ → κ < 4 * Real.pi ^ 2 * b_c_Vil → a_DG κ = 0
  ha_DG_crit : a_DG (4 * Real.pi ^ 2 * b_c_Vil) = 8 * Real.pi
  ha_DG_strict_inv :
    ∀ κ₁ κ₂, 4 * Real.pi ^ 2 * b_c_Vil ≤ κ₁ → κ₁ < κ₂ →
      0 < a_DG κ₁ ∧ 0 < a_DG κ₂ ∧ (a_DG κ₁)⁻¹ - (a_DG κ₂)⁻¹ ≥ κ₁⁻¹ - κ₂⁻¹
  ha_DG_c1 :
    ∃ a_DG' : ℝ → ℝ,
      ContinuousOn a_DG' (Set.Ioi (4 * Real.pi ^ 2 * b_c_Vil)) ∧
      ∀ κ, 4 * Real.pi ^ 2 * b_c_Vil < κ → HasDerivAt a_DG (a_DG' κ) κ
  ha_DG_large :
    ∃ (C_v c_v κ₀ : ℝ), 0 ≤ C_v ∧ 0 < c_v ∧ 4 * Real.pi ^ 2 * b_c_Vil < κ₀ ∧
      ∀ κ ≥ κ₀, |a_DG κ - κ| ≤ C_v * Real.exp (-c_v * κ)
  ha_DG_cusp :
    Filter.Tendsto
      (fun ε : ℝ =>
        (a_DG (4 * Real.pi ^ 2 * b_c_Vil + ε) - 8 * Real.pi) / Real.sqrt ε)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (4 * Real.pi * Real.sqrt (3 * P_DG) / Real.log L))

/-- Structured twisted-torus winding and low-temperature spin-asymptotics interface for Target 10
(Theorems 1.3, 1.4(1)--(4) normalization, and 1.5(2)--(3)). -/
public structure TorusAndLowTempInput where
  /-- Critical threshold `b_c > 0` and thermodynamic stiffness `Υ(b)`. -/
  b_c : ℝ
  hb_c : 0 < b_c
  Υ : ℝ → ℝ
  hΥ_zero : ∀ b, 0 < b → b < b_c → Υ b = 0
  hΥ_crit : Υ b_c = 2 / Real.pi
  hΥ_gt : ∀ b, b_c < b → 2 / Real.pi < Υ b
  /-- Winding-number probability laws `p_n` and partition ratios `r_n` along `L₁, L₂ → ∞`, `L₂/L₁ → τ`. -/
  p_tor : (b τ : ℝ) → (L₁ L₂ : ℕ → ℕ) → ℕ → ℤ × ℤ → ℝ
  r_tor : (b τ : ℝ) → (L₁ L₂ : ℕ → ℕ) → ℕ → ℤ × ℤ → ℝ
  Υ_tw_seq : (b τ : ℝ) → (L₁ L₂ : ℕ → ℕ) → ℕ → ℝ
  hp_nonneg : ∀ b τ L₁ L₂ n m, 0 ≤ p_tor b τ L₁ L₂ n m
  hp_sum_one :
    ∀ b τ L₁ L₂, 0 < b → 0 < τ → (∀ n, 2 ≤ L₁ n ∧ 2 ≤ L₂ n) →
      ∀ n, Summable (p_tor b τ L₁ L₂ n) ∧ ∑' m : ℤ × ℤ, p_tor b τ L₁ L₂ n m = 1
  hp_ratio :
    ∀ b τ L₁ L₂ n m, p_tor b τ L₁ L₂ n m = p_tor b τ L₁ L₂ n (0, 0) * r_tor b τ L₁ L₂ n m
  hr_bounds :
    ∀ b τ L₁ L₂ n m,
      0 ≤ r_tor b τ L₁ L₂ n m ∧ r_tor b τ L₁ L₂ n m ≤ 1 ∧ r_tor b τ L₁ L₂ n (0, 0) = 1
  hΥ_tw_eq :
    ∀ b τ L₁ L₂ n,
      Υ_tw_seq b τ L₁ L₂ n =
        ((L₁ n : ℝ) / (L₂ n : ℝ)) * ∑' m : ℤ × ℤ, (m.2 : ℝ) ^ 2 * p_tor b τ L₁ L₂ n m
  /-- Uniform complex contour-shift exponential-moment bounds (Lemma 5.1, Eq. 5.3). -/
  hmgf_m2 :
    ∀ b τ L₁ L₂, 0 < b → 0 < τ → (∀ n, 2 ≤ L₁ n ∧ 2 ≤ L₂ n) →
      ∀ n (lam : ℝ),
        Summable (fun m : ℤ × ℤ => Real.exp (-lam * (m.2 : ℝ)) * p_tor b τ L₁ L₂ n m) ∧
        ∑' m : ℤ × ℤ, Real.exp (-lam * (m.2 : ℝ)) * p_tor b τ L₁ L₂ n m ≤
          Real.exp (b * (L₁ n : ℝ) * (L₂ n : ℝ) * (Real.cosh (lam / (L₁ n : ℝ)) - 1))
  hmgf_m1 :
    ∀ b τ L₁ L₂, 0 < b → 0 < τ → (∀ n, 2 ≤ L₁ n ∧ 2 ≤ L₂ n) →
      ∀ n (lam : ℝ),
        Summable (fun m : ℤ × ℤ => Real.exp (-lam * (m.1 : ℝ)) * p_tor b τ L₁ L₂ n m) ∧
        ∑' m : ℤ × ℤ, Real.exp (-lam * (m.1 : ℝ)) * p_tor b τ L₁ L₂ n m ≤
          Real.exp (b * (L₁ n : ℝ) * (L₂ n : ℝ) * (Real.cosh (lam / (L₂ n : ℝ)) - 1))
  /-- Pointwise winding-sector ratio limits (Proposition 5.3, Eq. 5.7). -/
  hr_lim :
    ∀ (b τ : ℝ) (L₁ L₂ : ℕ → ℕ), 0 < b → 0 < τ →
      (∀ n, 2 ≤ L₁ n ∧ 2 ≤ L₂ n) →
      Filter.Tendsto L₁ Filter.atTop Filter.atTop →
      Filter.Tendsto (fun n => (L₂ n : ℝ) / (L₁ n : ℝ)) Filter.atTop (nhds τ) →
      ∀ m : ℤ × ℤ,
        Filter.Tendsto (fun n => r_tor b τ L₁ L₂ n m) Filter.atTop
          (nhds (if b < b_c then (if m = (0, 0) then 1 else 0)
            else Real.exp (-(τ * (m.1 : ℝ) ^ 2 + (m.2 : ℝ) ^ 2 / τ) / (2 * Υ b))))
  /-- Low-temperature spin data (`M_n(b)`, `C_b(r)`, killed Green diagonal `G_n(0, 0)`). -/
  M : ℝ → ℕ → ℝ
  C_corr : ℝ → ℕ → ℝ
  G_diag : ℕ → ℝ
  c₀ : ℝ
  c_shape : ℝ → ℝ
  hM_pos : ∀ b, b_c < b → ∀ n, 1 ≤ n → 0 < M b n
  hc_shape_pos : ∀ b, b_c < b → 0 < c_shape b
  hG_diag :
    Filter.Tendsto (fun n : ℕ => G_diag n - (1 / (2 * Real.pi)) * Real.log (n : ℝ))
      Filter.atTop (nhds c₀)
  /-- Geometrically summable enlargement ratio along `D_s * L_s^j` (Proposition 6.3, Eq. 6.8). -/
  hM_geom :
    ∀ b, b_c < b →
      ∃ (D_s L_s : ℕ) (C_m θ_m : ℝ), 1 ≤ D_s ∧ 2 ≤ L_s ∧ 0 ≤ C_m ∧ 0 ≤ θ_m ∧ θ_m < 1 ∧
        ∀ j : ℕ,
          |Real.log (M b (D_s * L_s ^ (j + 1))) - Real.log (M b (D_s * L_s ^ j)) +
            (spinExponent (Υ b) / 2) * Real.log (L_s : ℝ)| ≤ C_m * θ_m ^ j
  /-- Subsequence center ratio along `n' / n → d > 0` (Lemma 6.1(1)). -/
  hM_ratio :
    ∀ b, b_c < b → ∀ (u v : ℕ → ℕ) (d : ℝ), 0 < d →
      (∀ k, 1 ≤ u k ∧ 1 ≤ v k) →
      Filter.Tendsto u Filter.atTop Filter.atTop →
      Filter.Tendsto (fun k => (v k : ℝ) / (u k : ℝ)) Filter.atTop (nhds d) →
      Filter.Tendsto (fun k => M b (v k) / M b (u k)) Filter.atTop
        (nhds (d ^ (-(spinExponent (Υ b) / 2))))
  /-- Free-box shape comparison `C_b(r) / M_r(b)² → c_shape(b)` (Lemma 6.1(2), Eq. 6.1). -/
  hC_shape :
    ∀ b, b_c < b →
      Filter.Tendsto (fun r : ℕ => C_corr b r / (M b r) ^ 2) Filter.atTop (nhds (c_shape b))

end NelsonKosterlitzXY
