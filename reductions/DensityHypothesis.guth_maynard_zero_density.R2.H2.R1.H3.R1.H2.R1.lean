import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1

/-!
# Guth–Maynard Theorem 1.1 — Layer 2: Phase Duality, Coefficient Elimination & Gram Off-Diagonal Split

Implements Lemma 4.1 of L. Guth and J. Maynard (`arXiv:2405.20552`, Section 4):
1. **Diagonal / small-cardinality regime (`|W| * V² ≤ 2 * N²`):** Closed unconditionally
   in `main` against the `N² * V^(-2)` term of Theorem 1.1 (including `W = ∅`).
2. **Phase dualization & `b_n` elimination (`H1`):** For `2 * N² < |W| * V²`, choosing
   normalized unit-energy dual weights `u : ℝ → ℂ` (`∑_{t ∈ W} ‖u t‖² = 1`) aligned with
   `D(t)` eliminates arbitrary coefficients `b_n` via Cauchy–Schwarz and subtracts the
   exact diagonal `N` of the `|W| × |W|` Gram matrix `G = M_W M_W^*`, forcing both
   `|W| * V² / N ≤ ‖M_W^* u‖₂²` and `|W| * V² / (2 * N) ≤ ‖⟨u, H u⟩‖` for the hollow
   phase-difference Gram kernel `H(t₁, t₂) = ∑_{N < n ≤ 2N} n^{i(t₂ - t₁)}` (`t₁ ≠ t₂`).
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1

/-- Guth–Maynard Lemma 4.1: phase dualization eliminates `b_n` in favor of a unit-energy
dual vector `u` on `W`, and subtracting the diagonal `N · I_W` bounds `|W| * V² / (2 * N)`
by the off-diagonal Gram quadratic form. -/
def H1 : Prop :=
  ∀ (N : ℕ) (V : ℝ) (b : ℕ → ℂ) (W : Finset ℝ),
    0 < N → 0 < V → 2 * (N : ℝ) ^ (2 : ℕ) < (W.card : ℝ) * V ^ 2 →
    (∀ n, ‖b n‖ ≤ 1) →
    (∀ t ∈ W, V ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), b n * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖) →
    ∃ u : ℝ → ℂ, (∑ t ∈ W, ‖u t‖ ^ 2 = 1) ∧
      (W.card : ℝ) * V ^ 2 / (N : ℝ) ≤
        ∑ n ∈ Finset.Ioc N (2 * N),
          ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 ∧
      (W.card : ℝ) * V ^ 2 / (2 * (N : ℝ)) ≤
        ‖∑ t₁ ∈ W, ∑ t₂ ∈ W, if t₁ = t₂ then (0 : ℂ) else
          star (u t₁) * u t₂ *
            ∑ n ∈ Finset.Ioc N (2 * N),
              (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)‖

/-- Coefficient-free dual singular-value / off-diagonal Gram regime (`2 * N² < |W| * V²`)
of Guth–Maynard Theorem 1.1. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C T₀ : ℝ, 0 < C ∧ 1 ≤ T₀ ∧
      ∀ (N : ℕ) (V T : ℝ) (W : Finset ℝ) (u : ℝ → ℂ),
        2 ≤ N → T₀ ≤ T → (N : ℝ) < T → 0 < V →
        2 * (N : ℝ) ^ (7 / 5 : ℝ) < V ^ 2 → V ≤ (N : ℝ) →
        2 * (N : ℝ) ^ (2 : ℕ) < (W.card : ℝ) * V ^ 2 →
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) →
        (∀ x ∈ W, 0 ≤ x ∧ x ≤ T) →
        (∑ t ∈ W, ‖u t‖ ^ 2 = 1) →
        (W.card : ℝ) * V ^ 2 / (N : ℝ) ≤
          ∑ n ∈ Finset.Ioc N (2 * N),
            ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 →
        (W.card : ℝ) * V ^ 2 / (2 * (N : ℝ)) ≤
          ‖∑ t₁ ∈ W, ∑ t₂ ∈ W, if t₁ = t₂ then (0 : ℂ) else
            star (u t₁) * u t₂ *
              ∑ n ∈ Finset.Ioc N (2 * N),
                (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)‖ →
        (W.card : ℝ) ≤ C * T ^ ε *
          ((N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) +
            (N : ℝ) ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) +
            T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ))

theorem main : H1 → H2 →
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2 ε hε
  obtain ⟨C_G, T₀, hCG, hT0, hCore⟩ := h2 ε hε
  refine ⟨C_G + 2, T₀, by positivity, hT0, ?_⟩
  intro N V T b W hN2 hT hNT hV hV75 hVN hb hSep hBase hLarge
  have hNpos : 0 < N := by omega
  have hT1 : 1 ≤ T := hT0.trans hT
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one hT1
  have hTeps : 1 ≤ T ^ ε := Real.one_le_rpow hT1 hε.le
  let R : ℝ := (N : ℝ) ^ (2 : ℕ) * V ^ (-2 : ℝ) +
    (N : ℝ) ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) +
    T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ)
  have hRnonneg : 0 ≤ R := by dsimp [R]; positivity
  change (W.card : ℝ) ≤ (C_G + 2) * T ^ ε * R
  by_cases hDiag : (W.card : ℝ) * V ^ 2 ≤ 2 * (N : ℝ) ^ (2 : ℕ)
  · have hInvPos : 0 < V ^ (-2 : ℝ) := Real.rpow_pos_of_pos hV (-2)
    have hMul := mul_le_mul_of_nonneg_right hDiag hInvPos.le
    have hCancel : V ^ 2 * V ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_two, ← Real.rpow_add hV]
      norm_num
    rw [mul_assoc, hCancel, mul_one] at hMul
    have hStep : (W.card : ℝ) ≤ 2 * R := by
      have hMid : 0 ≤ (N : ℝ) ^ (18 / 5 : ℝ) * V ^ (-4 : ℝ) := by positivity
      have hTail : 0 ≤ T * (N : ℝ) ^ (12 / 5 : ℝ) * V ^ (-4 : ℝ) := by positivity
      dsimp [R]
      linarith
    calc
      (W.card : ℝ) ≤ 2 * R := hStep
      _ ≤ 2 * (T ^ ε * R) :=
        mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hRnonneg hTeps) (by norm_num)
      _ ≤ (C_G + 2) * T ^ ε * R := by
        nlinarith [mul_nonneg (Real.rpow_nonneg hTpos.le ε) hRnonneg]
  · push Not at hDiag
    obtain ⟨u, huNorm, huL2, huOff⟩ := h1 N V b W hNpos hV hDiag hb hLarge
    have hG := hCore N V T W u hN2 hT hNT hV hV75 hVN hDiag hSep hBase huNorm huL2 huOff
    calc
      (W.card : ℝ) ≤ C_G * T ^ ε * R := hG
      _ ≤ (C_G + 2) * T ^ ε * R := by
        nlinarith [mul_nonneg (Real.rpow_nonneg hTpos.le ε) hRnonneg]

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1
