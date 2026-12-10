import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Guth–Maynard Theorem 1.1 — Layer 19: 1-Separated Pigeonhole Density Ceiling & Unconditional Closure of the Ultra-Long/Sparse Horizon (`D ≥ |W'| · N^(8/5)`)

Confines both the global height `T` and the local dyadic shift octave `D` from above (`< |W'| · N^(8/5)`)
and traps the local multiplicity `W'.card` inside `2 ≤ W'.card ≤ 5 D` (`0 sorryAx` in `H1`):
1. **1-Separated Pigeonhole Packing (`card_le_five_D`)**: injective floor map `t ↦ ⌊t⌋` on `[0, 4 D]`
   proves `(W'.card : ℝ) ≤ 4 D + 1 ≤ 5 D` for all `D ≥ 1`.
2. **Dyadic Sparse/Ultra-Long Horizon Closure**: proves via Cauchy–Schwarz that
   `∑_{n ∈ (N, 2N]} ‖∑_{t ∈ W} u(t) n^(it)‖² ≤ N · |W|`, unconditionally closing `W.card ≤ 1` and
   all heights `T ≥ |W| · N^(8/5)` (since `N · |W| ≤ √|W| √T N^(1/5)` via `8/5 + 2/5 = 2`).
3. **Single-Octave Sparse/Ultra-Long Horizon Closure**: proves `|w(x)| ≤ 2` on `[1/2, 5/2]` and
   bounds the single-octave bilinear form by `6 N · |W'|` (and `0` when `|W'| ≤ 1`), unconditionally
   closing `W'.card ≤ 1` and all shift scales `D ≥ |W'| · N^(8/5)`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Unconditional 1-separated pigeonhole packing on `[0, 4D]` and Cauchy–Schwarz horizon bounds
closing `W.card ≤ 1`, `T ≥ |W| · N^(8/5)`, `W'.card ≤ 1`, and `D ≥ |W'| · N^(8/5)`. -/
def H1 : Prop :=
  (∀ (D : ℝ) (W' : Finset ℝ),
    1 ≤ D →
    (∀ x ∈ W', ∀ y ∈ W', x ≠ y → 1 ≤ dist x y) →
    (∀ x ∈ W', 0 ≤ x ∧ x ≤ 4 * D) →
    (W'.card : ℝ) ≤ 5 * D) ∧
  (∀ (N : ℕ) (T : ℝ) (W : Finset ℝ) (u : ℝ → ℂ),
    2 ≤ N → 1 ≤ T →
    (∑ t ∈ W, ‖u t‖ ^ (2 : ℕ) = 1) →
    (W.card ≤ 1 ∨ (W.card : ℝ) * (N : ℝ) ^ (8 / 5 : ℝ) ≤ T) →
    (∑ n ∈ Finset.Ioc N (2 * N),
      ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 : ℕ)) ≤
      (N : ℝ) + Real.sqrt (W.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
        Real.sqrt (W.card : ℝ) * Real.sqrt T * (N : ℝ) ^ (1 / 5 : ℝ)) ∧
  (∀ (N : ℕ) (D : ℝ) (W' : Finset ℝ) (u₁ u₂ : ℝ → ℂ),
    2 ≤ N → 1 ≤ D →
    (∑ t ∈ W', ‖u₁ t‖ ^ (2 : ℕ) ≤ 1) →
    (∑ t ∈ W', ‖u₂ t‖ ^ (2 : ℕ) ≤ 1) →
    (W'.card ≤ 1 ∨ (W'.card : ℝ) * (N : ℝ) ^ (8 / 5 : ℝ) ≤ D) →
    let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
    (∑ t₁ ∈ W', ∑ t₂ ∈ W',
      (star (u₁ t₁) * u₂ t₂ *
        (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then
          ∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
            ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
              (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
        else 0)).re) ≤
      6 * ((N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
        Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)))

/-- Compactly confined intermediate-horizon Guth–Maynard core:
`2 ≤ W.card`, `(π / 2) N < T < |W| · N^(8/5)`, and inside the single octave
`2 ≤ W'.card ≤ 5 D` and `(π / 2) N ≤ D < |W'| · N^(8/5)`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ B₂ T₀ : ℝ, 1 ≤ B₂ ∧ 1 ≤ T₀ ∧
      ∀ (N : ℕ) (T : ℝ) (W : Finset ℝ),
        2 ≤ N → T₀ ≤ T → (Real.pi / 2) * (N : ℝ) < T →
        (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) →
        (∀ x ∈ W, 0 ≤ x ∧ x ≤ T) →
        let w : ℝ → ℝ := fun x => (16 / 9 : ℝ) * (x - 1 / 2) ^ (2 : ℕ) * (5 / 2 - x) ^ (2 : ℕ)
        (∀ u : ℝ → ℂ,
          2 ≤ W.card →
          T < (W.card : ℝ) * (N : ℝ) ^ (8 / 5 : ℝ) →
          (∑ t ∈ W, ‖u t‖ ^ (2 : ℕ) = 1) →
          (∑ n ∈ Finset.Ioc N (2 * N),
            ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 : ℕ)) ≤
            B₂ * T ^ η *
              ((N : ℝ) + Real.sqrt (W.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
                Real.sqrt (W.card : ℝ) * Real.sqrt T * (N : ℝ) ^ (1 / 5 : ℝ))) ∧
        (∀ (D : ℝ) (W' : Finset ℝ) (u₁ u₂ : ℝ → ℂ),
          (Real.pi / 2) * (N : ℝ) ≤ D → D ≤ T →
          D < (W'.card : ℝ) * (N : ℝ) ^ (8 / 5 : ℝ) →
          2 ≤ W'.card → W'.card ≤ W.card →
          (W'.card : ℝ) ≤ 5 * D →
          (∀ x ∈ W', ∀ y ∈ W', x ≠ y → 1 ≤ dist x y) →
          (∀ x ∈ W', 0 ≤ x ∧ x ≤ 4 * D) →
          (∑ t ∈ W', ‖u₁ t‖ ^ (2 : ℕ) ≤ 1) →
          (∑ t ∈ W', ‖u₂ t‖ ^ (2 : ℕ) ≤ 1) →
          (∑ t₁ ∈ W', ∑ t₂ ∈ W',
            (star (u₁ t₁) * u₂ t₂ *
              (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then
                ∑ n ∈ Finset.Ioc (N / 2) ((5 * N) / 2),
                  ((w ((n : ℝ) / (N : ℝ)) : ℝ) : ℂ) *
                    (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
              else 0)).re) ≤
            B₂ * T ^ (η / 2) *
              ((N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
                Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)))

theorem main : H1 → H2 → OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro ⟨hPack, hDyadSparse, hOctSparse⟩ hConf η hη
  obtain ⟨B₂, T₀, hB2, hT0, hCore⟩ := hConf η hη
  let B₁ : ℝ := max B₂ 6
  have hB1Ge1 : 1 ≤ B₁ := le_trans hB2 (le_max_left B₂ 6)
  have hB2LeB1 : B₂ ≤ B₁ := le_max_left B₂ 6
  have h6LeB1 : (6 : ℝ) ≤ B₁ := le_max_right B₂ 6
  refine ⟨B₁, T₀, hB1Ge1, hT0, ?_⟩
  intro N T W hN2 hTT0 hLong hSep hInT
  dsimp only
  obtain ⟨hConfDyad, hConfOct⟩ := hCore N T W hN2 hTT0 hLong hSep hInT
  have hT1 : 1 ≤ T := le_trans hT0 hTT0
  have hη2 : 0 < η / 2 := half_pos hη
  have hTpow1 : 1 ≤ T ^ η := Real.one_le_rpow hT1 hη.le
  have hTpowHalf1 : 1 ≤ T ^ (η / 2) := Real.one_le_rpow hT1 hη2.le
  have hN2R : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hLGe1 : 1 ≤ (Real.pi / 2) * (N : ℝ) := by
    linarith [Real.pi_gt_three, mul_le_mul_of_nonneg_left hN2R (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
  refine ⟨?_, ?_⟩
  · intro u huUnit
    let X : ℝ := (N : ℝ) + Real.sqrt (W.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
      Real.sqrt (W.card : ℝ) * Real.sqrt T * (N : ℝ) ^ (1 / 5 : ℝ)
    have hXNN : 0 ≤ X := by dsimp [X]; positivity
    by_cases hTriv : W.card ≤ 1 ∨ (W.card : ℝ) * (N : ℝ) ^ (8 / 5 : ℝ) ≤ T
    · have h1 := hDyadSparse N T W u hN2 hT1 huUnit hTriv
      have hFactor : 1 ≤ B₁ * T ^ η := by nlinarith
      have h1X : (∑ n ∈ Finset.Ioc N (2 * N), ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ (2 : ℕ)) ≤ 1 * X := by rw [one_mul]; exact h1
      exact h1X.trans (mul_le_mul_of_nonneg_right hFactor hXNN)
    · rw [not_or, not_le, not_le] at hTriv
      have hCard2 : 2 ≤ W.card := by omega
      have h1 := hConfDyad u hCard2 hTriv.2 huUnit
      have hFactor : B₂ * T ^ η ≤ B₁ * T ^ η := mul_le_mul_of_nonneg_right hB2LeB1 (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_right hFactor hXNN)
  · intro D W' u₁ u₂ hLD hDT hCardW hSep' hIn4D hu1 hu2
    have hD1 : 1 ≤ D := le_trans hLGe1 hLD
    let X' : ℝ := (N : ℝ) + Real.sqrt (W'.card : ℝ) * (N : ℝ) ^ (4 / 5 : ℝ) +
      Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)
    have hX'NN : 0 ≤ X' := by dsimp [X']; positivity
    by_cases hTriv : W'.card ≤ 1 ∨ (W'.card : ℝ) * (N : ℝ) ^ (8 / 5 : ℝ) ≤ D
    · have h1 := hOctSparse N D W' u₁ u₂ hN2 hD1 hu1 hu2 hTriv
      have hFactor : (6 : ℝ) ≤ B₁ * T ^ (η / 2) := by nlinarith
      exact h1.trans (mul_le_mul_of_nonneg_right hFactor hX'NN)
    · rw [not_or, not_le, not_le] at hTriv
      have hCard2 : 2 ≤ W'.card := by omega
      have h5D := hPack D W' hD1 hSep' hIn4D
      have h1 := hConfOct D W' u₁ u₂ hLD hDT hTriv.2 hCard2 hCardW h5D hSep' hIn4D hu1 hu2
      have hFactor : B₂ * T ^ (η / 2) ≤ B₁ * T ^ (η / 2) :=
        mul_le_mul_of_nonneg_right hB2LeB1 (by positivity)
      exact h1.trans (mul_le_mul_of_nonneg_right hFactor hX'NN)

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
