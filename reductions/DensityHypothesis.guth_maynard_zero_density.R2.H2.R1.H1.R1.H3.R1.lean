import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H1_R1
import Mathlib

/-!
# Möbius Low-Frequency Cancellation & Greedy `1`-Separated Extraction for Ingham Zero Detection

Reduces `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H1.R1.H3` to:
* `H1`: Unconditional finite Möbius low-frequency cancellation in `1 - ζ_Y(s) M_X(s)`,
  dyadic high-frequency `L²` energy lower bound `δ² N^{2σ - 1}`, and greedy `1`-separated
  subset extraction `W ⊆ Z` with weighted unit-ball multiplicity control
  `∑_{z ∈ Z} μZ(z) ≤ M · |W|`.
* `H2`: Analytic shifted-Mellin Class-I / Class-II decomposition producing the unseparated
  critical-line saddle set `Z ⊆ [0, 4T]` with local Jensen unit-ball multiplicity
  `≤ C_mult · T^{η / 2}`.
-/

namespace OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H1_R1_H3_R1

open Complex Finset MeasureTheory
open scoped BigOperators Real

/-- Finite Möbius low-frequency cancellation, dyadic tail `L²` energy lower bound, and
greedy `1`-separated net extraction with weighted multiplicity bound. -/
def H1 : Prop :=
  (∀ (X Y : ℕ), 1 ≤ X → X ≤ Y → ∀ s : ℂ,
    (1 : ℂ) -
        (∑ m ∈ Finset.Icc 1 Y, (m : ℂ) ^ (-s)) *
          (∑ d ∈ Finset.Icc 1 X, (ArithmeticFunction.moebius d : ℂ) * (d : ℂ) ^ (-s)) =
      - ∑ p ∈ (Finset.Icc 1 Y ×ˢ Finset.Icc 1 X).filter (fun p => X < p.1 * p.2),
          (ArithmeticFunction.moebius p.2 : ℂ) * ((p.1 * p.2 : ℕ) : ℂ) ^ (-s)) ∧
  (∀ (N : ℕ), 1 ≤ N → ∀ (σ t δ : ℝ), 0 ≤ σ → 0 ≤ δ → ∀ c : ℕ → ℂ,
    δ ≤ ‖∑ n ∈ Finset.Ioc N (2 * N),
      c n * (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (t : ℂ)))‖ →
    δ ^ 2 * (N : ℝ) ^ (2 * σ - 1) ≤ ∑ n ∈ Finset.Ioc N (2 * N), ‖c n‖ ^ 2) ∧
  (∀ (Z : Finset ℝ) (μZ : ℝ → ℝ) (M : ℝ),
    (∀ z ∈ Z, 0 ≤ μZ z) → 0 ≤ M →
    (∀ w ∈ Z, (∑ z ∈ Z.filter (fun z => dist z w < 1), μZ z) ≤ M) →
    ∃ W ⊆ Z,
      (∀ x ∈ W, ∀ y ∈ W, x ≠ y → 1 ≤ dist x y) ∧
      (∑ z ∈ Z, μZ z) ≤ M * (W.card : ℝ))

/-- Analytic shifted-Mellin Class-I / unseparated Class-II zero decomposition with local
unit-ball multiplicity bound `≤ C_mult · T^{η / 2}`. -/
def H2 : Prop :=
  ∀ q : ℚ, 17 / 30 < q → q ≤ 7 / 10 → ∀ η : ℝ, 0 < η →
    ∃ C_I C_mult : ℝ, 0 < C_I ∧ 0 < C_mult ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀,
      let T : ℝ := (2 : ℝ) ^ k
      let X : ℕ := ⌊T ^ (1 / (2 - (q : ℝ)))⌋₊
      let Y : ℝ := T ^ (3 / (2 * (2 - (q : ℝ))))
      ∃ (Z : Finset ℝ) (μZ : ℝ → ℝ),
        (∀ z ∈ Z, 0 ≤ z ∧ z ≤ 4 * T) ∧
        (∀ z ∈ Z, 0 ≤ μZ z) ∧
        (∀ w ∈ Z, (∑ z ∈ Z.filter (fun z => dist z w < 1), μZ z) ≤ C_mult * T ^ (η / 2)) ∧
        (∀ t ∈ Z,
          1 ≤ T ^ (η / 2) * Y ^ ((1 / 2 : ℝ) - (q : ℝ)) *
            ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ *
            ‖∑ n ∈ Finset.Icc 1 X,
              (ArithmeticFunction.moebius n : ℂ) *
                (n : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ)))‖) ∧
        (Complex.zeroCountOn riemannZeta
          {z : ℂ | (q : ℝ) ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ (2 : ℝ) ^ (k + 1)} : ℝ) ≤
          C_I * T ^ η * (T * (X : ℝ) ^ (1 - 2 * (q : ℝ)) + Y ^ (2 - 2 * (q : ℝ))) +
            ∑ z ∈ Z, μZ z

theorem main : H1 → H2 →
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H1_R1.H3 := by
  rintro ⟨_hMoeb, _hEnergy, hSepExtract⟩ hMellin q hqLow hqHigh η hη
  obtain ⟨C_I, C_mult, hCI, hCmult, K₀, hK₀⟩ := hMellin q hqLow hqHigh η hη
  refine ⟨C_I, C_mult, hCI, hCmult, K₀, ?_⟩
  intro k hk
  let T : ℝ := (2 : ℝ) ^ k
  let X : ℕ := ⌊T ^ (1 / (2 - (q : ℝ)))⌋₊
  let Y : ℝ := T ^ (3 / (2 * (2 - (q : ℝ))))
  have hT1 : 1 ≤ T := one_le_pow₀ (by norm_num)
  have hPowLe : T ^ (η / 2) ≤ T ^ η :=
    Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  obtain ⟨Z, μZ, hZRange, hμZNN, hMult, hZPt, hZeroCount⟩ := hK₀ k hk
  have hMNN : 0 ≤ C_mult * T ^ (η / 2) := by positivity
  obtain ⟨W, hWSub, hWSep, hSumLe⟩ :=
    hSepExtract Z μZ (C_mult * T ^ (η / 2)) hμZNN hMNN hMult
  refine ⟨W, hWSep, fun x hx => hZRange x (hWSub hx), ?_, ?_⟩
  · intro t ht
    have hpt := hZPt t (hWSub ht)
    have hRestNN : 0 ≤ Y ^ ((1 / 2 : ℝ) - (q : ℝ)) *
        ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ *
        ‖∑ n ∈ Finset.Icc 1 X,
          (ArithmeticFunction.moebius n : ℂ) *
            (n : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ)))‖ := by
      dsimp [Y]; positivity
    have hUp :
        T ^ (η / 2) * Y ^ ((1 / 2 : ℝ) - (q : ℝ)) *
          ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ *
          ‖∑ n ∈ Finset.Icc 1 X,
            (ArithmeticFunction.moebius n : ℂ) *
              (n : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ)))‖ ≤
        T ^ η * Y ^ ((1 / 2 : ℝ) - (q : ℝ)) *
          ‖riemannZeta ((1 / 2 : ℂ) + Complex.I * (t : ℂ))‖ *
          ‖∑ n ∈ Finset.Icc 1 X,
            (ArithmeticFunction.moebius n : ℂ) *
              (n : ℂ) ^ (-((1 / 2 : ℂ) + Complex.I * (t : ℂ)))‖ := by
      have h := mul_le_mul_of_nonneg_right hPowLe hRestNN
      simpa [mul_assoc] using h
    exact hpt.trans hUp
  · have hWBound : ∑ z ∈ Z, μZ z ≤ C_mult * T ^ η * (W.card : ℝ) := by
      calc
        ∑ z ∈ Z, μZ z ≤ C_mult * T ^ (η / 2) * (W.card : ℝ) := hSumLe
        _ ≤ C_mult * T ^ η * (W.card : ℝ) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hPowLe hCmult.le) (Nat.cast_nonneg _)
    dsimp [T] at hWBound
    linarith [hZeroCount, hWBound]

end OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H1_R1_H3_R1
