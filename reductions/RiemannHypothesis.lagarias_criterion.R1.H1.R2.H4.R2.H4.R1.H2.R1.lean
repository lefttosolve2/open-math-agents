import OMAReductions.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1
import Mathlib

/- Copyright (c) 2026 Jonas Whidden. All rights reserved.
Adapted from kimihiro64/Robin1984 (Apache-2.0) directly at height `74500 ≤ H`. -/
namespace OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H2_R1
open Finset Real

/-- Analytic Abel-summation lower bound for the prime-square block under RH for `74500 ≤ H`. -/
def H1 : Prop :=
  RiemannHypothesis → ∀ H : ℝ, 74500 ≤ H →
    let s := Real.sqrt (2 * H)
    let b := H / 2
    let err := (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
      (b ^ ((1 / 2 : ℝ) - 2) * (Real.log b)⁻¹ *
        (2 + (Real.log b)⁻¹ + 4 / (3 * (Real.log b) ^ 2)))
    let L := 2 * s ^ (-(1 : ℝ)) * (Real.log s)⁻¹ -
      s ^ (-(1 : ℝ)) * ((Real.log s) ^ 2)⁻¹ -
      (9 / 4 : ℝ) * s ^ (-(3 / 2 : ℝ)) * (Real.log s)⁻¹ -
      Real.log (2 * Real.pi) * s ^ (-(2 : ℝ)) * (Real.log s)⁻¹ -
      2 * b ^ (-(1 : ℝ)) * (Real.log b)⁻¹ - err
    L ≤ Chebyshev.theta s / (s ^ 2 * Real.log s) +
      ∑ p ∈ (Finset.Ioc ⌊s⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ ^ 2

/-- Explicit numerical estimate for the scalar lower bound at `74500 ≤ H`. -/
def H2 : Prop :=
  ∀ H : ℝ, 74500 ≤ H →
    let s := Real.sqrt (2 * H)
    let b := H / 2
    let err := (Real.eulerMascheroniConstant + 2 - Real.log (4 * Real.pi)) *
      (b ^ ((1 / 2 : ℝ) - 2) * (Real.log b)⁻¹ *
        (2 + (Real.log b)⁻¹ + 4 / (3 * (Real.log b) ^ 2)))
    let L := 2 * s ^ (-(1 : ℝ)) * (Real.log s)⁻¹ -
      s ^ (-(1 : ℝ)) * ((Real.log s) ^ 2)⁻¹ -
      (9 / 4 : ℝ) * s ^ (-(3 / 2 : ℝ)) * (Real.log s)⁻¹ -
      Real.log (2 * Real.pi) * s ^ (-(2 : ℝ)) * (Real.log s)⁻¹ -
      2 * b ^ (-(1 : ℝ)) * (Real.log b)⁻¹ - err
    (113 / 50 : ℝ) * (H ^ (-(1 / 2 : ℝ)) * (Real.log H)⁻¹) ≤ L

/-- Split the finite prime sum at `s` and bound each minimum on its own range. -/
def H3 : Prop :=
  ∀ H s b : ℝ, 1 < H → 1 < s → s ≤ b → H * Real.log H ≤ s ^ 2 * Real.log s →
    Chebyshev.theta s / (s ^ 2 * Real.log s) +
      ∑ p ∈ (Finset.Ioc ⌊s⌋₊ ⌊b⌋₊).filter Nat.Prime, (p : ℝ)⁻¹ ^ 2 ≤
      ∑ p ∈ Nat.primesLE ⌊b⌋₊, min (Real.log (p : ℝ) / (H * Real.log H)) ((p : ℝ)⁻¹ ^ 2)

theorem main : H1 → H2 → H3 → OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1.H2 := by
  intro analytic scalar split rh H hH
  have hs := Real.sq_sqrt (show 0 ≤ 2 * H by linarith)
  have hnon := Real.sqrt_nonneg (2 * H)
  have hlow : 1 < Real.sqrt (2 * H) := by nlinarith
  have hhi : Real.sqrt (2 * H) ≤ H / 2 := by
    nlinarith [mul_nonneg (show 0 ≤ H by linarith) (show 0 ≤ H - 8 by linarith)]
  have hlog : Real.log (Real.sqrt (2 * H)) = (Real.log 2 + Real.log H) / 2 := by
    rw [Real.log_sqrt (by linarith), Real.log_mul (by norm_num) (by linarith)]
  have hden : H * Real.log H ≤ Real.sqrt (2 * H) ^ 2 * Real.log (Real.sqrt (2 * H)) := by
    rw [hs, hlog]
    nlinarith [mul_nonneg (show 0 ≤ H by linarith) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
  exact (scalar H hH).trans ((analytic rh H hH).trans
    (split H _ _ (by linarith) hlow hhi hden))

end OMA.R_RiemannHypothesis_lagarias_criterion_R1_H1_R2_H4_R2_H4_R1_H2_R1
