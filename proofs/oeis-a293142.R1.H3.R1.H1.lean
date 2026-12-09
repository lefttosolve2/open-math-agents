import OMAReductions.R_oeis_a293142_R1_H3_R1
import Mathlib

open OMA.S_oeis_a293142

private theorem digits_3121 : Nat.digits 5 3121 = [1, 4, 4, 4, 4] := by
  norm_num

private theorem prime_3121 : Nat.Prime 3121 := by
  norm_num

private theorem prime_1249 : Nat.Prime 1249 := by
  norm_num

private theorem prime_2749 : Nat.Prime 2749 := by
  norm_num

private theorem prime_3049 : Nat.Prime 3049 := by
  norm_num

private theorem prime_3109 : Nat.Prime 3109 := by
  norm_num

theorem OMA.solution : OMA.R_oeis_a293142_R1_H3_R1.H1 := by
  unfold OMA.R_oeis_a293142_R1_H3_R1.H1 S IsCircPrime
  refine ⟨prime_3121, ?_, ?_⟩
  · intro i hi
    rw [digits_3121] at hi ⊢
    have hi5 : i < 5 := by simpa using hi
    interval_cases i
    · simp [List.rotate, Nat.ofDigits]
      exact prime_3121
    · simp [List.rotate, Nat.ofDigits]
      exact prime_1249
    · simp [List.rotate, Nat.ofDigits]
      exact prime_2749
    · simp [List.rotate, Nat.ofDigits]
      exact prime_3049
    · simp [List.rotate, Nat.ofDigits]
      exact prime_3109
  · intro hall
    have h4 : 4 ∈ Nat.digits 5 3121 := by
      rw [digits_3121]
      decide
    have : (4 : ℕ) = 1 := hall 4 h4
    omega
