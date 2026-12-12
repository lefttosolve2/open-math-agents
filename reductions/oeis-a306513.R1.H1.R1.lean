import OMAReductions.R_oeis_a306513_R1
import Mathlib

/-! Split at the least positive n. -/

namespace OMA.R_oeis_a306513_R1_H1_R1
def H1 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 300 → n = 1 → ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n
def H2 : Prop := ∀ n : ℕ, 1 ≤ n → n ≤ 300 → n ≠ 1 → ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n
theorem main : H1 → H2 → OMA.R_oeis_a306513_R1.H1 := by
  intro hA hB n hn h300
  by_cases h : n = 1
  · exact hA n hn h300 h
  · exact hB n hn h300 h
end OMA.R_oeis_a306513_R1_H1_R1
