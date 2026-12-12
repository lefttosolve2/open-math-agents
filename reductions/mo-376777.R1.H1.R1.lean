import OMAReductions.R_mo_376777_R1
import Mathlib

/-! Split at the least positive m. -/

namespace OMA.R_mo_376777_R1_H1_R1

open OMA.S_mo_376777
open ArithmeticFunction

def H1 : Prop := ∀ m n : ℕ, 0 < m → 0 < n → m = 1 →
    Nat.totient (m ^ 2) * sigma 1 (m ^ 2) = Nat.totient (n ^ 2) * sigma 1 (n ^ 2) → m = n
def H2 : Prop := ∀ m n : ℕ, 0 < m → 0 < n → m ≠ 1 →
    Nat.totient (m ^ 2) * sigma 1 (m ^ 2) = Nat.totient (n ^ 2) * sigma 1 (n ^ 2) → m = n
theorem main : H1 → H2 → OMA.R_mo_376777_R1.H1 := by
  intro hA hB m n hm hn heq
  by_cases h : m = 1
  · exact hA m n hm hn h heq
  · exact hB m n hm hn h heq
end OMA.R_mo_376777_R1_H1_R1
