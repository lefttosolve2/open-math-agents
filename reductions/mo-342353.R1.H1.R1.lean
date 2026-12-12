import OMAReductions.R_mo_342353_R1
import Mathlib

/-! Split at the least admissible odd n. -/

namespace OMA.R_mo_342353_R1_H1_R1

def H1 : Prop := ∀ n : ℕ, 1 < n → Odd n → n = 3 → ((Nat.choose (n - 1) ((n - 1) / 2) : ℤ) ≡ (-1) ^ ((n - 1) / 2) * 4 ^ (n - 1) [ZMOD (n : ℤ) ^ 3]) → ∀ p : ℕ, p.Prime → p ∣ n → ∀ i : ℕ,
          ((n-1)/2) / p^i % p ≤ (n-1) / p^i % p
def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → n ≠ 3 → ((Nat.choose (n - 1) ((n - 1) / 2) : ℤ) ≡ (-1) ^ ((n - 1) / 2) * 4 ^ (n - 1) [ZMOD (n : ℤ) ^ 3]) → ∀ p : ℕ, p.Prime → p ∣ n → ∀ i : ℕ,
          ((n-1)/2) / p^i % p ≤ (n-1) / p^i % p
theorem main : H1 → H2 → OMA.R_mo_342353_R1.H1 := by
  intro hA hB n h1 hodd
  by_cases h : n = 3
  · exact hA n h1 hodd h
  · exact hB n h1 hodd h
end OMA.R_mo_342353_R1_H1_R1
