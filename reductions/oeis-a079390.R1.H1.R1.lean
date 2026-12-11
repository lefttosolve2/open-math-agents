import OMAReductions.R_oeis_a079390_R1
import Mathlib
namespace OMA.R_oeis_a079390_R1_H1_R1

open OMA.S_oeis_a079390
def H1 : Prop := ∀ n : ℕ, 2 < n →
    ((n.Prime ∧ (n + 2).Prime) → ∀ m, 1 ≤ m → m < n → a m < a n)
def H2 : Prop := ∀ n : ℕ, 2 < n →
    ((∀ m, 1 ≤ m → m < n → a m < a n) → n % 2 = 1)
theorem main : H1 → H2 → OMA.R_oeis_a079390_R1.H1 := by
  intro h1 h2 n h2n
  exact ⟨h1 n h2n, h2 n h2n⟩
end OMA.R_oeis_a079390_R1_H1_R1
