import OMAReductions.R_oeis_a218867_R1
import Mathlib
namespace OMA.R_oeis_a218867_R1_H1_R1
open OMA.S_oeis_a218867
def H1 : Prop := ∀ n : ℕ, n ≤ 50150 → 50000 < n → n ∉ ({50627, 61127, 66503} : Finset ℕ) → n = 50001 → ∃ p q : ℕ, Counted n p q
def H2 : Prop := ∀ n : ℕ, n ≤ 50150 → 50000 < n → n ∉ ({50627, 61127, 66503} : Finset ℕ) → n ≠ 50001 → ∃ p q : ℕ, Counted n p q
theorem main : H1 → H2 → OMA.R_oeis_a218867_R1.H1 := by
  intro h1 h2 n h50150 h50000 hex
  by_cases h : n = 50001
  · exact h1 n h50150 h50000 hex h
  · exact h2 n h50150 h50000 hex h
end OMA.R_oeis_a218867_R1_H1_R1
