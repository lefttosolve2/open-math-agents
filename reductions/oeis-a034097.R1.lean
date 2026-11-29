import OMAStatements.S_oeis_a034097
import Mathlib

/-! # Reduction oeis-a034097.R1 - split at n = 100 (bounded table vs tail) -/

namespace OMA.R_oeis_a034097_R1

open OMA.S_oeis_a034097

/-- Bounded range: the assertion holds for every admissible n ≤ 100. -/
def H1 : Prop := ∀ n : ℕ, (100*n).sqrt % 10 = 1 → n ≤ 100 → (∃ lo hi : ℕ, 0 < lo ∧ lo ≤ n ∧ n ≤ hi ∧ (∀ j : ℕ, lo ≤ j → j ≤ hi → (100*j).sqrt % 10 = 1) ∧ (100*(lo-1)).sqrt % 10 ≠ 1 ∧ (100*(hi+1)).sqrt % 10 ≠ 1 ∧ hi+1-lo = (10*n.sqrt+27)/50)

/-- Tail: the assertion for every n > 100. -/
def H2 : Prop := ∀ n : ℕ, 100 < n → (100*n).sqrt % 10 = 1 → (∃ lo hi : ℕ, 0 < lo ∧ lo ≤ n ∧ n ≤ hi ∧ (∀ j : ℕ, lo ≤ j → j ≤ hi → (100*j).sqrt % 10 = 1) ∧ (100*(lo-1)).sqrt % 10 ≠ 1 ∧ (100*(hi+1)).sqrt % 10 ≠ 1 ∧ hi+1-lo = (10*n.sqrt+27)/50)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a034097.main := by
  intro h1 h2 n hn
  rcases Nat.lt_or_ge n 101 with hb | hb
  · exact h1 n hn (by omega)
  · exact h2 n (by omega) hn
end OMA.R_oeis_a034097_R1
