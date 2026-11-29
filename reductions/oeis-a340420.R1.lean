import OMAStatements.S_oeis_a340420
import Mathlib

/-!
Reduction of oeis-a340420: split starts by the three cases of the map
(even / odd prime / odd composite).
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a340420_R1

open OMA.S_oeis_a340420

def H1 : Prop := ∀ n : ℕ, 1 ≤ n → Even n → ∃ k : ℕ, step^[k] n = 1

def H2 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → Nat.Prime n → ∃ k : ℕ, step^[k] n = 1

def H3 : Prop := ∀ n : ℕ, 1 ≤ n → Odd n → ¬ Nat.Prime n → ∃ k : ℕ, step^[k] n = 1

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a340420.main := by
  intro hEven hPrime hComp n hn
  rcases Nat.even_or_odd n with he | ho
  · exact hEven n hn he
  · by_cases hp : Nat.Prime n
    · exact hPrime n hn ho hp
    · exact hComp n hn ho hp

end OMA.R_oeis_a340420_R1
