import OMAStatements.S_oeis_a330437
import Mathlib

/-!
Reduction of oeis-a330437: split reach-a-prime by whether the start is
already prime.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a330437_R1

open OMA.S_oeis_a330437

def H1 : Prop := ∀ n : ℕ, 2 ≤ n → Nat.Prime n → ∃ i : ℕ, (step^[i] n).Prime

def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ¬ Nat.Prime n → ∃ i : ℕ, (step^[i] n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a330437.main := by
  intro hp hc n hn
  by_cases h : Nat.Prime n
  · exact hp n hn h
  · exact hc n hn h

end OMA.R_oeis_a330437_R1
