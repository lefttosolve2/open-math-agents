import OMAStatements.S_oeis_a225522
import Mathlib

/-!
Reduction of oeis-a225522: parity split on n.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a225522_R1

open OMA.S_oeis_a225522

def H1 : Prop := ∀ n : ℕ, 1 < n → Even n → Set.Finite {m : ℕ | Odd m ∧ 2 ^ (n + 1) + 1 < m ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q * 2 ^ n}

def H2 : Prop := ∀ n : ℕ, 1 < n → Odd n → Set.Finite {m : ℕ | Odd m ∧ 2 ^ (n + 1) + 1 < m ∧
    ¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q * 2 ^ n}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a225522.main := by
  intro he ho n h0
  rcases Nat.even_or_odd n with h | h
  · exact he n h0 h
  · exact ho n h0 h

end OMA.R_oeis_a225522_R1
