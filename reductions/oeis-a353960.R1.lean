import OMAStatements.S_oeis_a353960
import Mathlib

/-!
Reduction of oeis-a353960: split Sycamore's conjecture into finiteness of
fibers and the C(m) counting formula.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a353960_R1

open OMA.S_oeis_a353960

def H1 : Prop := ∀ m : ℕ, 2 ≤ m → Set.Finite {n : ℕ | 1 ≤ n ∧ a n = m}

def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m →
    C m = A125057 m + ((Nat.divisors m).filter (fun d => 1 < d ∧ d ≤ C (m / d))).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a353960.main := by
  intro h1 h2 m hm
  exact ⟨h1 m hm, h2 m hm⟩

end OMA.R_oeis_a353960_R1
