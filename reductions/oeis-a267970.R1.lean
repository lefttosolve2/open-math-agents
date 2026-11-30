import OMAStatements.S_oeis_a267970
import Mathlib

/-!
Reduction of oeis-a267970: split the finite list of non-repeating starts into
two Finset halves.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a267970_R1

open OMA.S_oeis_a267970

def H1 : Prop :=
  ∀ n ∈ ({7, 9, 11, 14, 18, 21, 22, 23, 25, 28, 29, 31} : Finset ℕ),
    Function.Injective (fun k : ℕ => T^[k] n)

def H2 : Prop :=
  ∀ n ∈ ({35, 36, 37, 39, 41, 42, 44, 45, 46, 47, 49} : Finset ℕ),
    Function.Injective (fun k : ℕ => T^[k] n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a267970.main := by
  intro h1 h2 n hn
  have : n ∈ ({7, 9, 11, 14, 18, 21, 22, 23, 25, 28, 29, 31} : Finset ℕ) ∨
      n ∈ ({35, 36, 37, 39, 41, 42, 44, 45, 46, 47, 49} : Finset ℕ) := by
    fin_cases hn <;> simp
  rcases this with h | h
  · exact h1 n h
  · exact h2 n h

end OMA.R_oeis_a267970_R1
