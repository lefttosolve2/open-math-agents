import OMAStatements.S_oeis_a271026
import Mathlib

/-!
Reduction of oeis-a271026: split positivity and uniqueness-of-a=1 parts.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a271026_R1

open OMA.S_oeis_a271026

def H1 : Prop := ∀ n : ℕ, 0 < a n

def H2 : Prop :=
  ∀ n : ℕ, a n = 1 →
    n ∈ ({0, 47, 61, 62, 112, 175, 448, 573, 714, 1073, 1175, 1839, 2167, 8043, 13844} : Finset ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a271026.main := by
  intro hpos huniq n
  exact ⟨hpos n, fun h1 => huniq n h1⟩

end OMA.R_oeis_a271026_R1
