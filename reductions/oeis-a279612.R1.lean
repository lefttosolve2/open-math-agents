import OMAStatements.S_oeis_a279612
import Mathlib

/-!
Reduction of oeis-a279612: split positivity and uniqueness-of-a=1 parts.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a279612_R1

open OMA.S_oeis_a279612

def H1 : Prop := ∀ n : ℕ, 0 < n → 0 < a n

def H2 : Prop :=
  ∀ n : ℕ, 0 < n → a n = 1 →
    ∃ k m : ℕ, m ∈ ({1, 2, 3, 6, 7, 8, 12, 15, 27, 31, 47, 72, 76, 92, 111, 127} : Finset ℕ) ∧
      n = 16 ^ k * m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a279612.main := by
  intro hpos huniq n hn
  exact ⟨hpos n hn, fun h1 => huniq n hn h1⟩

end OMA.R_oeis_a279612_R1
