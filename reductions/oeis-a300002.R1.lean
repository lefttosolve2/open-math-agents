import OMAStatements.S_oeis_a300002
import Mathlib

/-!
Reduction of oeis-a300002: split injectivity from surjectivity for lex-earliest
polynomial-collision-free sequences.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a300002_R1

open OMA.S_oeis_a300002

def H1 : Prop := ∀ a : ℕ → ℕ, IsLexEarliest a → Function.Injective a

def H2 : Prop := ∀ a : ℕ → ℕ, IsLexEarliest a → ∀ y : ℕ, 1 ≤ y → ∃ n : ℕ, a n = y

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a300002.main := by
  intro h1 h2 a ha
  exact ⟨h1 a ha, h2 a ha⟩

end OMA.R_oeis_a300002_R1
