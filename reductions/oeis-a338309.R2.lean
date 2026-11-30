import OMAStatements.S_oeis_a338309
import Mathlib

/-!
Reduction of oeis-a338309: split existence of the greedy semiprime sequence from
surjectivity onto all semiprimes.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a338309_R2

open OMA.S_oeis_a338309

def H1 : Prop := ∃ a : ℕ+ → ℕ, IsA338309 a

def H2 : Prop := ∀ a : ℕ+ → ℕ, IsA338309 a →
    ∀ m : ℕ, m.IsSemiprime → ∃ n : ℕ+, a n = m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338309.main := by
  intro ⟨a, ha⟩ h2
  exact ⟨a, ha, h2 a ha⟩

end OMA.R_oeis_a338309_R2
