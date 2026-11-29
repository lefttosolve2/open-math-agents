import OMAStatements.S_oeis_a100952
import Mathlib

/-!
Reduction of oeis-a100952: split Zumkeller completeness into a finite window and the open tail.
-/
-- Credit: @josephabickel

namespace OMA.R_oeis_a100952_R1

open OMA.S_oeis_a100952

/-- Finite window: every n ≤ 10000 outside knownTerms is representable. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 10000 → n ∉ knownTerms → Representable n

/-- Open tail: every n > 10000 is representable. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n → Representable n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a100952.main := by
  intro h1 h2 n hn hnr
  by_cases hwin : n ≤ 10000
  · by_cases hin : n ∈ knownTerms
    · exact hin
    · exact False.elim (hnr (h1 n hn hwin hin))
  · exact False.elim (hnr (h2 n (by omega)))

end OMA.R_oeis_a100952_R1
