import OMAStatements.S_oeis_a224254

-- Reduction oeis-a224254.R2 of A224254: Full cycle lengths in the Collatz (3x+1) problem when the
-- negative integers are used.
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- The statement is an iff over an explicit finite set, so the natural split is by direction:
--   H1 (⇐) is finite: an explicit orbit of exact period L for each of L = 1, 2, 3, 5, 18.
--   H2 (⇒) is the content: no other positive L admits an orbit of exact period L.
-- Both directions are closed statements about `IsFullCycleLength`, and `main` is a case bash.

namespace OMA.R_oeis_a224254_R2

open OMA.S_oeis_a224254

/-- Every member of the listed set really is a full cycle length. -/
def H1 : Prop :=
  IsFullCycleLength 1 ∧ IsFullCycleLength 2 ∧ IsFullCycleLength 3 ∧
    IsFullCycleLength 5 ∧ IsFullCycleLength 18

/-- No positive integer outside the listed set is a full cycle length. -/
def H2 : Prop :=
  ∀ L : ℕ, 0 < L → IsFullCycleLength L → L = 1 ∨ L = 2 ∨ L = 3 ∨ L = 5 ∨ L = 18

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a224254.main := by
  intro h1 h2 L hL
  constructor
  · exact h2 L hL
  · intro h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact h1.1
    · exact h1.2.1
    · exact h1.2.2.1
    · exact h1.2.2.2.1
    · exact h1.2.2.2.2

end OMA.R_oeis_a224254_R2
