import OMAReductions.R_oeis_a254573_R1
import Mathlib

-- Sub-reduction oeis-a254573.R1.H2.R1 of H2 of reduction oeis-a254573.R1.
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving both halves closes H2.
--
-- H2 of R1 is the finite check `∀ n, n ∈ {0,1,4,6,10,11,23} → a n = 1` — seven explicit cases.
-- It splits into two halves of independent computations: the small indices {0,1,4,6} and the
-- large ones {10,11,23}.  Each half can be discharged by its own bounded evaluation of `a`.

namespace OMA.R_oeis_a254573_R1_H2_R1

open OMA.S_oeis_a254573

/-- The small indices `{0, 1, 4, 6}`. -/
def H1 : Prop := ∀ n : ℕ, n ∈ ({0, 1, 4, 6} : Finset ℕ) → a n = 1

/-- The large indices `{10, 11, 23}`. -/
def H2 : Prop := ∀ n : ℕ, n ∈ ({10, 11, 23} : Finset ℕ) → a n = 1

theorem main : H1 → H2 → OMA.R_oeis_a254573_R1.H2 := by
  intro h1 h2 n hn
  have hsplit : n ∈ ({0, 1, 4, 6} : Finset ℕ) ∨ n ∈ ({10, 11, 23} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hn ⊢
    omega
  rcases hsplit with h | h
  · exact h1 n h
  · exact h2 n h

end OMA.R_oeis_a254573_R1_H2_R1
