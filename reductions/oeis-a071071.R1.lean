import OMAStatements.S_oeis_a071071

-- Reduction oeis-a071071.R1 of A071071 (Shallit's conjecture on minimal powers of 2 in base 10).
-- Credit: @crapimge
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction of A071071 into a finite verification and the conjecture

`minimalPowersOfTwo` is the set of powers of 2 that contain no other power of 2 as a decimal
subword. Shallit conjectured that it is exactly {1, 2, 4, 8, 65536}. The set equality splits
into the two inclusions:

* H1: the five listed values are minimal powers of 2. This is a finite verification: each is a
  power of 2, and no other power of 2 is a subword of its decimal expansion (for 65536 one checks
  the powers 2^k with 2^k < 10^5, i.e. k <= 16).
* H2: every minimal power of 2 is one of the five listed. This is the open Shallit conjecture.
-/

namespace OMA.R_oeis_a071071_R1

open OMA.S_oeis_a071071

/-- The five listed values are minimal powers of 2 (finite verification). -/
def H1 : Prop := ({1, 2, 4, 8, 65536} : Set ℕ) ⊆ minimalPowersOfTwo

/-- Shallit's conjecture: every minimal power of 2 is one of the five listed. -/
def H2 : Prop := minimalPowersOfTwo ⊆ ({1, 2, 4, 8, 65536} : Set ℕ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a071071.main := by
  intro h1 h2
  exact Set.Subset.antisymm h2 h1

end OMA.R_oeis_a071071_R1
