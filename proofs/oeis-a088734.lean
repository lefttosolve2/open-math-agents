import OMAStatements.S_oeis_a088734
import Mathlib

/-!
Disproof of the conjecture of OEIS A088734 that 2, 3, 5, 7, 11, 13, 17, 19 are the only
1 and 2 digit terms.

Take m = 1514, so 2m = 3028. The primes 2 and 3 give 2^2 = 4 < 3028 and 3^3 = 27 < 3028,
so they produce no positive value; the prime 5 gives 5^5 - 3028 = 3125 - 3028 = 97, which
is prime. Hence 97 is the term belonging to m = 1514, it has two digits and it is not in
the list. (The listed data already contain the two digit term 23 for m = 2.)
-/

namespace OMA.A088734Disproof

open OMA.S_oeis_a088734

theorem term97 : IsTerm 97 := by
  refine ⟨1514, 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro q hq hqp
  interval_cases q <;> norm_num at *

end OMA.A088734Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088734.main) := by
  intro h
  have := h 97 OMA.A088734Disproof.term97 (by norm_num)
  simp at this
