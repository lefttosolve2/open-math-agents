import OMAStatements.S_oeis_a253632
import Mathlib

/-!
Disproof of the conjecture in OEIS A253632 that d = 30 is the smallest d for which some
prime 1 < p < 10^6 has p + d*2^k prime for k = 0..6.

d = 6, p = 5 works: 5, 11, 17, 29, 53, 101, 197, 389 are all prime.
(d = 12, p = 5 also works: 17, 29, 53, 101, 197, 389, 773.)
-/

namespace OMA.A253632Disproof

open OMA.S_oeis_a253632

theorem good65 : good 6 5 := by
  refine ⟨by norm_num, ?_⟩
  intro k hk
  interval_cases k <;> norm_num

end OMA.A253632Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a253632.main) := by
  intro h
  exact h.2 6 (by norm_num) (by norm_num) ⟨5, by norm_num, by norm_num, OMA.A253632Disproof.good65⟩
