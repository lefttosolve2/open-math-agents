import OMAStatements.S_oeis_a088201
import Mathlib

/-!
Disproof of the second conjecture of OEIS A088201 (so of the conjunction), at the
consecutive primes q = 7673, p = 7681 (the 50th term of A088201 and of A088200).
LQnR(7681) = 7668 and LQnR(7673) = 7670, so the A088200 term is -2, while the A088201
term is 7681 - 7668 = 13, not 5. The LQnR values are checked by `decide +kernel`.
-/

namespace OMA.A088201Disproof

open OMA.S_oeis_a088201

theorem lq7681 : lq 7681 = 7668 := by decide +kernel

theorem lq7673 : lq 7673 = 7670 := by decide +kernel

theorem gap : ∀ r, 7673 < r → r < 7681 → ¬ r.Prime := by
  intro r h1 h2
  interval_cases r <;> norm_num

end OMA.A088201Disproof

open OMA.A088201Disproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a088201.main) := by
  intro h
  have := (h.2 7673 7681 (by norm_num) (by norm_num) (by norm_num) (by norm_num) gap
    (by rw [lq7681, lq7673]; norm_num)).1 (by rw [lq7681, lq7673]; norm_num)
  rw [lq7681] at this
  norm_num at this
