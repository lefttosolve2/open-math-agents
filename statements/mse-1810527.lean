import Mathlib

/-!
# Three-digit primes below 200 with two equal digits

The question asks how many three-digit primes less than `200` have two digits the same.
Formalized here: among primes `n` with `100 ≤ n < 200`, exactly `7` have two equal digits (hundreds, tens, units).

Source: https://math.stackexchange.com/questions/1810527
-/

namespace OMA.S_mse_1810527

theorem main : ((Finset.Ico 100 200).filter (fun n : ℕ => n.Prime ∧ (n / 100 = n / 10 % 10 ∨ n / 10 % 10 = n % 10 ∨ n / 100 = n % 10))).card = 7 := by
  sorry

end OMA.S_mse_1810527
