import Mathlib

/-!
# A293979 (PrimeLatz): the trajectory of the map of A174221 enters a loop

Source: https://oeis.org/A293979 and https://oeis.org/A174221
Credit: @theopavlove

A174221 defines the map `primeLatz` used here: it sends `n` to `n / 2` when `n` is even, and
adds to an odd `n` the three smallest primes greater than `n`. So `primeLatz 0 = 0`,
`primeLatz 1 = 1 + 2 + 3 + 5 = 11`, `primeLatz 2 = 1`, `primeLatz 3 = 3 + 5 + 7 + 11 = 26`,
`primeLatz 7 = 7 + 11 + 13 + 17 = 48`, matching the data line of A174221.

A293979 records the orbit of `83` under this map; that particular orbit is eventually periodic
with period 30, from `26` on (A293979, comment). Angelini's *PrimeLatz conjecture*, quoted in
both entries, is that iterating the map from **any** starting value `n >= 0` eventually enters a
loop. For a deterministic self-map of `Nat` this is exactly the statement that some value repeats
along the trajectory, i.e. that there are `i < j` with `primeLatz^[i] n = primeLatz^[j] n`; the
trajectory is then periodic from step `i` on with period `j - i`. No bound on the time to enter
the loop is claimed (the conjecture is open, and the orbit of `83` already needs 16180 steps).
-/

namespace OMA.S_oeis_a293979

/-- The least prime greater than `n`. -/
noncomputable def nextPrime (n : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (n + 1))

/-- The PrimeLatz map of A174221: `n / 2` for even `n`, and `n` plus the three least primes
greater than `n` for odd `n`. -/
noncomputable def primeLatz (n : ℕ) : ℕ :=
  if Even n then n / 2
  else n + nextPrime n + nextPrime (nextPrime n) + nextPrime (nextPrime (nextPrime n))

/-- The PrimeLatz conjecture: from every starting value the trajectory of `primeLatz`
eventually repeats a value, that is, it enters a loop. -/
theorem main : ∀ n : ℕ, ∃ i j : ℕ, i < j ∧ primeLatz^[i] n = primeLatz^[j] n := by
  sorry

end OMA.S_oeis_a293979
