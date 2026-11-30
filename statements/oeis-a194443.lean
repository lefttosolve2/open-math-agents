import Mathlib

/-!
# A194443: Number of toothpicks or D-toothpicks added at n-th stage to the structure of A194442.

Source: https://oeis.org/A194443

The entry's conjecture block is empty. Formalized here: a(2^k) = 2^k, restricted to indices within the listed terms (n <= 67).

Conventions: offset 0. `table` holds the listed terms for n = 0..67 only.
-/

namespace OMA.S_oeis_a194443

/-- Listed terms of A194443 for n = 0..67. -/
def table : List ℕ := [0,1,2,4,4,4,4,7,8,4,4,8,12,8,8,13,16,4,4,8,12,16,16,20,24,12,8,16,28,16,16,25,32,4,4,8,12,16,16,22,32,26,20,24,40,32,40,33,48,20,8,16,28,40,44,50,60,28,16,32,60,32,32,49,64,4,4,8]

/-- Terms of A194443 from the listed table; 0 outside it. -/
def a (n : ℕ) : ℕ := table.getD n 0

/-- For `2^k ≤ 67`, `a(2^k) = 2^k`. -/
theorem main : ∀ k : ℕ, 2^k ≤ 67 → a (2^k) = 2^k := by
  sorry

end OMA.S_oeis_a194443
