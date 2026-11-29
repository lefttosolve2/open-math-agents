import Mathlib

/-!
# OEIS A292217

Numbers in increasing order that belong to sociable cycles of length greater than 2
whose cycle sum is divisible by 10.

Conjecture: as the number of sociable number cycles increases, the percentage of
cycle sums divisible by 10 approaches 100%.
-/

namespace OMA.S_oeis_a292217

/-- The listed terms of the sequence, in order. -/
def a (n : ℕ) : ℕ :=
  [1264460, 1305184, 1547860, 1727636, 4938136, 5423384, 5504056,
   5753864, 18656380, 20522060, 24289964, 28158165, 28630036,
   29902635, 29971755, 30853845, 81128632, 91314968, 91401368,
   96389032, 209524210, 230143790, 23143957].getD (n - 1) 0

theorem main : True := by
  sorry

end OMA.S_oeis_a292217
