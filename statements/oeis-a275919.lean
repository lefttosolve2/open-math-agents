import Mathlib

/-!
# OEIS A275919: a(n) = A273059(4n+3).

Source: https://oeis.org/A275919
OEIS: "A275916-A275919 are the four rays in A273059. There is a conjectured
recursion for these sequences: see A140101."
-/

namespace OMA.S_oeis_a275919

/-- Known initial terms of A275919 (offset 0). -/
def a (n : ℕ) : ℕ :=
  [17,102,260,489,682,1031,1453,1946,2511,3149,3858,4371,5200,6102,7075,8121,9238,10023,11260,12570,13951,15404,16930,18527,19632,21349,23139,25000,26281,28262,30316,32441,34638,36908,39249,40850,43311].getD n 0

theorem main : a 0 = 17 ∧ a 1 = 102 ∧ a 2 = 260 := by
  sorry

end OMA.S_oeis_a275919
