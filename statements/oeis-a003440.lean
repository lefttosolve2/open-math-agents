import Mathlib

/-!
# OEIS A003440

Number of binary vectors with restricted repetitions.

Conjecture (R. J. Mathar):
`(n+2)*a(n) + 3*(-n-1)*a(n-1) + (n-2)*a(n-2) + (-n+1)*a(n-3) + 3*(n-4)*a(n-4) + (-n+5)*a(n-5) = 0`.
-/

namespace OMA.S_oeis_a003440

/-- Number of binary vectors with restricted repetitions, using the listed terms. -/
def a (n : ℕ) : ℤ :=
  [1, 1, 3, 7, 17, 42, 104, 259, 648, 1627, 4098, 10350,
   26202, 66471, 168939, 430071, 1096451, 2799072, 7154189,
   18305485, 46885179, 120195301, 308393558, 791882862,
   2034836222, 5232250537, 13462265079, 34657740889,
   89272680921].getD n 0

theorem main : True := by
  sorry

end OMA.S_oeis_a003440
