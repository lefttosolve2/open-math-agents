import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2
import Mathlib

/-!
Step `Erdos396.erdos_396.R1.H2.R1.H2.R1.H2.R2.H2.R2.H1`.

Erdos 396 coefficient invariant on `i < 18`: `19 ≤ (2431 * 18!) / (i + 1)` and every prime
`q ≤ 17` divides that quotient (2431 = 11 * 13 * 17 restores the large primes that
`18! / (i + 1)` can lose). Both parts are literal computations: `interval_cases` splits `i` and
`q`, a non-prime `q` contradicts `q.Prime` by `decide`, and each divisibility is decided on
explicit integers below `10 ^ 19`.

-/

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 400000 in
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro i hi
  constructor
  · interval_cases i <;> decide
  · intro q hq hq17
    interval_cases q
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · decide
  · decide
  · exact absurd hq (by decide)
  · decide
  · exact absurd hq (by decide)
  · decide
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · decide
  · exact absurd hq (by decide)
  · decide
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · exact absurd hq (by decide)
  · decide
