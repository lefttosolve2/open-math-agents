import OMAReductions.R_oeis_a398140_R1
import Mathlib

-- Reduction oeis-a398140.R1.H2.R1 of step oeis-a398140.R1.H2
-- Credit: @shakayami

/-!
# The primes 5 and 7 must divide `m (m+1) (m+2) (m+3)`

Step `H2` of `oeis-a398140.R1` asks that for `m > 200` the product
`N = m (m+1) (m+2) (m+3)` is never prime-complete (`PC N`: with a prime `p ∣ N`, every smaller
prime divides `N`). Four consecutive numbers miss the multiples of `5` exactly when
`m ≡ 1 (mod 5)`, and the multiples of `7` exactly when `m ≡ 1, 2, 3 (mod 7)`.

* `H1`: `m ≡ 1 (mod 5)`, `m > 1`. One of the four numbers is prime to `6`; it is larger than `1`
  and prime to `5`, so it has a prime factor `p ≥ 7`, while `5 ∤ N`. So `N` is not prime-complete.
* `H2`: `m ≡ 1, 2, 3 (mod 7)`, `m > 3`. If `N` were prime-complete, then `7 ∤ N` would make all
  four numbers `5`-smooth. Take the odd `o ≥ 5` with `o, o+1, o+2` among them. The odd numbers
  `o` and `o+2` are coprime, so a prime `3` or `5` dividing `o+1` leaves `o` and `o+2` both powers
  of the other prime, which is impossible. Hence `o+1 = 2^x` with `x ≥ 3`, and `2^x - 1` or
  `2^x + 1` is a power of `5`: but `5^b` is `1` or `5` modulo `24`, never `3` modulo `4` and
  never `17` modulo `24`.
* `H3` (open): the remaining classes, `m ≢ 1 (mod 5)` and `m ≢ 1, 2, 3 (mod 7)`, that is 16 of
  the 35 classes modulo 35.
-/

namespace OMA.R_oeis_a398140_R1_H2_R1

open OMA.S_oeis_a398140

/-- No multiple of `5` among the four numbers. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 < m → m % 5 = 1 → ¬ PC (m * (m + 1) * (m + 2) * (m + 3))

/-- No multiple of `7` among the four numbers. -/
def H2 : Prop :=
  ∀ m : ℕ, 3 < m → (m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3) →
    ¬ PC (m * (m + 1) * (m + 2) * (m + 3))

/-- The open core: both `5` and `7` divide the product. -/
def H3 : Prop :=
  ∀ m : ℕ, 200 < m → m % 5 ≠ 1 → m % 7 ≠ 1 → m % 7 ≠ 2 → m % 7 ≠ 3 →
    ¬ PC (m * (m + 1) * (m + 2) * (m + 3))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a398140_R1.H2 := by
  intro h1 h2 h3 m hlarge _ hpc
  exfalso
  by_cases c5 : m % 5 = 1
  · exact h1 m (by omega) c5 hpc
  by_cases c7 : m % 7 = 1 ∨ m % 7 = 2 ∨ m % 7 = 3
  · exact h2 m (by omega) c7 hpc
  · exact h3 m hlarge c5 (by omega) (by omega) (by omega) hpc

end OMA.R_oeis_a398140_R1_H2_R1
