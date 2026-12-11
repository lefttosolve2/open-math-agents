import OMAReductions.R_oeis_a326042_R1
import Mathlib

-- Sub-reduction oeis-a326042.R1.H2.R1 of H2 of reduction oeis-a326042.R1.
-- Credit: @thread3d
-- Each H becomes its own step once this file is accepted. Proving all of them closes H2.
--
-- H2 of R1 is the open tail `∀ n > 5000, a n = n → n = 1`.  The natural split is by the parity of `n`,
-- because `a = A064989 ∘ sigma ∘ A003961` treats the prime 2 very differently from the odd primes:
-- `A064989` **drops** the factor 2 entirely, so `a n` for even `n` carries no information about the
-- 2-adic valuation of `n`.  The two halves are therefore genuinely different problems.

namespace OMA.R_oeis_a326042_R1_H2_R1

open OMA.S_oeis_a326042

/-- Even `n` above the finite range. -/
def H1 : Prop := ∀ n : ℕ, 5000 < n → Even n → a n = n → n = 1

/-- Odd `n` above the finite range. -/
def H2 : Prop := ∀ n : ℕ, 5000 < n → Odd n → a n = n → n = 1

theorem main : H1 → H2 → OMA.R_oeis_a326042_R1.H2 := by
  intro h1 h2 n hn ha
  by_cases he : Even n
  · exact h1 n hn he ha
  · exact h2 n hn (Nat.not_even_iff_odd.mp he) ha

end OMA.R_oeis_a326042_R1_H2_R1
