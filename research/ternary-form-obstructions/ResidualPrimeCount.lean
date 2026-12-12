import ResidualValuationLayers
import TernaryObstructionCount

namespace TernaryObstructions

/-- Every exceptional number from 125·41² onward has at least 19 distinct
actual obstruction primes. The two specified residues modulo 3 sharpen this
lower bound to 24 and 30. -/
theorem actual_obstruction_prime_count {n : ℕ} (hn : n%8=7) (large : 210125≤n)
    (bad : ¬∃ x y z : ℕ, n=x^2+y^2+125*z^2) :
    19 ≤ (oddValuationPrimes n).card ∧
      (n%3=0 → 24 ≤ (oddValuationPrimes n).card) ∧
      (n%3=1 → 30 ≤ (oddValuationPrimes n).card) := by
  have double := (doubly_obstructs_iff_nonrepresentation hn).2 bad
  exact two_cover_valuation_lower_bounds n (oddValuationPrimes n) double.1
    (local_obstruction_rows large double)

end TernaryObstructions
