import Mathlib.Computability.RE
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.PrimeFin

namespace OMA.S_oeis_a216227

def greatestPrimeFactor (n : ℕ) : ℕ :=
  n.primeFactors.sup id

/-- Product of the first `n` terms of the second Euclid–Mullin sequence. -/
def mullinProduct : ℕ → ℕ
  | 0 => 1
  | n + 1 =>
    let prev := mullinProduct n
    prev * greatestPrimeFactor (prev + 1)

/-- The set of primes omitted by the second Euclid–Mullin sequence is
recursively enumerable. Sources https://oeis.org/A216227 and
https://arxiv.org/abs/1107.3318 (Mullin's second question). -/
theorem main :
    REPred (fun p : ℕ => p.Prime ∧
      ∀ n : ℕ, p ≠ greatestPrimeFactor (mullinProduct n + 1)) := by
  sorry

end OMA.S_oeis_a216227
