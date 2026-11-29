import Mathlib

namespace OMA.S_oeis_a212814

/-- Add one allowed prime denomination, updating counts in increasing order. -/
def addPrime (n : ℕ) (counts : Array ℕ) (p : ℕ) : Array ℕ :=
  ((List.range (n + 1 - p)).map (· + p)).foldl
    (fun ways k => ways.set! k (ways[k]! + ways[k - p]!)) counts

/-- A000607: partitions into primes, with summands unordered and repetition allowed. -/
def primePartitions (n : ℕ) : ℕ :=
  let primes := (List.range (n + 1)).filter (fun p => decide (Nat.Prime p))
  let empty := (Array.replicate (n + 1) 0).set! 0 1
  (primes.foldl (addPrime n) empty)[n]!

theorem main :
    ([8, 10, 13, 19, 23, 26, 27, 39, 44, 47, 53].map primePartitions).sum = 2632 ∧
    ([6, 9, 11].map primePartitions).sum = 12 := by
  sorry

end OMA.S_oeis_a212814
