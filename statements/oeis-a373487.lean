import Mathlib

namespace OMA.S_oeis_a373487

/-- The primorial base weight of the digit indexed by the prime p. -/
def weight (p : ℕ) : ℕ :=
  ((List.range p).filter fun q => decide q.Prime).prod

/-- A276085 is fully additive, with prime values given by weight. -/
def primorialLog (factors : List ℕ) : ℕ := (factors.map weight).sum

/-- A003415 on the number given by this list of prime factors, with
multiplicity. -/
def derivative (factors : List ℕ) : ℕ :=
  (factors.map fun p => factors.prod / p).sum

/-- The conjecture from A380527 cited in this entry. A valid digit list
encodes the sorted prime factorization of A276086(k), and its primorial
log is k. The count bound guarantees valid digits. Membership of k in
A276156 means that these digits are all zero or one. -/
theorem main :
    ∀ factors : List ℕ, (∀ p ∈ factors, p.Prime) →
      (∀ p ∈ factors, factors.count p < p) →
      derivative factors ∣ primorialLog factors → factors.Nodup := by
  sorry

end OMA.S_oeis_a373487
