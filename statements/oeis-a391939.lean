import Mathlib

namespace OMA.S_oeis_a391939

/-- The arithmetic derivative, summing n/p once per occurrence of a prime
factor p. The list is empty for 0 and 1. -/
def derivative (n : ℕ) : ℕ :=
  (n.primeFactorsList.map fun p => n / p).sum

/-- Process the mixed radices 2, 3, 5, and so on in order. -/
noncomputable def encodeAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel+1, index, n =>
    if n = 0 then 1 else
      let p := Nat.nth Nat.Prime index
      p^(n%p) * encodeAux fuel (index+1) (n/p)

/-- A276086 sends each digit to the exponent of its prime radix. Each
nonzero quotient strictly decreases, so n divisions always suffice. -/
noncomputable def primorialExp (n : ℕ) : ℕ := encodeAux n 0 n

def composite (n : ℕ) : Prop := 1 < n ∧ ¬ n.Prime

def inA391939 (n : ℕ) : Prop := composite n ∧ derivative n ≤ primorialExp n

def inA351228 (n : ℕ) : Prop := primorialExp n ≤ derivative n

/-- The conditional identification in the entry. If 6 is the only equality
case, outside 6 the sequence is the composite part of the complement of
A351228. -/
theorem main :
    (∀ n : ℕ, derivative n = primorialExp n → n = 6) →
    ∀ n : ℕ, n ≠ 6 → (inA391939 n ↔ composite n ∧ ¬ inA351228 n) := by
  sorry

end OMA.S_oeis_a391939
