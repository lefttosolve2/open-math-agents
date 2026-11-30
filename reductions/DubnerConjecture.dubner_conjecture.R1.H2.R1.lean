import OMAReductions.R_DubnerConjecture_dubner_conjecture_R1

-- Reduction DubnerConjecture.dubner_conjecture.R1.H2.R1 of step DubnerConjecture.dubner_conjecture.R1.H2
-- Credit: @Oceanswave

/-!
# Subtraction-Free Lower-Twin-Prime Normalization of Dubner's Conjecture (`DubnerConjecture`)

Eliminates `DubnerConjecture.IsTwinPrime`, `Even n`, and `ℕ`-subtraction `p - 2` from
`OMA.R_DubnerConjecture_dubner_conjecture_R1.H2`: shifts `n = 2 * k` (`5001 ≤ k`) and expresses
every twin prime as `r` or `r + 2` for a lower twin prime (`r.Prime ∧ (r + 2).Prime`), reducing
the sum of two twin primes equivalently to an ordered pair of lower twin primes `r ≤ s` satisfying
`r + s = 2 * k`, `r + s + 2 = 2 * k`, or `r + s + 4 = 2 * k`.
-/

namespace OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R1

def H1 : Prop :=
  (∀ k : ℕ, 5001 ≤ k →
    ∃ r s : ℕ, r ≤ s ∧ r.Prime ∧ (r + 2).Prime ∧ s.Prime ∧ (s + 2).Prime ∧
      (r + s = 2 * k ∨ r + s + 2 = 2 * k ∨ r + s + 4 = 2 * k)) →
  (∀ n : ℕ, 10000 < n → Even n →
    ∃ p q : ℕ, DubnerConjecture.IsTwinPrime p ∧ DubnerConjecture.IsTwinPrime q ∧ p + q = n)

def H2 : Prop :=
  ∀ k : ℕ, 5001 ≤ k →
    ∃ r s : ℕ, r ≤ s ∧ r.Prime ∧ (r + 2).Prime ∧ s.Prime ∧ (s + 2).Prime ∧
      (r + s = 2 * k ∨ r + s + 2 = 2 * k ∨ r + s + 4 = 2 * k)

theorem main : H1 → H2 → OMA.R_DubnerConjecture_dubner_conjecture_R1.H2 :=
  fun h1 h2 => h1 h2

end OMA.R_DubnerConjecture_dubner_conjecture_R1_H2_R1
