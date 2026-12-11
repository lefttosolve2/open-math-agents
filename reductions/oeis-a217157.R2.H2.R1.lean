import OMAReductions.R_oeis_a217157_R2

namespace OMA.R_oeis_a217157_R2_H2_R1

def H1 : Prop :=
  ∀ n a shift : ℕ,
    10 ^ 6 ≤ n →
    n % 2 = 1 →
    10000 ≤ a →
    a < 50000 →
    a * 10 ^ shift ≤ n →
    n < (a + 1) * 10 ^ shift →
    sixDigitTest (n % 10 ^ 6) = false →
    prefixTest a = false →
    ∃ k, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

def H2 : Prop :=
  ∀ n a shift : ℕ,
    10 ^ 6 ≤ n →
    n % 2 = 1 →
    50000 ≤ a →
    a < 100000 →
    a * 10 ^ shift ≤ n →
    n < (a + 1) * 10 ^ shift →
    sixDigitTest (n % 10 ^ 6) = false →
    prefixTest a = false →
    ∃ k, 1 ≤ k ∧ k ≤ 15 ∧ HasRepeatedDigit (n ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a217157_R2.H2 := by
  intro h1 h2 n a shift hn hodd ha1 ha2 hlo hhi hsix hpref
  by_cases hmid : a < 50000
  · exact h1 n a shift hn hodd ha1 hmid hlo hhi hsix hpref
  · have ha50 : 50000 ≤ a := Nat.le_of_not_lt hmid
    exact h2 n a shift hn hodd ha50 ha2 hlo hhi hsix hpref

end OMA.R_oeis_a217157_R2_H2_R1
