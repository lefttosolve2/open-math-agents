import OMAReductions.R_oeis_a090291_R1

/-!
For a positive exponent n, any Goldbach decomposition of 10^n
has a prime summand greater than every smaller power of ten.
Taking that summand as p gives the least-exponent property.
This reduces the infinite part to Goldbach on powers of ten.
-/

namespace OMA.R_oeis_a090291_R1_H2_R1

open OMA.S_oeis_a090291

/-- Characterize the least-exponent property and supply the finite witnesses. -/
def H1 : Prop :=
  (∀ n : ℕ, 0 < n →
    ((∃ p : ℕ, p.Prime ∧ LeastExp p n) ↔ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=10^n)) ∧
  (∀ n : ℕ, 4 ≤ n → n ≤ 24 → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=10^n)

/-- Goldbach decompositions for the remaining powers of ten. -/
def H2 : Prop :=
  ∀ n : ℕ, 24 < n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=10^n

theorem main : H1 → H2 → OMA.R_oeis_a090291_R1.H2 := by
  intro small tail n hn
  apply (small.1 n (by omega)).2
  by_cases h24 : n ≤ 24
  · exact small.2 n (by omega) h24
  exact tail n (by omega)

end OMA.R_oeis_a090291_R1_H2_R1
