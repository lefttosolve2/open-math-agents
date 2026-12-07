import OMAReductions.R_oeis_a292794_R1_H2_R1

/-! Any index in [1,n] divides an index in (n/2,n]. Thus this upper
half already generates the whole Fibonacci lcm, and bounds possible
prime indices in the congruence conjecture. -/

namespace OMA.R_oeis_a292794_R1_H2_R1_H1_R1

open OMA.S_oeis_a292794
open scoped BigOperators

def H1 : Prop :=
  ∀ n k : ℕ, 4 ≤ n →
    (∑ i ∈ Finset.Ioc (n / 2) n, i) < k → fibLcm n < Nat.fib k

def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ p : ℕ, p.Prime → n < p → p ≤ n * n →
    p ≤ (∑ i ∈ Finset.Ioc (n / 2) n, i) →
    Nat.fib p ≤ fibLcm n → ¬ (fibLcm n ≡ Nat.fib (p - 1) [MOD Nat.fib p])

theorem main : H1 → H2 → OMA.R_oeis_a292794_R1_H2_R1.H1 := by
  intro size remaining n hn p hp hnp hsq hsize
  by_cases h : p ≤ ∑ i ∈ Finset.Ioc (n / 2) n, i
  · exact remaining n hn p hp hnp hsq h hsize
  · exact ((size n p hn (lt_of_not_ge h)).not_ge hsize).elim

end OMA.R_oeis_a292794_R1_H2_R1_H1_R1
