import OMAReductions.R_oeis_a292794_R1_H2_R1

/-! Cassini's identity splits the twice-prime congruence into a residue
minus one modulo the Fibonacci factor and a residue one modulo the Lucas
factor. The factors are coprime at every prime index greater than three. -/

namespace OMA.R_oeis_a292794_R1_H2_R1_H2_R1

open OMA.S_oeis_a292794

def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ A : ℕ,
    (A ≡ Nat.fib (2*p-1) [MOD Nat.fib (2*p)]) ↔
      (Nat.fib p ∣ A+1) ∧ (A ≡ 1 [MOD Nat.fib (p-1) + Nat.fib (p+1)])

def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ p : ℕ, p.Prime → n < p → 2*p ≤ n*n →
    Nat.fib (2*p) ≤ fibLcm n →
    ¬ ((Nat.fib p ∣ fibLcm n + 1) ∧
       (fibLcm n ≡ 1 [MOD Nat.fib (p-1) + Nat.fib (p+1)]))

theorem main : H1 → H2 → OMA.R_oeis_a292794_R1_H2_R1.H2 := by
  intro classify residual n hn p hp hnp hs hsize hbad
  exact residual n hn p hp hnp hs hsize ((classify p hp (by omega) _).1 hbad)

end OMA.R_oeis_a292794_R1_H2_R1_H2_R1
