import OMAReductions.R_oeis_a064807_R1_H2_R2_H1_R1

/-!
The largest prime p of an odd multiperfect number cannot come from
its own geometric factor in the divisor sum. The prime q supplying p
has order at least three modulo p, since q is neither 1 nor −1 there.
-/

namespace OMA.R_oeis_a064807_R1_H2_R2_H1_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ m p : ℕ, Odd m → m ∣ sigma 1 m → p.Prime → p ∣ m →
    (∀ q : ℕ, q.Prime → q ∣ m → q ≤ p) →
    ∃ q r : ℕ, q.Prime ∧ q ∣ m ∧ q < p ∧ 2 ≤ m.factorization q ∧
      3 ≤ r ∧ r ∣ m.factorization q+1 ∧ r ∣ p-1

def H2 : Prop :=
  ∀ m j : ℕ, Odd m → (m % 9 = 2 ∨ m % 9 = 4) → 300 < m →
    (∀ p : ℕ, p.Prime → p ∣ m →
      (∀ q : ℕ, q.Prime → q ∣ m → q ≤ p) →
      ∃ q r : ℕ, q.Prime ∧ q ∣ m ∧ q < p ∧ 2 ≤ m.factorization q ∧
        3 ≤ r ∧ r ∣ m.factorization q+1 ∧ r ∣ p-1) →
    sigma 1 m ≠ 2*j*m

theorem main : H1 → H2 → OMA.R_oeis_a064807_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 m j ho h9 hm he
  have hd : m ∣ sigma 1 m := by rw [he]; exact dvd_mul_left m _
  exact h2 m j ho h9 hm (fun p hp hpd hmax => h1 m p ho hd hp hpd hmax) he

end OMA.R_oeis_a064807_R1_H2_R2_H1_R1_H2_R1
