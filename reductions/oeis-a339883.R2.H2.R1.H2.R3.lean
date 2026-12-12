import OMAReductions.R_oeis_a339883_R2_H2_R1

/-!
A repeated prime on one side must appear in the other totient through
a prime predecessor q−1. The oddness and classes modulo 3 force q to
lie in the progression 2p+1 modulo 6p.
-/

namespace OMA.R_oeis_a339883_R2_H2_R1_H2_R3

def H1 : Prop :=
  ∀ m : ℕ, Odd m →
    (∀ p : ℕ, p.Prime → p ∣ m → p%3=2) →
    (∀ p : ℕ, p.Prime → p ∣ m+6 → p%3=2) →
    m.totient = (m+6).totient →
    (∀ p : ℕ, p.Prime → p^2 ∣ m →
      ∃ q t : ℕ, q.Prime ∧ q ∣ m+6 ∧ q = 6*p*t + 2*p + 1) ∧
    (∀ p : ℕ, p.Prime → p^2 ∣ m+6 →
      ∃ q t : ℕ, q.Prime ∧ q ∣ m ∧ q = 6*p*t + 2*p + 1)

def H2 : Prop :=
  ∀ m : ℕ, Odd m → 1000 < m → ¬ 3 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → p%3=2) →
    (∀ p : ℕ, p.Prime → p ∣ m+6 → p%3=2) →
    (∀ p : ℕ, p.Prime → p^2 ∣ m →
      ∃ q t : ℕ, q.Prime ∧ q ∣ m+6 ∧ q = 6*p*t + 2*p + 1) →
    (∀ p : ℕ, p.Prime → p^2 ∣ m+6 →
      ∃ q t : ℕ, q.Prime ∧ q ∣ m ∧ q = 6*p*t + 2*p + 1) →
    m.totient ≠ (m+6).totient

theorem main : H1 → H2 → OMA.R_oeis_a339883_R2_H2_R1.H2 := by
  intro h1 h2 m ho hm h3 hleft hright he
  have ⟨hl,hr⟩ := h1 m ho hleft hright he
  exact h2 m ho hm h3 hleft hright hl hr he

end OMA.R_oeis_a339883_R2_H2_R1_H2_R3
