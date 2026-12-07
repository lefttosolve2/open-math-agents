import OMAReductions.R_oeis_a223732_R1

/-!
Use the two sum-of-squares identities obtained by multiplying t + si
by 1 + 2i and 1 − 2i. A common prime in either resulting triple must
divide all of t, s, z or be the exceptional prime 5.
-/

namespace OMA.R_oeis_a223732_R1_H2_R4

open OMA.S_oeis_a223732

def H1 : Prop :=
  ∀ t s z : ℕ, 0 < s → 4*s ≤ t → 2*t+s ≤ z →
    t.gcd (s.gcd z) = 1 →
    (¬ 5 ∣ z ∨ (¬ 5 ∣ t-2*s) ∧ (¬ 5 ∣ t+2*s)) →
    ¬ IsTerm (5*(t^2+s^2)+z^2)

def H2 : Prop :=
  ∀ n : ℕ, 3000 < n →
    (¬ ∃ t s z : ℕ, 0 < s ∧ 4*s ≤ t ∧ 2*t+s ≤ z ∧ t.gcd (s.gcd z) = 1 ∧
      (¬ 5 ∣ z ∨ (¬ 5 ∣ t-2*s) ∧ (¬ 5 ∣ t+2*s)) ∧ n = 5*(t^2+s^2)+z^2) →
    ¬ IsTerm n

theorem main : H1 → H2 → OMA.R_oeis_a223732_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : ∃ t s z : ℕ, 0 < s ∧ 4*s ≤ t ∧ 2*t+s ≤ z ∧ t.gcd (s.gcd z) = 1 ∧
      (¬ 5 ∣ z ∨ (¬ 5 ∣ t-2*s) ∧ (¬ 5 ∣ t+2*s)) ∧ n = 5*(t^2+s^2)+z^2
  · obtain ⟨t, s, z, hs, ht, hz, hg, h5, rfl⟩ := h
    exact h1 t s z hs ht hz hg h5
  · exact h2 n hn h

end OMA.R_oeis_a223732_R1_H2_R4
