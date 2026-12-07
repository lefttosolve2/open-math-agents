import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R1

/- Split the remaining one-heavy prime question at 93 digits. -/
namespace OMA.R_oeis_a241100_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a241100

def H1 : Prop :=
  ∀ n : ℕ, 70 < n → n ≤ 81 → ∃ p : ℕ,
    IsLeast {q : ℕ | IsCandidate n q} p ∧ n - 1 ≤ (Nat.digits 10 p).count 1

def H2 : Prop :=
  ∀ n : ℕ, 81 < n → n ≤ 93 → ∃ p : ℕ,
    IsLeast {q : ℕ | IsCandidate n q} p ∧ n - 1 ≤ (Nat.digits 10 p).count 1

def H3 : Prop :=
  ∀ n : ℕ, 93 < n → ∃ p : ℕ,
    IsLeast {q : ℕ | IsCandidate n q} p ∧ n - 1 ≤ (Nat.digits 10 p).count 1

theorem main : H1 → H2 → H3 → OMA.R_oeis_a241100_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 n hn
  rcases Nat.lt_or_ge 81 n with hprev | hle
  · rcases Nat.lt_or_ge 93 n with hgt | hc
    · exact h3 n hgt
    · exact h2 n hprev hc
  · exact h1 n hn hle

end OMA.R_oeis_a241100_R1_H1_R1_H2_R1_H2_R1
