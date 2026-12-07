import OMAReductions.R_oeis_a241100_R1_H1_R1_H2_R1

/- Split the remaining one-heavy prime question at 104 digits. -/
namespace OMA.R_oeis_a241100_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a241100

def H1 : Prop :=
  ∀ n : ℕ, 70 < n → n ≤ 81 → ∃ p : ℕ,
    IsLeast {q : ℕ | IsCandidate n q} p ∧ n - 1 ≤ (Nat.digits 10 p).count 1

def H2 : Prop :=
  ∀ n : ℕ, 81 < n → n ≤ 93 → ∃ p : ℕ,
    IsLeast {q : ℕ | IsCandidate n q} p ∧ n - 1 ≤ (Nat.digits 10 p).count 1

def H3 : Prop :=
  ∀ n : ℕ, 93 < n → n ≤ 100 → ∃ p : ℕ,
    IsLeast {q : ℕ | IsCandidate n q} p ∧ n - 1 ≤ (Nat.digits 10 p).count 1

def H4 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 104 → ∃ p : ℕ,
    IsLeast {q : ℕ | IsCandidate n q} p ∧ n - 1 ≤ (Nat.digits 10 p).count 1

def H5 : Prop :=
  ∀ n : ℕ, 104 < n → ∃ p : ℕ,
    IsLeast {q : ℕ | IsCandidate n q} p ∧ n - 1 ≤ (Nat.digits 10 p).count 1

theorem main : H1 → H2 → H3 → H4 → H5 → OMA.R_oeis_a241100_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 h5 n hn
  by_cases hc1 : n ≤ 81
  · exact h1 n (by omega) hc1
  by_cases hc2 : n ≤ 93
  · exact h2 n (by omega) hc2
  by_cases hc3 : n ≤ 100
  · exact h3 n (by omega) hc3
  by_cases hc4 : n ≤ 104
  · exact h4 n (by omega) hc4
  exact h5 n (by omega)

end OMA.R_oeis_a241100_R1_H1_R1_H2_R1_H2_R1
