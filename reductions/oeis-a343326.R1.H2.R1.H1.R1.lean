import OMAReductions.R_oeis_a343326_R1_H2_R1

namespace OMA.R_oeis_a343326_R1_H2_R1_H1_R1

/-- Even integers through 20000. -/
def H1 : Prop := ∀ n : ℕ, 800 < n → n ≤ 20000 → Even n →
  ∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧
    (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) / 6 = n

/-- Remaining even integers. -/
def H2 : Prop := ∀ n : ℕ, 20000 < n → Even n →
  ∃ a b c d : ℕ, max b 1 ≤ a ∧ max d 1 ≤ c ∧
    (3 * (a ^ 3 + b ^ 3) + (c ^ 3 + d ^ 3)) / 6 = n

theorem main : H1 → H2 → OMA.R_oeis_a343326_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hn
  exact (le_or_gt n 20000).elim (fun h => h1 n hlo h hn) (fun h => h2 n h hn)

end OMA.R_oeis_a343326_R1_H2_R1_H1_R1
