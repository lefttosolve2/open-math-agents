import OMAReductions.R_oeis_a399052_R1

/-!
The initial part of the tail, from index 41 through 52, admits explicit
even shifts with recursively certified prime values.
-/

namespace OMA.R_oeis_a399052_R1_H2_R1

open OMA.S_oeis_a399052

def H1 : Prop := ∀ n : ℕ, 40 < n → n ≤ 52 → ∃ c, Admissible n c ∧ c < prime n ^ 2

def H2 : Prop := ∀ n : ℕ, 52 < n → ∃ c, Admissible n c ∧ c < prime n ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a399052_R1.H2 := by
  intro hlow htail n hn
  by_cases hb : n ≤ 52
  · exact hlow n hn hb
  · exact htail n (by omega)

end OMA.R_oeis_a399052_R1_H2_R1
