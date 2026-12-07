import OMAReductions.R_oeis_a393029_R1_H2_R1

/-! Separate a finite range tested by the square-tail construction. -/

namespace OMA.R_oeis_a393029_R1_H2_R1_H2_R1

open OMA.S_oeis_a393029

/-- The finite range in which three representations can be exhibited. -/
def H1 : Prop := ∀ n : ℕ, 3199 < n → n ≤ 10000 → ways n ≠ 2

/-- The remaining range beyond the finite certificate. -/
def H2 : Prop := ∀ n : ℕ, 10000 < n → ways n ≠ 2

theorem main : H1 → H2 → OMA.R_oeis_a393029_R1_H2_R1.H2 := by
  intro finite tail n hn
  by_cases hu : n ≤ 10000
  · exact finite n hn hu
  · exact tail n (by omega)

end OMA.R_oeis_a393029_R1_H2_R1_H2_R1
