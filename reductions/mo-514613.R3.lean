import OMAStatements.S_mo_514613

namespace OMA.R_mo_514613_R3

open OMA.S_mo_514613

/-- Every prime-difference matrix of order 4 through 196 is nonsingular. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n → n ≤ 196 → (A n).det ≠ 0

/-- The remaining matrices have order strictly greater than 196. -/
def H2 : Prop := ∀ n : ℕ, 196 < n → (A n).det ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_514613.main := by
  intro finite tail n hn
  by_cases small : n ≤ 196
  · exact finite n hn small
  · exact tail n (by omega)

end OMA.R_mo_514613_R3
