import OMAStatements.S_oeis_a037197

namespace OMA.R_oeis_a037197_R1

open OMA.S_oeis_a037197

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  S.Infinite

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 10 ^ 6 < n → a n < n ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a037197.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a037197_R1
