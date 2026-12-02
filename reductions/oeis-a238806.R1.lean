import OMAStatements.S_oeis_a238806

namespace OMA.R_oeis_a238806_R1

open OMA.S_oeis_a238806
open PowerSeries Finset

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  PowerSeries.mk (fun n => (a (n + 1) : ℚ)) * (1 - X) ^ 4 = (3 - 4 * X + X ^ 2 + X ^ 3)

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 < n → (a n : ℤ) = 4 * a (n - 1) - 6 * a (n - 2) + 4 * a (n - 3) - a (n - 4)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a238806.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a238806_R1
