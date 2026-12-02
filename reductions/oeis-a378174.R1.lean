import OMAStatements.S_oeis_a378174

namespace OMA.R_oeis_a378174_R1

open OMA.S_oeis_a378174

/-- Component 1 of the original conjunction. -/
def H1 : Prop :=
  (∀ n : ℕ, 6 ≤ n → n ≠ 9 → n ≠ 10 → n ≠ 12 → n ≠ 14 → (a n : ℤ) = a (n - 5) + 4 * ((n : ℤ) - 4))

/-- Component 2 of the original conjunction. -/
def H2 : Prop :=
  (∀ n : ℕ, 1 ≤ n → n % 5 = 3 → a n = 2 * n * ((n + 1) / 5))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a378174.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_oeis_a378174_R1
