import OMAStatements.S_mo_490781

namespace OMA.R_mo_490781_R1

open OMA.S_mo_490781

/-- The small-`k` binomial formula. -/
def H1 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 4 * k ≤ n → A n k = (n - 1).choose (k - 1)

/-- The large-`k` nondivisibility binomial formula. -/
def H2 : Prop :=
  ∀ n k : ℕ, 1 ≤ k → k ≤ n → n < 4 * k → ¬ k ∣ n → A n k = (n - n / k).choose k

theorem main : H1 → H2 → type_of% @OMA.S_mo_490781.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_mo_490781_R1
