import OMAStatements.S_oeis_a088659

namespace OMA.R_oeis_a088659_R1

open OMA.S_oeis_a088659

/-- The proposed period occurs for every `n ≥ 2`. -/
def H1 : Prop := ∀ n : ℕ, 2 ≤ n → proposedPeriod n ∈ tailPeriods n

/-- Every tail period is bounded below by the proposed period for every `n ≥ 2`. -/
def H2 : Prop := ∀ n : ℕ, 2 ≤ n → ∀ m ∈ tailPeriods n, proposedPeriod n ≤ m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a088659.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a088659_R1
