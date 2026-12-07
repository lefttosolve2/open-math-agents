import OMAStatements.S_oeis_a242465

namespace OMA.R_oeis_a242465_R1

open OMA.S_oeis_a242465

/-- Every positive integer through 119 is reachable. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 119 → Reachable (n : ℝ)

/-- Every integer beyond 119 is reachable. -/
def H2 : Prop := ∀ n : ℕ, 119 < n → Reachable (n : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242465.main := by
  intro hlow hhigh n hn
  by_cases h : n ≤ 119
  · exact hlow n hn h
  · exact hhigh n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a242465_R1
