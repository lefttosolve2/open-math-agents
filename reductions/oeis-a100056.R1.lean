import OMAStatements.S_oeis_a100056

namespace OMA.R_oeis_a100056_R1

open OMA.S_oeis_a100056

/-- The proposed maximum jump sum is attained for every `n ≥ 2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → (a n) ∈
    {s : ℕ | ∃ l : List ℕ, l.Perm (List.range' 1 n) ∧ jumpSum l = s}

/-- Every jump sum is bounded by the proposed maximum for every `n ≥ 2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ s ∈
    {s : ℕ | ∃ l : List ℕ, l.Perm (List.range' 1 n) ∧ jumpSum l = s}, s ≤ a n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a100056.main := by
  intro h1 h2 n hn
  exact ⟨h1 n hn, fun m hm => h2 n hn m hm⟩

end OMA.R_oeis_a100056_R1
