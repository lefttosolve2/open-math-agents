import OMAStatements.S_mo_157894

namespace OMA.R_mo_157894_R1

open OMA.S_mo_157894

/-- Rotation witnesses at the proposed genera for the seven smallest graphs. -/
def H1 : Prop := realizes 0 0 ∧ realizes 1 1 ∧ realizes 2 1 ∧ realizes 3 2 ∧ realizes 4 3 ∧
  realizes 5 3 ∧ realizes 6 4

/-- Rotation witnesses for the general upper bound. -/
def H2 : Prop := ∀ m : ℕ, 7 ≤ m → realizes m (m-2)

/-- No rotation system has genus below the proposed value. -/
def H3 : Prop := ∀ m g : ℕ, realizes m g →
  (match m with | 0 => 0 | 1 | 2 => 1 | 3 => 2 | 4 => 3 | _ => m-2) ≤ g

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_157894.main := by
  rintro ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ ht hl m
  refine ⟨?_, fun g hg => hl m g hg⟩
  by_cases hm : m ≤ 6
  · interval_cases m <;> assumption
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 7 ≤ m by omega)
    exact ht _ (by omega)

end OMA.R_mo_157894_R1
