import OMAStatements.S_mo_56749

namespace OMA.P_mo_56749
open OMA.S_mo_56749

theorem solution : ∀ m n t : ℕ,
    (∃ a b : ℕ, a ≤ m ∧ b ≤ n ∧ t = a + b) ↔ t ≤ m + n := by
  intro m n t
  constructor
  · rintro ⟨a, b, ha, hb, rfl⟩; omega
  · intro ht
    refine ⟨min t m, t - min t m, min_le_right t m, ?_, ?_⟩ <;> omega

end OMA.P_mo_56749

theorem OMA.solution : type_of% @OMA.S_mo_56749.main := OMA.P_mo_56749.solution
