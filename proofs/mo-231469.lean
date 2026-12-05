import OMAStatements.S_mo_231469

namespace OMA.P_mo_231469

open OMA.S_mo_231469

theorem solution : type_of% @OMA.S_mo_231469.main := by
  have hsq : ∀ x : ℝ, (h x) ^ 2 = 1 / 2 := by
    intro x
    dsimp only [h]
    split_ifs <;> norm_num
  have hint : (∫ x in (0 : ℝ)..1, (h x) ^ 2) = 1 / 2 := by
    simp_rw [hsq]
    simp
  exact ⟨hint, by rw [hint]; norm_num⟩

end OMA.P_mo_231469

theorem OMA.solution : type_of% @OMA.S_mo_231469.main :=
  OMA.P_mo_231469.solution
