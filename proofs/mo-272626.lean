import OMAStatements.S_mo_272626

open OMA.S_mo_272626

theorem OMA.solution : type_of% @OMA.S_mo_272626.main := by
  constructor
  · intros
    rfl
  · let H : Finset (Finset (Fin 3)) := {{0, 1, 2}}
    let K : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}, {1, 2}}
    refine ⟨H, K, by decide, ?_⟩
    ext a b
    change (a ≠ b ∧ ∃ e ∈ H, a ∈ e ∧ b ∈ e) ↔
      (a ≠ b ∧ ∃ e ∈ K, a ∈ e ∧ b ∈ e)
    fin_cases a <;> fin_cases b <;> decide
