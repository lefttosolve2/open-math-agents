import OMAStatements.S_mo_424366

open OMA.S_mo_424366

theorem OMA.solution : type_of% @OMA.S_mo_424366.main := by
  classical
  intro G
  by_cases h : ∃ a b : Fin 4, a ≠ b ∧ ¬ G.Adj a b
  · right
    rcases h with ⟨a, b, hab_ne, hab_not_adj⟩
    have hc : ∃ c : Fin 4, c ≠ a ∧ c ≠ b := by
      fin_cases a <;> fin_cases b <;> decide
    rcases hc with ⟨c, hca, hcb⟩
    refine ⟨a, b, c, hab_ne, Ne.symm hca, Ne.symm hcb, ?_⟩
    intro htri
    exact hab_not_adj htri.1
  · left
    intro a b hab_ne
    by_contra hnab
    exact h ⟨a, b, hab_ne, hnab⟩
