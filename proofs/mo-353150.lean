import OMAStatements.S_mo_353150

open OMA.S_mo_353150

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.S_mo_353150.tableaux_counts :
    (tableaux [3] row = 1 ∧ tableaux [1, 2] row = 1 ∧ tableaux [1, 1, 1] row = 1) ∧
    (tableaux [3] hook = 1 ∧ tableaux [1, 2] hook = 2 ∧ tableaux [1, 1, 1] hook = 2) ∧
    (tableaux [3] column = 1 ∧ tableaux [1, 2] column = 1 ∧ tableaux [1, 1, 1] column = 1) := by
  decide +kernel

theorem OMA.solution : type_of% @OMA.S_mo_353150.main := by
  obtain ⟨⟨r₃, r₁₂, r₁₁₁⟩, ⟨h₃, h₁₂, h₁₁₁⟩, ⟨c₃, c₁₂, c₁₁₁⟩⟩ := tableaux_counts
  intro x y z
  unfold expand schur3 schur21
  rw [r₃, r₁₂, r₁₁₁, h₃, h₁₂, h₁₁₁, c₃, c₁₂, c₁₁₁]
  exact ⟨by ring, by ring, by ring⟩
