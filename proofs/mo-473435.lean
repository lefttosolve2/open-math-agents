import OMAStatements.S_mo_473435

open OMA.S_mo_473435 in
theorem OMA.solution : type_of% @OMA.S_mo_473435.main := by
  refine ⟨ℕ, fun x z => z ≤ x, fun n => Set.Iic n, ?_, ?_, ?_⟩
  · intro n
    exact Set.Iic_subset_Iic.mpr (Nat.le_succ n)
  · intro n
    exact ⟨n, le_refl n, fun y hy => ⟨y, hy, hy, le_refl y⟩⟩
  · rintro ⟨x, -, hx⟩
    obtain ⟨z, -, hz1, hz2⟩ := hx (x + 1) (Set.mem_iUnion.mpr ⟨x + 1, Set.mem_Iic.mpr le_rfl⟩)
    have e1 : z ≤ x := hz1
    have e2 : x + 1 ≤ z := hz2
    omega
