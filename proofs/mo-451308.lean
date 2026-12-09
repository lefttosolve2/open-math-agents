import OMAStatements.S_mo_451308

open OMA.S_mo_451308

theorem OMA.solution : type_of% @OMA.S_mo_451308.main := fun k _ _ ⟨f, hf⟩ => by
  classical
  obtain ⟨a, h⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset k)
  simp at h
  have := (hf (1, .mk0 a h.1) (0, 0)).trans (hf _ (0, 1)).symm
  simp [transported, shear] at this
  exact h.2 (by linear_combination -this)
