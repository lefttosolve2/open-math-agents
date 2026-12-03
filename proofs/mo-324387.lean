import OMAStatements.S_mo_324387

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
open OMA.S_mo_324387 in
theorem OMA.solution : type_of% @OMA.S_mo_324387.main := by
  have casesF (x : F) : x=0 ∨ x=1 ∨ x=2 ∨ x=3 ∨ x=4 ∨ x=5 ∨ x=6 := by
    have hx : x ∈ ({0,1,2,3,4,5,6} : Finset F) := by
      rw [show ({0,1,2,3,4,5,6} : Finset F) = Finset.univ by decide]
      exact Finset.mem_univ _
    simpa only [Finset.mem_insert,Finset.mem_singleton] using hx
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_, by decide, by decide, by decide +kernel⟩
  · intro u v
    rcases casesF u with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases casesF v with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  · intro x y
    rcases casesF x with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      rcases casesF y with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
