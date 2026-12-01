import OMAStatements.S_mo_308418
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_308418.main := by
  intro S X Y A
  constructor
  · intro h x
    exact h (fun _ => x) ((Set.finite_singleton x).subset Set.range_const_subset)
  · intro h g hg
    refine (hg.biUnion (fun x _ => h x)).subset ?_
    rintro _ ⟨s, rfl⟩
    exact Set.mem_biUnion ⟨s, rfl⟩ ⟨s, rfl⟩
