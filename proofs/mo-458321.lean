import OMAStatements.S_mo_458321

open OMA.S_mo_458321


theorem OMA.solution : type_of% @OMA.S_mo_458321.main := by
  intro x lo hi hxlo hxhi
  constructor
  · intro h
    have hmid : (lo + hi) / 2 ≤ x := by linarith
    refine ⟨hmid, hxhi, ?_⟩
    ring
  · intro h
    have hmid : x ≤ (lo + hi) / 2 := by linarith
    refine ⟨hxlo, hmid, ?_⟩
    ring
