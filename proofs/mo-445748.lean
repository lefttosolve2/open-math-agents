import OMAStatements.S_mo_445748
import Mathlib

 theorem OMA.solution : type_of% @OMA.S_mo_445748.main := by
  intro A inst x y ht hdiv hne
  constructor
  · intro h
    apply hne
    exact hdiv.trans h
  constructor
  · calc
      y + y + y + y = (y + y) + (y + y) := by ac_rfl
      _ = x + x := by rw [hdiv]
      _ = 0 := ht
  · intro hy
    apply hne
    rw [hy] at hdiv
    simpa using hdiv
