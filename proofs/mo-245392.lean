import OMAStatements.S_mo_245392
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_245392.main := by
  rintro ⟨G, h⟩
  obtain ⟨e⟩ := h Unit Unit
  have h1 : e.symm (fun _ => (true, ())) = e.symm (fun _ => (false, ())) := Subsingleton.elim _ _
  have h2 := e.symm.injective h1
  have h3 := congrFun h2 ()
  simp at h3
