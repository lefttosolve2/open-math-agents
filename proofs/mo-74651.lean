import OMAStatements.S_mo_74651
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_74651.main := by
  intro P _ deg h g A N K adj rr
  have h1 := rr A
  have h2 := rr N
  rw [adj, add_sub_cancel_left] at h1
  rw [adj, add_sub_cancel_right] at h2
  have e : deg A + deg N + 2 * (1 - (g : ℤ)) = 0 := by linarith
  refine ⟨e, ?_⟩
  constructor
  · intro h3; omega
  · rintro rfl; push_cast at e ⊢; linarith
