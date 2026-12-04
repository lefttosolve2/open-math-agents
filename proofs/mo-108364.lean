import OMAStatements.S_mo_108364
import Mathlib

-- Each unit step changes the coordinate sum by +1 or -1, so by induction the sum
-- has the same parity as the number of steps.

theorem OMA.solution : type_of% @OMA.S_mo_108364.main := by
  intro steps
  induction steps with
  | nil => intro _; simp
  | cons v t ih =>
    intro h
    have ht := ih (fun w hw => h w (List.mem_cons_of_mem v hw))
    have hv := h v List.mem_cons_self
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rcases hv with rfl | rfl | rfl | rfl <;> simp only [] <;> omega
