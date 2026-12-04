import OMAStatements.S_mo_218827
import Mathlib

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_218827.main := by
  intro steps h hs
  have key : ∀ l : List (ℤ × ℤ), (∀ v ∈ l, v = (1,0) ∨ v = (-1,0) ∨ v = (0,1) ∨ v = (0,-1)) →
      ((l.map (fun v => v.1+v.2)).sum + l.length) % 2 = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons v l ih =>
      intro hl
      have hv := hl v (by simp)
      have ih' := ih (fun w hw => hl w (by simp [hw]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      generalize (l.map (fun v => v.1+v.2)).sum = S at ih' ⊢
      generalize (l.length : ℤ) = L at ih' ⊢
      rcases hv with rfl | rfl | rfl | rfl <;> norm_num <;> omega
  have := key steps h
  rw [hs] at this
  simpa using this
