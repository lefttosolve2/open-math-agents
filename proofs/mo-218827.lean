import OMAStatements.S_mo_218827
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_218827.main := by
  intro steps hsteps hsum
  have key : ∀ l : List (ℤ × ℤ), (∀ v ∈ l, v = (1, 0) ∨ v = (-1, 0) ∨ v = (0, 1) ∨ v = (0, -1)) →
      (l.map (fun v => v.1 + v.2)).sum % 2 = (l.length : ℤ) % 2 := by
    intro l hl
    induction l with
    | nil => simp
    | cons v l ih =>
      have hv := hl v (by simp)
      have ih' := ih (fun w hw => hl w (by simp [hw]))
      have hv' : v.1 + v.2 = 1 ∨ v.1 + v.2 = -1 := by
        rcases hv with rfl | rfl | rfl | rfl <;> simp
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      push_cast
      omega
  have := key steps hsteps
  rw [hsum] at this
  omega
