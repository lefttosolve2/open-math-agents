import OMAStatements.S_mo_218827
import Mathlib

/- Each unit step changes `x + y` by `±1`, so the sum of these changes has the parity of the
number of steps. -/
theorem OMA.solution : type_of% @OMA.S_mo_218827.main := by
  have key : ∀ steps : List (ℤ × ℤ),
      (∀ v ∈ steps, v = (1,0) ∨ v = (-1,0) ∨ v = (0,1) ∨ v = (0,-1)) →
      ((steps.map (fun v => v.1+v.2)).sum + (steps.length : ℤ)) % 2 = 0 := by
    intro steps
    induction steps with
    | nil => intro _; simp
    | cons v t ih =>
      intro hv
      have h1 := ih (fun w hw => hv w (List.mem_cons_of_mem _ hw))
      have h2 := hv v (by simp)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rcases h2 with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  intro steps hv hs
  have h := key steps hv
  rw [hs] at h
  omega
