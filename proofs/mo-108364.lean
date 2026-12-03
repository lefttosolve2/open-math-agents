import OMAStatements.S_mo_108364
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_108364.main := by
  intro steps
  induction steps with
  | nil => intro _; simp
  | cons v t ih =>
    intro h
    have hv : v = (1,0) ∨ v = (-1,0) ∨ v = (0,1) ∨ v = (0,-1) := h v (by simp)
    have iht := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    have hv' : v.1 + v.2 = 1 ∨ v.1 + v.2 = -1 := by
      rcases hv with rfl | rfl | rfl | rfl <;> simp
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    push_cast
    generalize (List.map (fun w : ℤ × ℤ => w.1 + w.2) t).sum = s at iht ⊢
    generalize v.1 + v.2 = a at hv' ⊢
    omega
