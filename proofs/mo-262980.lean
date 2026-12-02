import OMAStatements.S_mo_262980
import Mathlib.Tactic.Ring

theorem OMA.solution : type_of% @OMA.S_mo_262980.main := by
  classical
  intro a b
  let f : ℝ → ℝ := fun x => if 0 ≤ a*x+b then 1 else 0
  refine ⟨(f 1-f (-1))/2,(f 1+f (-1))/2,?_⟩
  rintro x (rfl | rfl)
  · change (f 1-f (-1))/2*(-1)+(f 1+f (-1))/2=f (-1)
    ring
  · change (f 1-f (-1))/2*1+(f 1+f (-1))/2=f 1
    ring
