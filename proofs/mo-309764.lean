import OMAStatements.S_mo_309764
import Mathlib

/-!
Direct computation: v 0 = v 2 = 0, on [0,1] we have |x-1| = 1-x so v x = x, and v is 1-Lipschitz
by the reverse triangle inequality for the absolute value.
-/

theorem OMA.solution : type_of% @OMA.S_mo_309764.main := by
  intro v
  refine ⟨by norm_num [v], by norm_num [v], ?_, ?_⟩
  · intro x hx
    have h : |x - 1| = 1 - x := by
      rw [abs_of_nonpos (by linarith [hx.2])]
      ring
    simp only [v, h]
    ring
  · intro x y
    simp only [v, Real.dist_eq]
    have e1 : 1 - |x - 1| - (1 - |y - 1|) = |y - 1| - |x - 1| := by ring
    have e2 : x - y = -((y - 1) - (x - 1)) := by ring
    rw [e1, e2, abs_neg]
    exact abs_abs_sub_abs_le_abs_sub _ _
