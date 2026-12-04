import OMAStatements.S_mo_309764
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309764.main := by
  intro v
  refine ⟨by simp only [v]; norm_num, by simp only [v]; norm_num, ?_, ?_⟩
  · intro x hx
    have h1 : |x - 1| = 1 - x := by
      rw [abs_of_nonpos (by linarith [hx.2])]
      ring
    simp only [v, h1]
    ring
  · intro x y
    rw [Real.dist_eq, Real.dist_eq]
    have h := abs_abs_sub_abs_le_abs_sub (y - 1) (x - 1)
    have e : v x - v y = |y - 1| - |x - 1| := by
      simp only [v]
      ring
    have e2 : |y - 1 - (x - 1)| = |x - y| := by
      rw [← abs_neg]
      congr 1
      ring
    rw [e]
    rw [e2] at h
    exact h
