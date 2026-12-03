import OMAStatements.S_mo_309764
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_309764.main := by
  intro v
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [v]
  · simp [v]; norm_num
  · intro x hx
    simp only [v]
    rw [abs_of_nonpos (by linarith [hx.2])]
    ring
  · intro x y
    simp only [v, Real.dist_eq]
    calc |1 - |x - 1| - (1 - |y - 1|)| = abs (|y - 1| - |x - 1|) := by ring_nf
      _ ≤ |(y - 1) - (x - 1)| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |x - y| := by rw [abs_sub_comm]; ring_nf
