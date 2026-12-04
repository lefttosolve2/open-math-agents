import OMAStatements.S_mo_352099
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_352099.main := by
  intro n r C
  refine ⟨fun i => by positivity, ?_, fun i j => by simp⟩
  intro i j hij
  have h : ((i.val : ℝ) + 1, (0 : ℝ)) ∈ C i := by simp [C, r]
  rw [hij] at h
  simp only [C, r, Set.mem_setOf_eq] at h
  have h2 : ((i.val : ℝ) + 1) = (j.val : ℝ) + 1 := by
    have hi : (0 : ℝ) ≤ (i.val : ℝ) + 1 := by positivity
    have hj : (0 : ℝ) ≤ (j.val : ℝ) + 1 := by positivity
    nlinarith
  have : i.val = j.val := by exact_mod_cast (by linarith : (i.val : ℝ) = j.val)
  exact Fin.ext this
