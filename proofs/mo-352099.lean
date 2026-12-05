import OMAStatements.S_mo_352099
import Mathlib



theorem OMA.solution : type_of% @OMA.S_mo_352099.main := by
  intro n r C
  refine ⟨fun i => ?_, ?_, fun i j => by simp⟩
  · show (0:ℝ) < (i.val : ℝ) + 1
    positivity
  · intro i j h
    have hi : (((i.val : ℝ) + 1, 0) : ℝ × ℝ) ∈ C i := by
      show ((i.val : ℝ) + 1) ^ 2 + (0:ℝ) ^ 2 = ((i.val : ℝ) + 1) ^ 2
      ring
    rw [h] at hi
    have hj : ((i.val : ℝ) + 1) ^ 2 + (0:ℝ) ^ 2 = ((j.val : ℝ) + 1) ^ 2 := hi
    have hj' : ((i.val : ℝ) + 1) ^ 2 = ((j.val : ℝ) + 1) ^ 2 := by linarith
    have h1 : (i.val : ℝ) + 1 = (j.val : ℝ) + 1 :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp hj'
    apply Fin.ext
    have h2 : (i.val : ℝ) = (j.val : ℝ) := by linarith
    exact_mod_cast h2
