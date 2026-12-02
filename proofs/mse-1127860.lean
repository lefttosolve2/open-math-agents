import OMAStatements.S_mse_1127860
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1127860.main := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℕ => ((2 * (m : ℤ) ^ 2 - 2, 2 * (m : ℤ), 2 * (m : ℤ) ^ 2 - 1) : ℤ × ℤ × ℤ)) ?_ ?_
  · intro m n h
    have h2 := congrArg (fun t : ℤ × ℤ × ℤ => t.2.1) h
    dsimp only at h2
    have h3 : (m : ℤ) = n := by linarith
    exact_mod_cast h3
  · intro m
    simp only [Set.mem_setOf_eq]
    ring
