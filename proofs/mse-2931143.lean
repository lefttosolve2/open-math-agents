import OMAStatements.S_mse_2931143
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2931143.main := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => 43 * (k : ℤ) + 1) ?_ ?_
  · intro a b h
    simp only at h
    omega
  · intro k
    show (43 : ℤ) ∣ (43 * (k : ℤ) + 1) ^ 2 + (43 * (k : ℤ) + 1) + 41
    exact ⟨43 * (k : ℤ) ^ 2 + 3 * k + 1, by ring⟩
