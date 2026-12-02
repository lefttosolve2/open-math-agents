import OMAStatements.S_mse_517819
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_517819.main := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => k ^ 2) (fun a b h => ?_) (fun k => ?_)
  · exact Nat.pow_left_injective (by norm_num) h
  · refine ⟨(k : ℚ), ?_⟩
    show ((k : ℚ) : ℝ) = Real.sqrt (((k ^ 2 : ℕ)) : ℝ)
    push_cast
    rw [Real.sqrt_sq (Nat.cast_nonneg k)]
