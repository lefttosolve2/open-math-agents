import OMAStatements.S_mse_3364081
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3364081.main := by
  intro B hB
  apply cauchySeq_of_dist_le_of_summable (fun n => 1 / (Nat.factorial (n + 1) : ℝ))
  · intro n
    have h := hB (n + 1) (by omega)
    rw [Nat.add_sub_cancel] at h
    rw [Real.dist_eq, abs_sub_comm]
    exact h.le
  · have h := Real.summable_pow_div_factorial 1
    simp only [one_pow] at h
    exact (summable_nat_add_iff (f := fun n => 1 / (Nat.factorial n : ℝ)) 1).mpr h
