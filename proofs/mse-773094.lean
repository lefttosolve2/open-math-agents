import OMAStatements.S_mse_773094
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_773094.main := by
  have h : (∑ i ∈ Finset.range 2007, (i + 1).factorial) % 5 = 3 := by decide +kernel
  rintro ⟨r, hr⟩
  rw [hr, Nat.mul_mod] at h
  have hlt : r % 5 < 5 := Nat.mod_lt _ (by norm_num)
  interval_cases (r % 5) <;> omega
