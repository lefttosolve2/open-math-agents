import OMAStatements.S_mse_993975
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_993975.main := by
  intro n hn
  have h : ∀ k : ℕ, Real.cos (k * Real.pi) = (-1) ^ k := fun k => Real.cos_nat_mul_pi k
  simp_rw [h]
  have := Int.alternating_sum_range_choose_of_ne (n := n) (by omega)
  exact_mod_cast this
