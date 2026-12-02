import OMAStatements.S_mse_851009
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_851009.main := by
  intro G _ h
  have h2 : ∀ x : G, x * x = 1 := fun x => by
    have e := h x
    rw [pow_succ, pow_two] at e
    exact mul_right_cancel (e.trans (one_mul x).symm)
  have hinv : ∀ x : G, x⁻¹ = x := fun x => inv_eq_of_mul_eq_one_right (h2 x)
  intro a b
  have h3 := hinv (a * b)
  rw [mul_inv_rev, hinv, hinv] at h3
  exact h3.symm
