import OMAStatements.S_mo_349112
import Mathlib

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_349112.main := by
  intro p k h
  have hdvd : X ^ (k + 1) ∣ p := by
    rw [X_pow_dvd_iff]
    intro d hd
    have hj := h d (by omega)
    rw [← coeff_zero_eq_eval_zero, coeff_iterate_derivative] at hj
    simp only [zero_add, Nat.descFactorial_self, nsmul_eq_mul] at hj
    exact (mul_eq_zero.mp hj).resolve_left (by exact_mod_cast Nat.factorial_ne_zero d)
  obtain ⟨q, hq⟩ := hdvd
  exact ⟨q, hq⟩
