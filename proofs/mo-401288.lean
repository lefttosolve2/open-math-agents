import OMAStatements.S_mo_401288

/-!
# Proof of OMA.S_mo_401288.main

Verifies the standard `sl₂` commutation relations for `E, F, H` and expresses every
traceless `2 × 2` complex matrix as `(A 0 1) • E + (A 1 0) • F + (A 0 0) • H`.
-/

namespace OMA.P_mo_401288

open OMA.S_mo_401288
open Matrix

theorem main : E * F - F * E = H ∧ H * E - E * H = (2 : ℂ) • E ∧ H * F - F * H = (-2 : ℂ) • F ∧
    ∀ A : Matrix (Fin 2) (Fin 2) ℂ, A.trace = 0 →
      A = (A 0 1) • E + (A 1 0) • F + (A 0 0) • H := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [E, F, H, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [E, F, H, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [E, F, H, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · intro A htr
    have htr' : A 0 0 + A 1 1 = 0 := by
      simpa [Matrix.trace, Fin.sum_univ_two] using htr
    have h11 : A 1 1 = -A 0 0 := eq_neg_of_add_eq_zero_right htr'
    ext i j
    fin_cases i <;> fin_cases j <;> simp [E, F, H, h11]

end OMA.P_mo_401288

theorem OMA.solution : type_of% @OMA.S_mo_401288.main :=
  OMA.P_mo_401288.main
