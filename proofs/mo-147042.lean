import OMAStatements.S_mo_147042
import Mathlib

/-!
# The multinomial coefficients of weight `n` in `s` parts sum to `s^n`

The multinomial theorem with all variables equal to `1`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_147042.main := by
  intro s n
  have h := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin s)) (fun _ => (1 : ℕ)) n
  simpa using h.symm
