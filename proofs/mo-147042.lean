import OMAStatements.S_mo_147042
import Mathlib

/-! The multinomial theorem with every variable equal to one. -/
theorem OMA.solution : type_of% @OMA.S_mo_147042.main := by
  intro s n
  have h := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin s)) (fun _ => (1 : ℕ)) n
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, one_pow,
    Finset.prod_const_one, Nat.cast_id] at h
  exact h.symm
