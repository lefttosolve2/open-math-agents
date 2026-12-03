import OMAStatements.S_mo_106899
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_106899.main := by
  intro R _ n A B
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ h
    dsimp only [OMA.S_mo_106899.liftA] at h ⊢
    split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; simp only [Fin.lt_iff_val_lt_val,
      Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two] at *; omega)
  · rintro ⟨p1, p2⟩
    simp [OMA.S_mo_106899.liftA]
  · rintro ⟨p1, p2⟩ ⟨q1, q2⟩ h
    dsimp only [OMA.S_mo_106899.liftB] at h ⊢
    split_ifs with h1 h2 h3 <;> first | rfl | (exfalso; simp only [Fin.lt_iff_val_lt_val,
      Fin.ext_iff, Fin.val_zero, Fin.val_one, Fin.val_two] at *; omega)
  · rintro ⟨p1, p2⟩
    simp [OMA.S_mo_106899.liftB]
  · ext ⟨p1, p2⟩ ⟨q1, q2⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
    dsimp only [OMA.S_mo_106899.liftA, OMA.S_mo_106899.liftB]
    fin_cases p1 <;> fin_cases q1 <;>
      simp [Matrix.mul_apply, ite_mul, mul_ite, Finset.sum_ite_eq, Finset.sum_ite_eq', eq_comm]
