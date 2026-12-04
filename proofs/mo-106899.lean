import OMAStatements.S_mo_106899
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_106899.main := by
  intro R _ n A B
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun p q h => ?_, fun p => by simp [OMA.S_mo_106899.liftA]⟩
    simp only [OMA.S_mo_106899.liftA]
    rcases h with h | ⟨h1, h2⟩
    · rw [if_neg h.ne', if_neg (by
        rintro ⟨h0, h1⟩
        rw [h0, h1] at h
        exact absurd h (by decide))]
    · rw [if_pos h1, if_neg h2.ne']
  · refine ⟨fun p q h => ?_, fun p => by simp [OMA.S_mo_106899.liftB]⟩
    simp only [OMA.S_mo_106899.liftB]
    rcases h with h | ⟨h1, h2⟩
    · rw [if_neg h.ne', if_neg (by
        rintro ⟨h0, h1⟩
        rw [h0, h1] at h
        exact absurd h (by decide))]
    · rw [if_pos h1, if_neg h2.ne']
  · ext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [OMA.S_mo_106899.liftA, OMA.S_mo_106899.liftB, Matrix.mul_apply,
        Finset.sum_ite_eq, Finset.sum_ite_eq']
