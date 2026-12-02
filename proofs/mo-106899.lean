import OMAStatements.S_mo_106899
import Mathlib

open OMA.S_mo_106899

theorem OMA.solution : type_of% @OMA.S_mo_106899.main := by
  intro R _ n A B
  constructor
  · constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩ h
      by_cases hij : i = j
      · subst j
        have hl : b < a := (h.resolve_left (lt_irrefl _)).2
        simp [liftA, ne_of_gt hl]
      · have hji : j < i := h.resolve_right (fun he => hij he.1)
        have hno : ¬ (i = 0 ∧ j = 1) := by
          rintro ⟨rfl, rfl⟩
          exact (show ¬ (1 : Fin 3) < 0 by decide) hji
        simp [liftA, hij, hno]
    · intro p
      simp [liftA]
  constructor
  · constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩ h
      by_cases hij : i = j
      · subst j
        have hl : b < a := (h.resolve_left (lt_irrefl _)).2
        simp [liftB, ne_of_gt hl]
      · have hji : j < i := h.resolve_right (fun he => hij he.1)
        have hno : ¬ (i = 1 ∧ j = 2) := by
          rintro ⟨rfl, rfl⟩
          exact (show ¬ (2 : Fin 3) < 1 by decide) hji
        simp [liftB, hij, hno]
    · intro p
      simp [liftB]
  ext p q
  obtain ⟨i,a⟩ := p
  obtain ⟨j,b⟩ := q
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [liftA, liftB, Matrix.mul_apply, Finset.sum_ite_eq, Finset.sum_ite_eq',
      ite_mul, mul_ite]
