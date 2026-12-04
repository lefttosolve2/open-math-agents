import OMAStatements.S_mo_106899

open OMA.S_mo_106899

namespace OMA.P_mo_106899
end OMA.P_mo_106899

theorem OMA.solution : type_of% @OMA.S_mo_106899.main := by
  intro R _ n A B
  have h3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
  have hu : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  refine ⟨⟨?_, fun p => by simp [liftA]⟩, ⟨?_, fun p => by simp [liftB]⟩, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ (h | ⟨h1, h2⟩)
    · have h : j < i := h
      have hne : i ≠ j := (ne_of_lt h).symm
      have h' : ¬ (i = 0 ∧ j = 1) := by
        rintro ⟨rfl, rfl⟩; exact absurd h (by decide)
      simp [liftA, hne, h']
    · have h1 : i = j := h1
      have h2 : b < a := h2
      subst h1
      simp [liftA, (ne_of_lt h2).symm]
  · rintro ⟨i, a⟩ ⟨j, b⟩ (h | ⟨h1, h2⟩)
    · have h : j < i := h
      have hne : i ≠ j := (ne_of_lt h).symm
      have h' : ¬ (i = 1 ∧ j = 2) := by
        rintro ⟨rfl, rfl⟩; exact absurd h (by decide)
      simp [liftB, hne, h']
    · have h1 : i = j := h1
      have h2 : b < a := h2
      subst h1
      simp [liftB, (ne_of_lt h2).symm]
  · ext ⟨i, a⟩ ⟨j, b⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type, hu]
    rcases h3 i with rfl | rfl | rfl <;> rcases h3 j with rfl | rfl | rfl <;>
      simp [liftA, liftB, Matrix.mul_apply, Finset.sum_ite_eq, Finset.sum_ite_eq']
