import OMAStatements.S_mo_106899
import Mathlib
open OMA.S_mo_106899
namespace OMAAux_S_mo_106899
variable {R : Type} [CommRing R] {n : ℕ}
theorem main_aux :
    ∀ (R : Type) [CommRing R] (n : ℕ) (A B : Matrix (Fin n) (Fin n) R),
      UnitUpper (liftA A) ∧ UnitUpper (liftB B) ∧
        liftA A * liftB B = fun p q =>
          if p.1 = q.1 then (if p.2 = q.2 then 1 else 0)
          else if p.1 = 0 ∧ q.1 = 1 then A p.2 q.2
          else if p.1 = 1 ∧ q.1 = 2 then B p.2 q.2
          else if p.1 = 0 ∧ q.1 = 2 then (A * B) p.2 q.2 else 0  := by
  intro R _ n A B
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [liftA]
    rcases h with h | ⟨h1, h2⟩
    · rw [if_neg (ne_of_gt h), if_neg]
      rintro ⟨rfl, rfl⟩
      simp at h
    · simp only at h1 h2
      rw [if_pos h1, if_neg (ne_of_gt h2)]
  · intro p
    simp [liftA]
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [liftB]
    rcases h with h | ⟨h1, h2⟩
    · rw [if_neg (ne_of_gt h), if_neg]
      rintro ⟨rfl, rfl⟩
      simp at h
    · simp only at h1 h2
      rw [if_pos h1, if_neg (ne_of_gt h2)]
  · intro p
    simp [liftB]
  · funext p q
    obtain ⟨i, a⟩ := p
    obtain ⟨j, b⟩ := q
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;>
      simp [liftA, liftB, Matrix.mul_apply, Finset.sum_ite_eq, Finset.sum_ite_eq']
end OMAAux_S_mo_106899

theorem OMA.solution : type_of% @OMA.S_mo_106899.main := by exact @OMAAux_S_mo_106899.main_aux
