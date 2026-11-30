import OMAStatements.S_mo_106899
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

-- Problem: Computational complexity of multiplication in a nilpotent group? (MathOverflow 106899)
-- Credit: @yhay81
-- Block computation: split the sum over Fin 3 × Fin n into the three block columns.

namespace OMA.P106899

open OMA.S_mo_106899

theorem sol :
    ∀ (R : Type) [CommRing R] (n : ℕ) (A B : Matrix (Fin n) (Fin n) R),
      UnitUpper (liftA A) ∧ UnitUpper (liftB B) ∧
        liftA A * liftB B = fun p q =>
          if p.1 = q.1 then (if p.2 = q.2 then 1 else 0)
          else if p.1 = 0 ∧ q.1 = 1 then A p.2 q.2
          else if p.1 = 1 ∧ q.1 = 2 then B p.2 q.2
          else if p.1 = 0 ∧ q.1 = 2 then (A * B) p.2 q.2 else 0 := by
  intro R _ n A B
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [liftA]
    fin_cases i <;> fin_cases j <;> simp_all <;> omega
  · rintro ⟨i, a⟩; simp [liftA]
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    simp only [liftB]
    fin_cases i <;> fin_cases j <;> simp_all <;> omega
  · rintro ⟨i, a⟩; simp [liftB]
  · funext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three, liftA, liftB]
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

end OMA.P106899

theorem OMA.solution : type_of% @OMA.S_mo_106899.main := OMA.P106899.sol
