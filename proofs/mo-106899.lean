import OMAStatements.S_mo_106899
import Mathlib

/-!
Proof that `liftA A` and `liftB B` are unitriangular over any commutative ring `R`,
and that `liftA A * liftB B` places `A`, `B`, and `A * B` in the `(0,1)`, `(1,2)`,
and `(0,2)` blocks respectively.
-/

open OMA.S_mo_106899

private lemma unitUpper_liftA {R : Type} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) : UnitUpper (liftA A) := by
  refine ⟨?_, fun ⟨i, a⟩ => by simp [liftA]⟩
  rintro ⟨i, a⟩ ⟨j, b⟩ (hji | ⟨hij, hba⟩)
  · dsimp at hji
    have hne : i ≠ j := ne_of_gt hji
    have h01 : ¬ (i = 0 ∧ j = 1) := by
      rintro ⟨rfl, _⟩
      exact absurd hji (Nat.not_lt_zero j.val)
    simp [liftA, hne, h01]
  · dsimp at hij hba
    subst hij
    simp [liftA, ne_of_gt hba]

private lemma unitUpper_liftB {R : Type} [CommRing R] {n : ℕ}
    (B : Matrix (Fin n) (Fin n) R) : UnitUpper (liftB B) := by
  refine ⟨?_, fun ⟨i, a⟩ => by simp [liftB]⟩
  rintro ⟨i, a⟩ ⟨j, b⟩ (hji | ⟨hij, hba⟩)
  · dsimp at hji
    have hne : i ≠ j := ne_of_gt hji
    have h12 : ¬ (i = 1 ∧ j = 2) := by
      rintro ⟨rfl, rfl⟩
      exact absurd hji (by decide)
    simp [liftB, hne, h12]
  · dsimp at hij hba
    subst hij
    simp [liftB, ne_of_gt hba]

theorem OMA.solution : type_of% @OMA.S_mo_106899.main := by
  intro R _ n A B
  refine ⟨unitUpper_liftA A, unitUpper_liftB B, ?_⟩
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp [liftA, liftB, Matrix.mul_apply, Finset.sum_ite_eq, Finset.sum_ite_eq']
