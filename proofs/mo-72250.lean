import OMAStatements.S_mo_72250
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_72250.main := by
  classical
  intro m n r s v w
  let A : Matrix (Fin m) (Fin n) ℝ := fun i j =>
    (if i = r then v j else 0) + (if i = s then w j else 0)
  refine (Matrix.rank_le_card_of_support_subset A {r, s} ?_).trans ?_
  · intro i hi
    by_contra h
    have hir : i ≠ r := fun e => h (by simp [e])
    have his : i ≠ s := fun e => h (by simp [e])
    apply hi
    funext j
    change A i j = 0
    simp [A, hir, his]
  · by_cases h : r = s <;> simp [h]
