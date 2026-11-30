import OMAStatements.S_mo_182948
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_182948.main := by
  intro n f ⟨i, hi, hfi⟩ ⟨j, hj, hfj⟩
  by_contra hcon
  push_neg at hcon
  have hconst : ∀ k ≤ n, f k = f 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih => rw [← hcon k (by omega), ih (by omega)]
  have := hconst i hi
  have := hconst j hj
  simp_all
