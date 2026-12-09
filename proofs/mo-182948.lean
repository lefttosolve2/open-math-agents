import OMAStatements.S_mo_182948
import Mathlib

-- Credit: @longvvy

theorem OMA.solution : type_of% @OMA.S_mo_182948.main := by
  intro n f hT hF
  by_contra hcon
  push_neg at hcon
  have key : ∀ i ≤ n, f i = f 0 := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ m ih =>
      intro hm
      rw [← hcon m (by omega)]
      exact ih (by omega)
  obtain ⟨i, hi, hi'⟩ := hT
  obtain ⟨j, hj, hj'⟩ := hF
  have := (key i hi).trans (key j hj).symm
  simp_all
