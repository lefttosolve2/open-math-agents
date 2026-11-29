import OMAStatements.S_mo_356819
import Mathlib

open OMA.S_mo_356819 in
theorem OMA.solution : type_of% @OMA.S_mo_356819.main := by
  intro p k a b c
  have h : ∀ k : ℕ, (upper p a b c ^ k) 0 0 = a ^ k ∧ (upper p a b c ^ k) 1 0 = 0 ∧
      (upper p a b c ^ k) 1 1 = b ^ k ∧
      (a - b) * (upper p a b c ^ k) 0 1 = c * (a ^ k - b ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      obtain ⟨h1, h2, h3, h4⟩ := ih
      rw [pow_succ]
      simp only [Matrix.mul_apply, Fin.sum_univ_two]
      have e00 : upper p a b c 0 0 = a := rfl
      have e01 : upper p a b c 0 1 = c := rfl
      have e10 : upper p a b c 1 0 = 0 := rfl
      have e11 : upper p a b c 1 1 = b := rfl
      rw [e00, e01, e10, e11, h1, h2, h3]
      refine ⟨by ring, by ring, by ring, ?_⟩
      linear_combination b * h4
  exact ⟨(h k).1, (h k).2.2.2⟩
