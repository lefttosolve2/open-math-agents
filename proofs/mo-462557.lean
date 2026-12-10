import OMAStatements.S_mo_462557
import Mathlib

open OMA.S_mo_462557 in
theorem OMA.solution : type_of% @OMA.S_mo_462557.main := by
  refine ⟨![(2, 2, 2), (-1, -1, -1), (1, 1, 3), (-1/2, 1, 0), (3/2, 1, 0), (0, -2, 0), (2, 2, 2)],
    rfl, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp <;> norm_num
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num
  · intro x y z
    fin_cases x <;> fin_cases y <;> fin_cases z
    · exact ⟨0, 2/3, by norm_num, by norm_num, by simp [pointOn]; norm_num⟩
    · exact ⟨1, 1/2, by norm_num, by norm_num, by simp [pointOn]; norm_num⟩
    · exact ⟨3, 1/4, by norm_num, by norm_num, by simp [pointOn]; norm_num⟩
    · exact ⟨2, 2/3, by norm_num, by norm_num, by simp [pointOn]; norm_num⟩
    · exact ⟨4, 1/3, by norm_num, by norm_num, by simp [pointOn]; norm_num⟩
    · exact ⟨5, 1/2, by norm_num, by norm_num, by simp [pointOn]; norm_num⟩
    · exact ⟨3, 3/4, by norm_num, by norm_num, by simp [pointOn]; norm_num⟩
    · exact ⟨0, 1/3, by norm_num, by norm_num, by simp [pointOn]; norm_num⟩
