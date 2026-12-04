import OMAStatements.S_mo_202096
import Mathlib

open OMA.S_mo_202096 in
theorem OMA.solution : type_of% @OMA.S_mo_202096.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s
    refine ⟨?_, fun i => by simp [matrix]⟩
    rw [Matrix.det_fin_three]
    rcases Bool.eq_false_or_eq_true (s 0) with h0 | h0 <;>
    rcases Bool.eq_false_or_eq_true (s 1) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (s 2) with h2 | h2 <;>
    simp [matrix, h0, h1, h2] <;> norm_num
  · intro s i j hij
    simp only [matrix, if_neg hij]
    split_ifs <;> norm_num
  · decide +kernel
  · decide +kernel
