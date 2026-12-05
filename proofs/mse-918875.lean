import OMAStatements.S_mse_918875
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_918875.main := by
  intro a b c d h
  by_cases hc : c = 0 ∧ a = 0
  · by_cases hd : d = 0 ∧ b = 0
    · exact ⟨1, 0, Or.inl one_ne_zero, by simp [hc.1, hc.2], by simp [hd.1, hd.2]⟩
    · refine ⟨d, -b, ?_, by linear_combination h, by ring⟩
      by_contra hh
      push_neg at hh
      exact hd ⟨hh.1, neg_eq_zero.mp hh.2⟩
  · refine ⟨c, -a, ?_, by ring, by linear_combination -h⟩
    by_contra hh
    push_neg at hh
    exact hc ⟨hh.1, neg_eq_zero.mp hh.2⟩
